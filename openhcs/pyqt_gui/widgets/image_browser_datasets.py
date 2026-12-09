from __future__ import annotations

import logging
from abc import abstractmethod
from collections.abc import Callable
from dataclasses import dataclass, field, make_dataclass
from functools import cached_property
from pathlib import Path

from arraypipe.axes.axis_declarations import Axis, AxisFamily
from objectstate import ScopeKey
from objectstate.object_state import ObjectState, ObjectStateRegistry
from pyqt_reactive.widgets.grid_selector import GridAddressing
from pyqt_reactive.widgets.shared.abstract_table_browser import ColumnDef
from pyqt_reactive.widgets.shared.config_action_tabs import ConfigAction
from pyqt_reactive.widgets.shared.detachable_panel import DetachablePanel
from pyqt_reactive.widgets.shared.grid_column_filter import GridColumnFilterLink
from pyqt_reactive.widgets.shared.record_table_browser import (
    LabelledValue,
    RecordTableBrowser,
    ValueLabelSource,
)

from openhcs.core.config.pipeline_config import get_all_streaming_ports
from openhcs.core.config.streaming_config_base import StreamingConfig
from openhcs.domains.microscopy.plate.plate_image_inventory import PlateFileInventory
from openhcs.domains.microscopy.plate.plate_image_records import (
    FILE_NAME_FIELD,
    PlateFileRecord,
)
from openhcs.domains.microscopy.roi_result_files import RoiStreamOpener
from openhcs.pyqt_gui.services.ui_window_ids import OpenHCSUiWindowId
from openhcs.runtime.viewer.viewer_streaming_lifecycle import RoiStreamingRequest
from openhcs.runtime.viewer.viewer_streaming_service import (
    ImageStreamingRequest,
    StreamingService,
)

logger = logging.getLogger(__name__)


ORDINAL_COLUMN_WIDTH = 70


NAME_COLUMN_WIDTH = 200


ImageBrowserConfig = make_dataclass(
    "ImageBrowserConfig",
    tuple(
        (
            config_key,
            StreamingConfig.config_type_for_key(config_key),
            field(default_factory=StreamingConfig.config_type_for_key(config_key)),
        )
        for config_key in StreamingConfig.supported_config_keys()
    ),
    frozen=False,
    slots=True,
)
"""One nested streaming config per registered viewer."""


def viewer_actions() -> tuple[ConfigAction, ...]:
    """One "view in" action per registered streaming config."""

    return tuple(
        ConfigAction(
            field_name=config_key,
            title=StreamingConfig.display_name_for_config_key(config_key),
            button_text=f"View in {StreamingConfig.display_name_for_config_key(config_key)}",
        )
        for config_key in StreamingConfig.supported_config_keys()
    )


def file_columns(record_fields: set[str]) -> tuple[ColumnDef, ...]:
    """Table columns: the file name, the active family's axes, then other record fields.

    An axis column is headed by the axis's label; the remaining fields are the
    file records' own and are headed by their title-cased key.
    """

    family = AxisFamily.active()
    axes = tuple(family.named(name) for name in family.names() if name in record_fields)
    other_fields = sorted(record_fields - set(family.names()) - {FILE_NAME_FIELD})
    return (
        ColumnDef(name="Filename", key=FILE_NAME_FIELD, width=NAME_COLUMN_WIDTH),
        *(
            ColumnDef(
                name=axis.label,
                key=axis.name,
                width=axis.browser_column_width(ORDINAL_COLUMN_WIDTH),
                filterable=True,
            )
            for axis in axes
        ),
        *(
            ColumnDef(name=key.replace("_", " ").title(), key=key, filterable=True)
            for key in other_fields
        ),
    )


@dataclass(frozen=True, slots=True)
class GridAxisAddressing(GridAddressing):
    """Lays a GridAddressed axis's values out on the grid selector."""

    axis: type[Axis]

    @property
    def default_grid(self) -> tuple[int, int]:
        return self.axis.default_grid

    def grid_index(self, value: object) -> tuple[int, int] | None:
        return self.axis.grid_index(value)

    def row_label(self, row: int) -> str:
        return self.axis.row_label(row)


@dataclass(slots=True)
class ViewerBatch(RoiStreamOpener):
    """What a selection of files sends to one viewer.

    A result file joins the batch the way its format opens: a format that
    streams ROIs adds its path, a format that opens in the desktop's default
    application adds nothing.
    """

    image_paths: list[str] = field(default_factory=list)
    roi_paths: list[str] = field(default_factory=list)

    def open_in_default_app(self, file_path: Path) -> None:
        """Nothing in such a file goes to a viewer."""

    def stream_rois(self, file_path: Path) -> None:
        self.roi_paths.append(str(file_path))


class BrowsedDataset(ValueLabelSource):
    """The dataset whose files the browser shows, or the lack of one."""

    @abstractmethod
    def config_state(self, config: object) -> ObjectState:
        """The viewer-config state for this dataset."""

    @abstractmethod
    def release_state(self, state: ObjectState) -> None:
        """Undo whatever ``config_state`` registered."""

    @abstractmethod
    def records(self) -> tuple[PlateFileRecord, ...]:
        """Every image and result file record."""

    @abstractmethod
    def viewer_ports(self, ports_per_type: int) -> list[int]:
        """Ports on which this dataset's viewers may listen."""

    @abstractmethod
    def grid_positions(
        self, axis: type[Axis], values: set[str]
    ) -> dict[tuple[int, int], str]:
        """Where each value of a grid-addressed axis sits."""

    @abstractmethod
    def reveal(self, table: RecordTableBrowser, file_path: str | Path) -> bool:
        """Select the table row a file path names."""

    @abstractmethod
    def view(
        self,
        batch: ViewerBatch,
        config: StreamingConfig,
        status: Callable[[str], None],
        failed: Callable[[str], None],
    ) -> None:
        """Send a batch to the viewer a streaming config names. Blocks until sent."""


class NoDataset(BrowsedDataset):
    """Nothing is loaded: no files, and a viewer config that belongs to no scope."""

    def labelled(self, column_key: str, raw: str) -> LabelledValue:
        return LabelledValue(column_key, raw)

    def config_state(self, config: object) -> ObjectState:
        return ObjectState(object_instance=config)

    def release_state(self, state: ObjectState) -> None:
        """An unscoped state was never registered."""

    def records(self) -> tuple[PlateFileRecord, ...]:
        return ()

    def viewer_ports(self, ports_per_type: int) -> list[int]:

        return get_all_streaming_ports(num_ports_per_type=ports_per_type)

    def grid_positions(
        self, axis: type[Axis], values: set[str]
    ) -> dict[tuple[int, int], str]:
        return {}

    def reveal(self, table: RecordTableBrowser, file_path: str | Path) -> bool:
        return table.reveal_path(file_path)

    def view(self, batch, config, status, failed) -> None:
        raise RuntimeError("No dataset is loaded; there is nothing to view.")


class OrchestratorDataset(BrowsedDataset):
    """A dataset opened by an orchestrator.

    ``scope_parent`` is the ObjectState scope the browser's viewer config
    lives under (the dataset itself, or the window that embeds the browser).
    """

    def __init__(self, orchestrator, scope_parent: str) -> None:
        self.orchestrator = orchestrator
        self.scope_parent = scope_parent

    @classmethod
    def scoped_to_dataset(cls, orchestrator) -> OrchestratorDataset:
        return cls(orchestrator, str(orchestrator.dataset_root))

    @cached_property
    def streaming(self):

        return StreamingService(
            filemanager=self.orchestrator.filemanager,
            source_handler=self.orchestrator.source_handler,
            plate_path=self.orchestrator.dataset_root,
            transport_config=self.orchestrator.transport_config,
        )

    def labelled(self, column_key: str, raw: str) -> LabelledValue:
        family = AxisFamily.active()
        if column_key not in family.names():
            return LabelledValue(column_key, raw)
        axis = family.named(column_key)
        try:
            label = self.orchestrator.metadata_cache.get_component_metadata(axis, raw)
        except (OSError, LookupError, RuntimeError, TypeError, ValueError):
            logger.warning("Could not read the label of %s %s", column_key, raw, exc_info=True)
            return LabelledValue(column_key, raw)
        if not label or label == "None":
            return LabelledValue(column_key, raw)
        return LabelledValue(column_key, raw, label=label, source=axis)

    def config_state(self, config: object) -> ObjectState:
        state = ObjectState(
            object_instance=config,
            scope_id=ScopeKey(self.scope_parent).child(OpenHCSUiWindowId.image_browser),
            parent_state=ObjectStateRegistry.get_by_scope(str(self.orchestrator.dataset_root)),
        )
        ObjectStateRegistry.register(state, _skip_snapshot=True)
        return state

    def release_state(self, state: ObjectState) -> None:
        ObjectStateRegistry.unregister(state, _skip_snapshot=True)

    def records(self) -> tuple[PlateFileRecord, ...]:
        return PlateFileInventory.from_orchestrator(
            self.orchestrator, all_subdirs=True
        ).file_records()

    def viewer_ports(self, ports_per_type: int) -> list[int]:

        return get_all_streaming_ports(
            config=self.orchestrator.pipeline_config,
            num_ports_per_type=ports_per_type,
        )

    def grid_positions(
        self, axis: type[Axis], values: set[str]
    ) -> dict[tuple[int, int], str]:
        # The dataset's filename parser spells each value's row and column; the
        # axis places those labels on the grid.
        parser = self.orchestrator.source_handler.parser
        return {
            axis.grid_position(*parser.extract_component_coordinates(value)): value
            for value in values
        }

    def reveal(self, table: RecordTableBrowser, file_path: str | Path) -> bool:
        return table.reveal_path(file_path, root=self.orchestrator.dataset_root)

    def view(self, batch, config, status, failed) -> None:

        viewer = self.orchestrator.get_or_create_visualizer(config)
        if batch.roi_paths:
            self.streaming.stream_rois(
                RoiStreamingRequest(
                    viewer=viewer,
                    config=config,
                    status_callback=status,
                    error_callback=failed,
                    roi_filenames=tuple(batch.roi_paths),
                )
            )
        if batch.image_paths:
            self.streaming.stream_images(
                ImageStreamingRequest(
                    viewer=viewer,
                    config=config,
                    status_callback=status,
                    error_callback=failed,
                    filenames=tuple(batch.image_paths),
                    read_backend=self.orchestrator.source_handler.get_primary_backend(
                        Path(self.orchestrator.dataset_root),
                        self.orchestrator.filemanager,
                    ),
                )
            )


@dataclass(frozen=True)
class AxisGrid:
    """A grid-addressed axis shown as a detachable grid joined to its table column."""

    axis: type[Axis]
    panel: DetachablePanel
    link: GridColumnFilterLink

    def offer_cells(self, dataset: BrowsedDataset) -> None:
        self.link.offer_cells(dataset.grid_positions(self.axis, self.link.column_values()))
