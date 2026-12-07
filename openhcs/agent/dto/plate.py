"""Plate inspection DTOs for the headless OpenHCS agent API."""

from __future__ import annotations
import dataclasses

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
from zmqruntime.config import TransportMode

from formbridge.contracts import (
    AGENT_PARAMETER_DESCRIPTION_METADATA_KEY,
    AgentError,
    AgentResultEnvelope,
    AgentResourceRef,
    AgentWarning,
)
from python_introspect import JsonObject, JsonValue, to_jsonable
from openhcs.agent.dto import _dto_wire_value
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.core.axes.component_filters import ComponentFilters
from openhcs.core.config.pipeline_config import NapariDisplayConfig
from openhcs.core.dataset_sources.source import AutoDetectedSource, DatasetSourceChoice
from openhcs.core.plate.plate_file_inventory import (
    PlateFileInventoryQuery,
    PlateFileKind,
    PlateFileKindSelection,
)
from openhcs.core.config.streaming_config_declarations import NapariViewer, ViewerType
from openhcs.core.plate.plate_image_inventory import PlateFileInventory
from openhcs.core.plate.synthetic_plate_generation import (
    SYNTHETIC_PLATE_GENERATION_PROFILE,
    SyntheticPlateFormat,
)


COMPONENT_FILTERS_DESCRIPTION = (
    "Accepted values per axis name of the active axis family, for example "
    '{"well": ["A01", "B02"]}; a file matches when every named axis holds one '
    "of its values."
)


class PlateInspectionStatus(str, Enum):
    """Machine-readable plate inspection outcome."""

    OK = "ok"
    PARTIAL = "partial"
    ERROR = "error"


class PlateInspectionConfidence(str, Enum):
    """Confidence that the detected handler describes the supplied plate."""

    HIGH = "high"
    MEDIUM = "medium"
    LOW = "low"
    NONE = "none"


class PlateInspectionValueSource(str, Enum):
    """Source of one component value summary."""

    METADATA = "metadata"
    PARSED_FILENAMES = "parsed_filenames"
    METADATA_AND_PARSED_FILENAMES = "metadata_and_parsed_filenames"
    UNAVAILABLE = "unavailable"


class PlateInspectionIssueCode(str, Enum):
    """Structured issue codes returned by plate inspection."""

    PATH_POLICY_REJECTED = "plate_path_policy_rejected"
    PATH_NOT_DIRECTORY = "plate_path_not_directory"
    HANDLER_DETECTION_FAILED = "plate_handler_detection_failed"
    METADATA_FILE_UNAVAILABLE = "plate_metadata_file_unavailable"
    GRID_DIMENSIONS_UNAVAILABLE = "plate_grid_dimensions_unavailable"
    PIXEL_SIZE_UNAVAILABLE = "plate_pixel_size_unavailable"
    AVAILABLE_BACKENDS_UNAVAILABLE = "plate_available_backends_unavailable"
    IMAGE_FILE_LISTING_FAILED = "plate_image_file_listing_failed"
    RESULT_FILE_LISTING_FAILED = "plate_result_file_listing_failed"
    RESULT_FILES_AVAILABLE = "plate_result_files_available"
    NO_IMAGE_FILES = "plate_no_image_files"
    PARSER_UNAVAILABLE = "plate_parser_unavailable"
    PARSE_LIMIT_REACHED = "plate_parse_limit_reached"
    PARSE_FAILURES = "plate_parse_failures"
    LOW_PARSE_COVERAGE = "plate_low_parse_coverage"
    SOURCE_DIAGNOSTICS_UNAVAILABLE = "plate_source_diagnostics_unavailable"
    PROBABLE_NATIVE_HANDLER = "plate_probable_native_handler"


class SelectedPlateFileQueryTarget(ABC, metaclass=AutoRegisterMeta):
    """Plate root used when querying files from a selected PlateManager row.

    Each target is a subclass; ``name`` is its spelling in tool arguments.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None
    is_selected_row_root: ClassVar[bool] = False
    """The query reads the selected row's own root, not a related plate."""

    @staticmethod
    def named(name: str) -> type[SelectedPlateFileQueryTarget]:
        target = SelectedPlateFileQueryTarget.__registry__.get(name)
        if target is None:
            raise ValueError(
                f"Unknown selected-plate target {name!r}; expected one of "
                f"{tuple(SelectedPlateFileQueryTarget.__registry__)!r}."
            )
        return target

    @classmethod
    @abstractmethod
    def plate_root(
        cls,
        selected_row: Mapping[str, JsonValue],
        plate_root: str,
        state_surface_id: str,
    ) -> tuple[str | None, AgentError | None]:
        """Return the plate root this target reads from one selected row."""

    @classmethod
    def for_is_selected_row_root_render_payload(cls, row, query, lines) -> None:
        """Answer is_selected_row_root branch for SelectedPlateFilesRenderer.render_payload."""
        pass

    @classmethod
    def for_is_selected_row_root_render_payload_2(cls):
        """Answer is_selected_row_root branch for SelectedPlateImagesRenderer.render_payload."""
        return f'--target {cls.name} '


class SelectedRowRoot(SelectedPlateFileQueryTarget):
    name = "selected"
    is_selected_row_root = True

    @classmethod
    def plate_root(cls, selected_row, plate_root, state_surface_id):
        return plate_root, None

    @classmethod
    def for_is_selected_row_root_render_payload(cls, row, query, lines) -> None:
        if query.total_count == 0 and row is not None and row.output_root and (query.plate_path == row.root):
            lines.append(f'Related output: {row.output_root}')
            lines.append('Next: selected-plate-files --target output --kind result')

    @classmethod
    def for_is_selected_row_root_render_payload_2(cls):
        return ''


class OutputPlateRoot(SelectedPlateFileQueryTarget):
    name = "output"

    @classmethod
    def plate_root(cls, selected_row, plate_root, state_surface_id):
        output_root = selected_row.get("output_root")
        if isinstance(output_root, str) and output_root:
            return output_root, None
        return None, AgentError(
            code="ui_selected_plate_output_root_unavailable",
            message="The selected PlateManager row does not expose an output_root.",
            hint=(
                "Call openhcs_ui_get_state_surface(surface_id="
                f"{state_surface_id!r}) to inspect source/output plate "
                "relationships."
            ),
        )


class SourcePlateRoot(SelectedPlateFileQueryTarget):
    name = "source"

    @classmethod
    def plate_root(cls, selected_row, plate_root, state_surface_id):
        source_root = selected_row.get("source_root")
        if isinstance(source_root, str) and source_root:
            return source_root, None
        return plate_root, None


class PlateWorkspacePreparationOperation(str, Enum):
    """Workspace operation names surfaced by read-only inspection."""

    NONE = "none"
    INITIALIZE_WORKSPACE = "initialize_workspace"


class PlateInspectionWorkflowScope(str, Enum):
    """Operational scope of a plate-inspection response."""

    DIAGNOSTIC = "diagnostic"


class PlateInspectionIngestionRoute(str, Enum):
    """Owner selected, or still needed, for source ingestion."""

    DETECTED_HANDLER = "detected_handler"
    SOURCE_BINDINGS_HANDLER = "source_bindings_handler"
    UNRESOLVED = "unresolved"


class PlateInspectionSourceBindingRole(str, Enum):
    """Role source bindings play relative to the ingestion owner."""

    SEMANTIC_SELECTION = "semantic_selection"
    INGESTION_OWNER = "ingestion_owner"
    NOT_PROJECTED_BY_HANDLER = "not_projected_by_handler"
    UNRESOLVED = "unresolved"


class PlateInspectionDefaults:
    """Default and bounded plate-inspection limits."""

    DEFAULT_MAX_SAMPLE_FILES = 20
    DEFAULT_MAX_COMPONENT_VALUES = 25
    DEFAULT_MAX_PARSE_FAILURE_SAMPLES = 10
    DEFAULT_MAX_FILES_TO_PARSE = 50_000
    DEFAULT_MAX_AUTO_RESOLUTION_SIZE = 1024
    MIN_BOUND = 0
    MAX_SAMPLE_FILES = 200
    MAX_COMPONENT_VALUES = 500
    MAX_PARSE_FAILURE_SAMPLES = 200
    MAX_FILES_TO_PARSE = 250_000


@dataclass(frozen=True)
class DatasetTarget:
    """How a request opens its dataset: one registered source format, or detection.

    ``source_format`` is the boundary spelling of a
    :class:`~openhcs.core.dataset_sources.source.DatasetSourceChoice`
    (``"auto"`` detects the format).
    """

    source_format: str = field(default=AutoDetectedSource.source_name, kw_only=True)

    def __post_init__(self) -> None:
        DatasetSourceChoice.named(self.source_format)

    @property
    def detects_source_format(self) -> bool:
        return DatasetSourceChoice.named(self.source_format).auto_detected


@dataclass(frozen=True)
class SelectedPlateTargetOptions(DatasetTarget):
    """Shared target controls for PlateManager-selected plate operations."""

    pattern_format: str | None = None
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot

    @staticmethod
    def target_from_value(value: str) -> type[SelectedPlateFileQueryTarget]:
        return SelectedPlateFileQueryTarget.named(value)

    def _target_tool_arguments(self) -> dict[str, JsonValue]:
        """Wire projection of the shared target controls."""
        return {
            "source_format": self.source_format,
            "pattern_format": self.pattern_format,
            "target": self.target.name,
        }


@dataclass(frozen=True)
class SelectedPlateFileFilterOptions(SelectedPlateTargetOptions):
    """Shared file filtering controls for selected-plate operations."""

    kind: PlateFileKind | None = PlateFileKind.IMAGE
    path_contains: str | None = None
    component_filters: ComponentFilters = field(
        default=ComponentFilters(),
        metadata={AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: COMPONENT_FILTERS_DESCRIPTION},
    )
    limit: int = 1

    def _filter_tool_arguments(self) -> dict[str, JsonValue]:
        """Wire projection of the shared filter controls."""
        return {
            **self._target_tool_arguments(),
            "kind": PlateFileInventoryQuery.kind_value(self.kind),
            "path_contains": self.path_contains,
            "component_filters": self.component_filters.as_mapping(),
            "limit": self.limit,
        }


@dataclass(frozen=True)
class MaxSampleFilesMaxComponentValuesMixin:
    """Shared max_sample_files, max_component_values, max_parse_failure_samples declarations."""

    max_sample_files: int = PlateInspectionDefaults.DEFAULT_MAX_SAMPLE_FILES
    max_component_values: int = PlateInspectionDefaults.DEFAULT_MAX_COMPONENT_VALUES
    max_parse_failure_samples: int = (
        PlateInspectionDefaults.DEFAULT_MAX_PARSE_FAILURE_SAMPLES
    )
    max_files_to_parse: int = PlateInspectionDefaults.DEFAULT_MAX_FILES_TO_PARSE


@dataclass(frozen=True)
class PlateInspectionBounds(MaxSampleFilesMaxComponentValuesMixin):
    """Payload bounds for potentially large plate folder inspections."""

    def tool_arguments(self) -> dict[str, JsonValue]:
        return {f.name: getattr(self, f.name) for f in dataclasses.fields(self)}

    def normalized(self) -> PlateInspectionBounds:
        return PlateInspectionBounds(
            max_sample_files=self._bounded(
                self.max_sample_files,
                PlateInspectionDefaults.MAX_SAMPLE_FILES,
            ),
            max_component_values=self._bounded(
                self.max_component_values,
                PlateInspectionDefaults.MAX_COMPONENT_VALUES,
            ),
            max_parse_failure_samples=self._bounded(
                self.max_parse_failure_samples,
                PlateInspectionDefaults.MAX_PARSE_FAILURE_SAMPLES,
            ),
            max_files_to_parse=self._bounded(
                self.max_files_to_parse,
                PlateInspectionDefaults.MAX_FILES_TO_PARSE,
            ),
        )

    def sample_strings(self, values: tuple[str, ...], limit: int) -> tuple[str, ...]:
        bounded_limit = max(int(limit), PlateInspectionDefaults.MIN_BOUND)
        return tuple(values[:bounded_limit])

    @staticmethod
    def _bounded(value: int, maximum: int) -> int:
        return min(max(int(value), PlateInspectionDefaults.MIN_BOUND), maximum)


@dataclass(frozen=True)
class PlatePathInspectionRequest(DatasetTarget):
    """Read-only inspection request for a local plate folder."""

    plate_path: str
    pattern_format: str | None = None
    bounds: PlateInspectionBounds = field(default_factory=PlateInspectionBounds)

    @classmethod
    def from_fields(
        cls,
        *,
        plate_path: str,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        max_sample_files: int = PlateInspectionDefaults.DEFAULT_MAX_SAMPLE_FILES,
        max_component_values: int = PlateInspectionDefaults.DEFAULT_MAX_COMPONENT_VALUES,
        max_parse_failure_samples: int = (
            PlateInspectionDefaults.DEFAULT_MAX_PARSE_FAILURE_SAMPLES
        ),
        max_files_to_parse: int = PlateInspectionDefaults.DEFAULT_MAX_FILES_TO_PARSE,
    ) -> PlatePathInspectionRequest:
        return cls(
            plate_path=plate_path,
            source_format=source_format,
            pattern_format=pattern_format,
            bounds=PlateInspectionBounds(
                max_sample_files=max_sample_files,
                max_component_values=max_component_values,
                max_parse_failure_samples=max_parse_failure_samples,
                max_files_to_parse=max_files_to_parse,
            ),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            "plate_path": self.plate_path,
            "source_format": self.source_format,
            "pattern_format": self.pattern_format,
            **self.bounds.tool_arguments(),
        }


@dataclass(frozen=True)
class PlateImageSampleRequest(DatasetTarget):
    """Request a bounded pixel sample from an image exposed by a plate."""

    plate_path: str
    image_path: str
    pattern_format: str | None = None
    y: int = 0
    x: int = 0
    height: int = 32
    width: int = 32
    resolution_index: int | None = None
    max_auto_resolution_size: int = (
        PlateInspectionDefaults.DEFAULT_MAX_AUTO_RESOLUTION_SIZE
    )
    include_array_values: bool = True
    max_array_elements: int = 4096

    @classmethod
    def from_fields(
        cls,
        *,
        plate_path: str,
        image_path: str,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        y: int = 0,
        x: int = 0,
        height: int = 32,
        width: int = 32,
        resolution_index: int | None = None,
        max_auto_resolution_size: int = (
            PlateInspectionDefaults.DEFAULT_MAX_AUTO_RESOLUTION_SIZE
        ),
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> PlateImageSampleRequest:
        return cls(
            plate_path=plate_path,
            image_path=image_path,
            source_format=source_format,
            pattern_format=pattern_format,
            y=y,
            x=x,
            height=height,
            width=width,
            resolution_index=resolution_index,
            max_auto_resolution_size=max_auto_resolution_size,
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {f.name: getattr(self, f.name) for f in dataclasses.fields(self)}


@dataclass(frozen=True)
class PlateFileQueryRequest(DatasetTarget):
    """Query image/result files exposed by a local plate inventory."""

    plate_path: str
    result_directory: str | None = None
    pattern_format: str | None = None
    kind: PlateFileKind | None = PlateFileKind.IMAGE
    path_contains: str | None = None
    component_filters: ComponentFilters = field(
        default=ComponentFilters(),
        metadata={AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: COMPONENT_FILTERS_DESCRIPTION},
    )
    offset: int = 0
    limit: int = 50
    include_previews: bool = True
    max_preview_lines: int = 8
    max_preview_bytes: int = 64 * 1024

    @classmethod
    def from_fields(
        cls,
        *,
        plate_path: str,
        result_directory: str | None = None,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        kind: PlateFileKindSelection = PlateFileKind.IMAGE,
        path_contains: str | None = None,
        component_filters: dict[str, list[str]] | None = None,
        offset: int = 0,
        limit: int = 50,
        include_previews: bool = True,
        max_preview_lines: int = 8,
        max_preview_bytes: int = 64 * 1024,
    ) -> PlateFileQueryRequest:
        return cls(
            plate_path=plate_path,
            result_directory=result_directory,
            source_format=source_format,
            pattern_format=pattern_format,
            kind=PlateFileInventoryQuery.kind_from_value(kind),
            path_contains=path_contains,
            component_filters=ComponentFilters.from_mapping(component_filters),
            offset=offset,
            limit=limit,
            include_previews=include_previews,
            max_preview_lines=max_preview_lines,
            max_preview_bytes=max_preview_bytes,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            "plate_path": self.plate_path,
            "result_directory": self.result_directory,
            "source_format": self.source_format,
            "pattern_format": self.pattern_format,
            "kind": PlateFileInventoryQuery.kind_value(self.kind),
            "path_contains": self.path_contains,
            "component_filters": self.component_filters.as_mapping(),
            "offset": self.offset,
            "limit": self.limit,
            "include_previews": self.include_previews,
            "max_preview_lines": self.max_preview_lines,
            "max_preview_bytes": self.max_preview_bytes,
        }

    def for_request_query_files_from_inventory(self, file_inventory: PlateFileInventory):
        """Handle request presence for PlateInspectionService._query_files_from_inventory."""
        return str(file_inventory.plate_path) if self.result_directory is not None else None


@dataclass(frozen=True)
class PlateFileStreamRequest(DatasetTarget):
    """Stream image or ROI files exposed by a local plate inventory to a viewer."""

    plate_path: str
    result_directory: str | None = None
    context_plate_path: str | None = None
    file_paths: tuple[str, ...] = ()
    pattern_format: str | None = None
    kind: PlateFileKind | None = PlateFileKind.IMAGE
    path_contains: str | None = None
    component_filters: ComponentFilters = field(
        default=ComponentFilters(),
        metadata={AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: COMPONENT_FILTERS_DESCRIPTION},
    )
    limit: int = 1
    viewer_config_key: str = NapariViewer.config_key
    display_config: NapariDisplayConfig | None = None
    connection: ExecutionConnectionSpec = field(default_factory=ExecutionConnectionSpec)
    fresh_viewer: bool = False
    source_receipt: AgentResourceRef | None = None

    @classmethod
    def from_fields(
        cls,
        *,
        plate_path: str,
        result_directory: str | None = None,
        file_paths: list[str] | None = None,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        kind: PlateFileKindSelection = PlateFileKind.IMAGE,
        path_contains: str | None = None,
        component_filters: dict[str, list[str]] | None = None,
        limit: int = 1,
        viewer_config_key: str = NapariViewer.config_key,
        display_config: NapariDisplayConfig | None = None,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        fresh_viewer: bool = False,
        source_receipt: AgentResourceRef | None = None,
    ) -> PlateFileStreamRequest:
        return cls(
            plate_path=plate_path,
            result_directory=result_directory,
            file_paths=tuple(file_paths or ()),
            source_format=source_format,
            pattern_format=pattern_format,
            kind=PlateFileInventoryQuery.kind_from_value(kind),
            path_contains=path_contains,
            component_filters=ComponentFilters.from_mapping(component_filters),
            limit=limit,
            viewer_config_key=viewer_config_key,
            display_config=display_config,
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            fresh_viewer=fresh_viewer,
            source_receipt=source_receipt,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            "plate_path": self.plate_path,
            "result_directory": self.result_directory,
            "file_paths": list(self.file_paths) if self.file_paths else None,
            "source_format": self.source_format,
            "pattern_format": self.pattern_format,
            "kind": PlateFileInventoryQuery.kind_value(self.kind),
            "path_contains": self.path_contains,
            "component_filters": self.component_filters.as_mapping(),
            "limit": self.limit,
            "viewer_config_key": self.viewer_config_key,
            "display_config": to_jsonable(self.display_config),
            **self.connection.tool_arguments(),
            "fresh_viewer": self.fresh_viewer,
            "source_receipt": (
                None
                if self.source_receipt is None
                else to_jsonable(self.source_receipt)
            ),
        }


@dataclass(frozen=True)
class SelectedPlateImageInspectionRequest(
    MaxSampleFilesMaxComponentValuesMixin,
    SelectedPlateTargetOptions,
):
    """Inspect images for the plate currently selected in the UI."""

    @classmethod
    def from_fields(
        cls,
        *,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        target: str = SelectedRowRoot.name,
        max_sample_files: int = PlateInspectionDefaults.DEFAULT_MAX_SAMPLE_FILES,
        max_component_values: int = PlateInspectionDefaults.DEFAULT_MAX_COMPONENT_VALUES,
        max_parse_failure_samples: int = (
            PlateInspectionDefaults.DEFAULT_MAX_PARSE_FAILURE_SAMPLES
        ),
        max_files_to_parse: int = PlateInspectionDefaults.DEFAULT_MAX_FILES_TO_PARSE,
    ) -> SelectedPlateImageInspectionRequest:
        return cls(
            source_format=source_format,
            pattern_format=pattern_format,
            target=cls.target_from_value(target),
            max_sample_files=max_sample_files,
            max_component_values=max_component_values,
            max_parse_failure_samples=max_parse_failure_samples,
            max_files_to_parse=max_files_to_parse,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self._target_tool_arguments(),
            **{
                field.name: getattr(
                    self,
                    field.name,
                )
                for field in dataclasses.fields(
                    MaxSampleFilesMaxComponentValuesMixin
                )
            },
        }

    def to_plate_path_inspection_request(
        self,
        *,
        plate_path: str,
        source_format: str,
    ) -> PlatePathInspectionRequest:
        return PlatePathInspectionRequest.from_fields(
            plate_path=plate_path,
            source_format=source_format,
            pattern_format=self.pattern_format,
            max_sample_files=self.max_sample_files,
            max_component_values=self.max_component_values,
            max_parse_failure_samples=self.max_parse_failure_samples,
            max_files_to_parse=self.max_files_to_parse,
        )


@dataclass(frozen=True)
class SelectedPlateFileQueryRequest(SelectedPlateFileFilterOptions):
    """Query files for the plate currently selected in the UI."""

    offset: int = 0
    limit: int = 50
    include_previews: bool = True
    max_preview_lines: int = 8
    max_preview_bytes: int = 64 * 1024

    @classmethod
    def from_fields(
        cls,
        *,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        kind: PlateFileKindSelection = PlateFileKind.IMAGE,
        target: str = SelectedRowRoot.name,
        path_contains: str | None = None,
        component_filters: dict[str, list[str]] | None = None,
        offset: int = 0,
        limit: int = 50,
        include_previews: bool = True,
        max_preview_lines: int = 8,
        max_preview_bytes: int = 64 * 1024,
    ) -> SelectedPlateFileQueryRequest:
        return cls(
            source_format=source_format,
            pattern_format=pattern_format,
            kind=PlateFileInventoryQuery.kind_from_value(kind),
            target=cls.target_from_value(target),
            path_contains=path_contains,
            component_filters=ComponentFilters.from_mapping(component_filters),
            offset=offset,
            limit=limit,
            include_previews=include_previews,
            max_preview_lines=max_preview_lines,
            max_preview_bytes=max_preview_bytes,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            **self._filter_tool_arguments(),
            "offset": self.offset,
            "include_previews": self.include_previews,
            "max_preview_lines": self.max_preview_lines,
            "max_preview_bytes": self.max_preview_bytes,
        }

    def to_plate_file_query_request(
        self,
        *,
        plate_path: str,
        source_format: str,
    ) -> PlateFileQueryRequest:
        return PlateFileQueryRequest(
            plate_path=plate_path,
            source_format=source_format,
            pattern_format=self.pattern_format,
            kind=self.kind,
            path_contains=self.path_contains,
            component_filters=self.component_filters,
            offset=self.offset,
            limit=self.limit,
            include_previews=self.include_previews,
            max_preview_lines=self.max_preview_lines,
            max_preview_bytes=self.max_preview_bytes,
        )


@dataclass(frozen=True)
class SelectedPlateImageSampleRequest(SelectedPlateTargetOptions):
    """Sample one image from the plate currently selected in the UI."""

    image_path: str | None = None
    y: int = 0
    x: int = 0
    height: int = 32
    width: int = 32
    resolution_index: int | None = None
    max_auto_resolution_size: int = (
        PlateInspectionDefaults.DEFAULT_MAX_AUTO_RESOLUTION_SIZE
    )
    include_array_values: bool = True
    max_array_elements: int = 4096

    @classmethod
    def from_fields(
        cls,
        *,
        image_path: str | None = None,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        target: str = SelectedRowRoot.name,
        y: int = 0,
        x: int = 0,
        height: int = 32,
        width: int = 32,
        resolution_index: int | None = None,
        max_auto_resolution_size: int = (
            PlateInspectionDefaults.DEFAULT_MAX_AUTO_RESOLUTION_SIZE
        ),
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> SelectedPlateImageSampleRequest:
        return cls(
            image_path=image_path,
            source_format=source_format,
            pattern_format=pattern_format,
            target=cls.target_from_value(target),
            y=y,
            x=x,
            height=height,
            width=width,
            resolution_index=resolution_index,
            max_auto_resolution_size=max_auto_resolution_size,
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            "image_path": self.image_path,
            **self._target_tool_arguments(),
            "y": self.y,
            "x": self.x,
            "height": self.height,
            "width": self.width,
            "resolution_index": self.resolution_index,
            "max_auto_resolution_size": self.max_auto_resolution_size,
            "include_array_values": self.include_array_values,
            "max_array_elements": self.max_array_elements,
        }

    def to_plate_image_sample_request(
        self,
        *,
        plate_path: str,
        image_path: str,
        source_format: str,
    ) -> PlateImageSampleRequest:
        return PlateImageSampleRequest(
            plate_path=plate_path,
            image_path=image_path,
            source_format=source_format,
            pattern_format=self.pattern_format,
            y=self.y,
            x=self.x,
            height=self.height,
            width=self.width,
            resolution_index=self.resolution_index,
            max_auto_resolution_size=self.max_auto_resolution_size,
            include_array_values=self.include_array_values,
            max_array_elements=self.max_array_elements,
        )


@dataclass(frozen=True)
class SelectedPlateFileStreamRequest(SelectedPlateFileFilterOptions):
    """Stream files from the plate currently selected in the UI."""

    file_paths: tuple[str, ...] = ()
    viewer_config_key: str = NapariViewer.config_key
    connection: ExecutionConnectionSpec = field(default_factory=ExecutionConnectionSpec)
    fresh_viewer: bool = False

    @classmethod
    def from_fields(
        cls,
        *,
        file_paths: list[str] | None = None,
        source_format: str = AutoDetectedSource.source_name,
        pattern_format: str | None = None,
        kind: PlateFileKindSelection = PlateFileKind.IMAGE,
        target: str = SelectedRowRoot.name,
        path_contains: str | None = None,
        component_filters: dict[str, list[str]] | None = None,
        limit: int = 1,
        viewer_config_key: str = NapariViewer.config_key,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        fresh_viewer: bool = False,
    ) -> SelectedPlateFileStreamRequest:
        return cls(
            file_paths=tuple(file_paths or ()),
            source_format=source_format,
            pattern_format=pattern_format,
            kind=PlateFileInventoryQuery.kind_from_value(kind),
            target=cls.target_from_value(target),
            path_contains=path_contains,
            component_filters=ComponentFilters.from_mapping(component_filters),
            limit=limit,
            viewer_config_key=viewer_config_key,
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            fresh_viewer=fresh_viewer,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {
            "file_paths": list(self.file_paths) if self.file_paths else None,
            **self._filter_tool_arguments(),
            "viewer_config_key": self.viewer_config_key,
            **self.connection.tool_arguments(),
            "fresh_viewer": self.fresh_viewer,
        }

    def to_plate_file_stream_request(
        self,
        *,
        plate_path: str,
        context_plate_path: str | None,
        source_format: str,
    ) -> PlateFileStreamRequest:
        return PlateFileStreamRequest(
            plate_path=plate_path,
            context_plate_path=context_plate_path,
            file_paths=self.file_paths,
            source_format=source_format,
            pattern_format=self.pattern_format,
            kind=self.kind,
            path_contains=self.path_contains,
            component_filters=self.component_filters,
            limit=self.limit,
            viewer_config_key=self.viewer_config_key,
            connection=self.connection,
            fresh_viewer=self.fresh_viewer,
        )


@dataclass(frozen=True)
class SyntheticPlateGenerationRequest:
    """Request a bounded synthetic microscopy plate for MCP-driven workflows."""

    output_dir: str
    grid_rows: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.grid_rows
    grid_cols: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.grid_cols
    tile_width: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.tile_width
    tile_height: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.tile_height
    overlap_percent: int = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.overlap_percent
    )
    stage_error_px: int = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.stage_error_px
    )
    wavelengths: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.wavelengths
    z_stack_levels: int = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.z_stack_levels
    )
    num_cells: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.num_cells
    shared_cell_fraction: float = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.shared_cell_fraction
    )
    partition_values: tuple[str, ...] = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.partition_values
    format: SyntheticPlateFormat = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.format
    )
    openhcs_format: bool = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.openhcs_format
    )
    include_all_components: bool = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.include_all_components
    )
    random_seed: int | None = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.random_seed
    )
    sample_file_limit: int = (
        SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.sample_file_limit
    )

    @classmethod
    def from_fields(
        cls,
        *,
        output_dir: str,
        grid_rows: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.grid_rows,
        grid_cols: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.grid_cols,
        tile_width: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.tile_width,
        tile_height: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.tile_height,
        overlap_percent: int = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.overlap_percent
        ),
        stage_error_px: int = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.stage_error_px
        ),
        wavelengths: int = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.wavelengths
        ),
        z_stack_levels: int = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.z_stack_levels
        ),
        num_cells: int = SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.num_cells,
        shared_cell_fraction: float = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.shared_cell_fraction
        ),
        partition_values: list[str] | None = None,
        format: str = (SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.format.value),
        openhcs_format: bool = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.openhcs_format
        ),
        include_all_components: bool = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.include_all_components
        ),
        random_seed: int | None = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.random_seed
        ),
        sample_file_limit: int = (
            SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.sample_file_limit
        ),
    ) -> SyntheticPlateGenerationRequest:
        return cls(
            output_dir=output_dir,
            grid_rows=grid_rows,
            grid_cols=grid_cols,
            tile_width=tile_width,
            tile_height=tile_height,
            overlap_percent=overlap_percent,
            stage_error_px=stage_error_px,
            wavelengths=wavelengths,
            z_stack_levels=z_stack_levels,
            num_cells=num_cells,
            shared_cell_fraction=shared_cell_fraction,
            partition_values=(
                tuple(partition_values)
                if partition_values is not None
                else SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.partition_values
            ),
            format=SyntheticPlateFormat(format),
            openhcs_format=openhcs_format,
            include_all_components=include_all_components,
            random_seed=random_seed,
            sample_file_limit=sample_file_limit,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {f.name: _dto_wire_value(getattr(self, f.name)) for f in dataclasses.fields(self)}


@dataclass(frozen=True)
class PlateInspectionComponentValue:
    """One component value observed in metadata, filenames, or both."""

    key: str
    label: str | None = None
    declared_in_metadata: bool = False
    observed_in_filenames: bool = False


@dataclass(frozen=True)
class PlateInspectionComponentSummary:
    """Bounded values for one declared axis, named by its boundary name."""

    component: str
    source: PlateInspectionValueSource
    count: int
    values: tuple[PlateInspectionComponentValue, ...] = ()
    truncated_value_count: int = 0


@dataclass(frozen=True)
class PlateInspectionImageRecordSummary:
    """One bounded image record exposed by plate inventory inspection."""

    virtual_path: str
    full_virtual_path: str
    source_path: str
    metadata: JsonObject = field(default_factory=dict)


@dataclass(frozen=True, kw_only=True)
class CountSampledFilesMixin:
    """Shared count, sampled_files, truncated_file_count declarations."""

    count: int = 0
    sampled_files: tuple[str, ...] = ()
    truncated_file_count: int = 0


@dataclass(frozen=True, kw_only=True)
class PlateInspectionImageFileSummary(CountSampledFilesMixin):
    """Bounded image-file listing summary."""

    sampled_records: tuple[PlateInspectionImageRecordSummary, ...] = ()


@dataclass(frozen=True)
class PlateInspectionResultFileRecordSummary:
    """One bounded analysis artifact record exposed by plate inspection."""

    relative_path: str
    full_path: str
    file_format: str
    metadata: JsonObject = field(default_factory=dict)
    preview: PlateInspectionResultFilePreview | None = None


@dataclass(frozen=True)
class PlateInspectionResultFilePreview:
    """Bounded preview for one analysis artifact."""

    text_lines: tuple[str, ...] = ()
    csv_columns: tuple[str, ...] = ()
    csv_rows: tuple[JsonObject, ...] = ()
    roi_count: int | None = None
    roi_member_count: int | None = None
    roi_duplicate_member_count: int | None = None
    roi_area_min: float | None = None
    roi_area_max: float | None = None
    roi_area_mean: float | None = None
    roi_examples: tuple[JsonObject, ...] = ()
    truncated: bool = False
    omitted_reason: str | None = None

    def for_preview_lines_2(self, owner) -> list[str]:
        """Handle preview presence for ResultPreviewPresentation.lines."""
        if self.omitted_reason is not None:
            return [f'  preview omitted: {self.omitted_reason}']
        if self.roi_count is not None:
            return owner._roi_lines(self)
        csv_lines = owner._csv_lines(self)
        if csv_lines:
            return csv_lines
        if not self.text_lines:
            return []
        visible_lines = self.text_lines[:owner.MAX_TEXT_PREVIEW_LINES]
        lines = [f'  preview: {owner.bounded(line)}' for line in visible_lines]
        if self.truncated or len(self.text_lines) > len(visible_lines):
            lines.append('  preview: ...')
        return lines

    def for_preview_roi_lines(self):
        """Handle preview presence for ResultPreviewPresentation._roi_lines."""
        return f'members={self.roi_member_count} duplicate_members={self.roi_duplicate_member_count} ' if self.roi_member_count is not None and self.roi_duplicate_member_count is not None and (self.roi_duplicate_member_count > 0) else ''


@dataclass(frozen=True)
class PlateFileQueryRecordSummary:
    """One unified file record returned by a plate file query."""

    kind: PlateFileKind
    key: str
    metadata: JsonObject = field(default_factory=dict)
    virtual_path: str | None = None
    full_virtual_path: str | None = None
    source_path: str | None = None
    relative_path: str | None = None
    full_path: str | None = None
    file_format: str | None = None
    preview: PlateInspectionResultFilePreview | None = None


@dataclass(frozen=True, kw_only=True)
class PlatePathRequestedSourceFormatMixin:
    """Shared plate_path, requested_source_format, detected_source_format declarations."""

    plate_path: str
    requested_source_format: str
    detected_source_format: str | None = None
    handler_class: str | None = None
    parser_class: str | None = None


@dataclass(frozen=True, kw_only=True)
class PlateFileQueryResult(PlatePathRequestedSourceFormatMixin, AgentResultEnvelope):
    """Bounded plate file query result."""

    result_directory: str | None = None
    total_count: int = 0
    returned_count: int = 0
    offset: int = 0
    limit: int = 0
    truncated_count: int = 0
    records: tuple[PlateFileQueryRecordSummary, ...] = ()
    errors: tuple[AgentError, ...] = ()
    warnings: tuple[AgentWarning, ...] = ()


@dataclass(frozen=True, kw_only=True)
class PlateFileStreamResult(PlatePathRequestedSourceFormatMixin, AgentResultEnvelope):
    """Result from streaming plate inventory files to a live viewer."""

    viewer_config_key: str = ""
    viewer_type: ViewerType | None = None
    connection: ExecutionConnectionSpec = field(default_factory=ExecutionConnectionSpec)
    requested_paths: tuple[str, ...] = ()
    resolved_records: tuple[PlateFileQueryRecordSummary, ...] = ()
    streamed_image_paths: tuple[str, ...] = ()
    streamed_roi_paths: tuple[str, ...] = ()
    skipped_records: tuple[PlateFileQueryRecordSummary, ...] = ()
    status_messages: tuple[str, ...] = ()


@dataclass(frozen=True, kw_only=True)
class SyntheticPlateGenerationResult(AgentResultEnvelope):
    """Result from generating a bounded synthetic microscopy plate."""

    output_dir: str
    requested_format: SyntheticPlateFormat
    grid_size: tuple[int, int] = ()
    tile_size: tuple[int, int] = ()
    overlap_percent: int = 0
    stage_error_px: int = 0
    partition_values: tuple[str, ...] = ()
    wavelengths: int = 0
    z_stack_levels: int = 0
    num_cells: int = 0
    shared_cell_fraction: float = 0.0
    image_count: int = 0
    sampled_image_files: tuple[str, ...] = ()
    truncated_image_count: int = 0
    metadata_file_path: str | None = None
    detected_source_format: str | None = None
    handler_class: str | None = None
    include_all_components: bool = True


@dataclass(frozen=True, kw_only=True)
class PlateInspectionResultFileSummary(CountSampledFilesMixin):
    """Bounded result-artifact listing summary."""

    scanned_file_count: int = 0
    sampled_records: tuple[PlateInspectionResultFileRecordSummary, ...] = ()


@dataclass(frozen=True)
class PlateInspectionParseFailure:
    """One filename that could not be parsed by the selected handler parser."""

    filename: str
    reason: str


@dataclass(frozen=True)
class PlateInspectionParseSummary:
    """Filename parse coverage for the inspected image files."""

    attempted_file_count: int = 0
    skipped_file_count: int = 0
    parsed_file_count: int = 0
    failed_file_count: int = 0
    failure_samples: tuple[PlateInspectionParseFailure, ...] = ()
    truncated_failure_count: int = 0


@dataclass(frozen=True)
class PlateInspectionWorkspacePreparation:
    """Whether execution still needs a mutating workspace-preparation step."""

    read_only_inspection: bool = True
    required_before_execution: bool = False
    operation: PlateWorkspacePreparationOperation = (
        PlateWorkspacePreparationOperation.NONE
    )
    reason: str | None = None


@dataclass(frozen=True)
class PlateInspectionHandlerCandidate:
    """Format-specific handler evidence recovered from authoritative parsers."""

    source_format: str
    handler_class: str
    parser_class: str
    root_dir: str
    tested_file_count: int
    recognized_file_count: int
    recognizes_all_tested_files: bool
    files_under_expected_root: bool
    metadata_detected: bool
    metadata_file_path: str | None = None
    metadata_diagnostic: str | None = None


@dataclass(frozen=True)
class PlateInspectionWorkflowAdvice:
    """Structured routing advice kept separate from decoder evidence."""

    workflow_scope: PlateInspectionWorkflowScope = (
        PlateInspectionWorkflowScope.DIAGNOSTIC
    )
    ingestion_route: PlateInspectionIngestionRoute = (
        PlateInspectionIngestionRoute.UNRESOLVED
    )
    ingestion_owner: str | None = None
    source_binding_role: PlateInspectionSourceBindingRole = (
        PlateInspectionSourceBindingRole.UNRESOLVED
    )
    ui_code_document_id: str | None = None
    ui_operation: str | None = None
    knowledge_query: str = "source model image sources"
    probable_native_ingestion_owners: tuple[str, ...] = ()
    message: str = ""


@dataclass(frozen=True, kw_only=True)
class PlatePathInspectionResult(
    PlatePathRequestedSourceFormatMixin,
    AgentResultEnvelope,
):
    """Read-only plate-folder inspection result."""

    status: PlateInspectionStatus = PlateInspectionStatus.ERROR
    confidence: PlateInspectionConfidence = PlateInspectionConfidence.NONE
    available_source_formats: tuple[str, ...] = ()
    metadata_handler_class: str | None = None
    root_dir: str | None = None
    compatible_backends: tuple[str, ...] = ()
    available_backends: tuple[str, ...] = ()
    metadata_file_path: str | None = None
    grid_dimensions: tuple[int, int] | None = None
    pixel_size: float | None = None
    image_files: PlateInspectionImageFileSummary = field(
        default_factory=PlateInspectionImageFileSummary
    )
    result_files: PlateInspectionResultFileSummary = field(
        default_factory=PlateInspectionResultFileSummary
    )
    parse_summary: PlateInspectionParseSummary = field(
        default_factory=PlateInspectionParseSummary
    )
    components: tuple[PlateInspectionComponentSummary, ...] = ()
    source_diagnostics: tuple[JsonObject, ...] = ()
    format_specific_handler_candidates: tuple[PlateInspectionHandlerCandidate, ...] = ()
    workspace_preparation: PlateInspectionWorkspacePreparation = field(
        default_factory=PlateInspectionWorkspacePreparation
    )
    workflow_advice: PlateInspectionWorkflowAdvice = field(
        default_factory=PlateInspectionWorkflowAdvice
    )
    errors: tuple[AgentError, ...] = ()
    warnings: tuple[AgentWarning, ...] = ()


@dataclass(frozen=True, kw_only=True)
class PlateImageSampleResult(AgentResultEnvelope):
    """Bounded image sample resolved through plate virtual-workspace metadata."""

    plate_path: str
    requested_image_path: str
    virtual_path: str | None = None
    full_virtual_path: str | None = None
    source_path: str | None = None
    source_metadata: JsonObject = field(default_factory=dict)
    shape: tuple[int, ...] = ()
    resolution_shape: tuple[int, ...] = ()
    dtype: str | None = None
    minimum: JsonValue = None
    maximum: JsonValue = None
    mean: float | None = None
    requested_resolution_index: int | None = None
    selected_resolution_index: int | None = None
    resolution_count: int | None = None
    downsample_yx: tuple[float, float] | None = None
    statistics_scope: str | None = None
    sample_origin_yx: tuple[int, int] = (0, 0)
    sample_shape: tuple[int, ...] = ()
    sample_included: bool = False
    sample_values: JsonValue = ()
    sample_omitted_reason: str | None = None

    def for_sample_render_payload(self):
        """Handle sample presence for PlateImageSampleRenderer.render_payload."""
        return '<none>' if self.mean is None else f'{self.mean:.3f}'


@dataclass(frozen=True, kw_only=True)
class SelectedPlateImageInspectionResult(AgentResultEnvelope):
    """Image inspection for the single plate currently selected in the UI."""

    selected_plate: JsonObject = field(default_factory=dict)
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot
    inspection: PlatePathInspectionResult | None = None


@dataclass(frozen=True, kw_only=True)
class SelectedPlateFileQueryResult(AgentResultEnvelope):
    """File query for the single plate currently selected in the UI."""

    selected_plate: JsonObject = field(default_factory=dict)
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot
    query: PlateFileQueryResult | None = None


@dataclass(frozen=True, kw_only=True)
class SelectedPlateImageSampleResult(AgentResultEnvelope):
    """Bounded image sample for the single plate currently selected in the UI."""

    selected_plate: JsonObject = field(default_factory=dict)
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot
    image_path: str | None = None
    auto_selected_image_path: bool = False
    sample: PlateImageSampleResult | None = None


@dataclass(frozen=True, kw_only=True)
class SelectedPlateFileStreamResult(AgentResultEnvelope):
    """Streaming result for the single plate currently selected in the UI."""

    selected_plate: JsonObject = field(default_factory=dict)
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot
    stream: PlateFileStreamResult | None = None
