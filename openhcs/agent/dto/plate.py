"""Plate inspection DTOs for the headless OpenHCS agent API."""

from __future__ import annotations
import dataclasses

from abc import abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from functools import partial
from pathlib import Path
from typing import ClassVar, TypeVar

from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionBounds,
    PlateInspectionComponentSummary,
    PlateInspectionConfidence,
    PlateInspectionDefaults,
    PlateInspectionHandlerCandidate,
    PlateInspectionImageFileSummary,
    PlateInspectionParseSummary,
    PlateInspectionResultFilePreview,
    PlateInspectionResultFileSummary,
    PlateInspectionStatus,
    PlateInspectionWorkflowAdvice,
    PlateInspectionWorkspacePreparation,
)

_T = TypeVar("_T")

from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from polystore.streaming.viewer_transport import ViewerStreamProducer
from zmqruntime.config import TransportMode

from formbridge.contracts import (
    AGENT_PARAMETER_DESCRIPTION_METADATA_KEY,
    AgentError,
    AgentResultEnvelope,
    AgentResourceRef,
    AgentWarning,
)
from python_introspect import JsonObject, JsonValue, to_jsonable
from openhcs.agent.dto.common import ImageSampleWindowFields, SCHEMA_VERSION
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.constants import Backend
from arraypipe.axes.component_filters import ComponentFilters
from openhcs.runtime.viewer.viewer_streaming_configs import NapariDisplayConfig
from openhcs.core.dataset_sources.source import AutoDetectedSource, DatasetSourceChoice
from openhcs.runtime.viewer.viewer_streaming_lifecycle import (
    RoiStreamingRequest,
    StreamingViewerLifecycle,
)
from openhcs.runtime.viewer.viewer_streaming_service import (
    FullWindowImageStreamingRequest,
    ImageStreamingRequest,
    StreamingService,
)
from openhcs.core.plate.plate_file_inventory import (
    PlateFileInventoryQuery,
    PlateFileKind,
    PlateFileKindSelection,
    PlateFileQueryPaginationFields,
)
from openhcs.runtime.viewer.viewer_families import NapariViewer, ViewerType
from openhcs.runtime.viewer.viewer_launch import (
    DetachedViewerLaunchFailure,
    ViewerGraphicalSessionUnavailableError,
)
from openhcs.core.plate.plate_image_records import (
    OptionalPlateVirtualPathFieldsMixin,
    PlateFileRecordIdentityMixin,
)
from openhcs.core.plate.plate_image_inventory import PlateFileInventory
from arraypipe.util.jsonable import JsonableTypeMeta
from arraypipe.registry import KeyedAutoRegistry


COMPONENT_FILTERS_DESCRIPTION = (
    "Accepted values per axis name of the active axis family, for example "
    '{"well": ["A01", "B02"]}; a file matches when every named axis holds one '
    "of its values."
)


class SelectedPlateFileQueryTarget(KeyedAutoRegistry, metaclass=JsonableTypeMeta, registry_key="name"):
    """Plate root used when querying files from a selected PlateManager row.

    Each target is a subclass; ``name`` is its spelling in tool arguments.
    """

    name: ClassVar[str | None]
    is_selected_row_root: ClassVar[bool] = False
    """The query reads the selected row's own root, not a related plate."""

    @classmethod
    def to_jsonable(cls) -> str:
        if cls.name is None:
            raise TypeError(f"{cls.__name__} is abstract and has no wire name.")
        return cls.name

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
    def cli_target_flag_prefix(cls):
        """Answer is_selected_row_root branch for SelectedPlateImagesRenderer.render_payload."""
        return f'--target {cls.name} '

    @classmethod
    def handle_stream_context_plate_root(cls, kind, selected_plate) -> str | None:
        """Dispatch behavior for stream_context_plate_root."""
        return None


class SelectedRowRoot(SelectedPlateFileQueryTarget):
    name = "selected"
    is_selected_row_root = True

    @classmethod
    def plate_root(cls, selected_row, plate_root, state_surface_id):
        return plate_root, None

    @classmethod
    def for_is_selected_row_root_render_payload(cls, row, query, lines) -> None:
        if query.total_count != 0 or row is None:
            return
        if row.output_root and query.plate_path == row.root:
            lines.append(f'Related output: {row.output_root}')
            lines.append('Next: selected-plate-files --target output --kind result')

    @classmethod
    def cli_target_flag_prefix(cls):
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

    @classmethod
    def handle_stream_context_plate_root(cls, kind, selected_plate) -> str | None:
        if not kind.is_result:
            return None
        selected_row = selected_plate.selected_plate or {}
        source_root = selected_row.get('source_root')
        if isinstance(source_root, str) and source_root:
            return source_root
        return selected_plate.plate_root


class SourcePlateRoot(SelectedPlateFileQueryTarget):
    name = "source"

    @classmethod
    def plate_root(cls, selected_row, plate_root, state_surface_id):
        source_root = selected_row.get("source_root")
        if isinstance(source_root, str) and source_root:
            return source_root, None
        return plate_root, None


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


@dataclass(frozen=True, kw_only=True)
class PlateFileFilterOptionsMixin(DatasetTarget):
    """Shared kind, substring, and component filters for plate file requests."""

    kind: PlateFileKind | None = PlateFileKind.IMAGE
    path_contains: str | None = None
    component_filters: ComponentFilters = field(
        default=ComponentFilters(),
        metadata={AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: COMPONENT_FILTERS_DESCRIPTION},
    )


@dataclass(frozen=True, kw_only=True)
class PlateFileQueryOptionsMixin(
    PlateFileQueryPaginationFields,
    PlateFileFilterOptionsMixin,
):
    """Shared pagination and preview bounds for plate file query requests."""

    include_previews: bool = True
    max_preview_lines: int = 8
    max_preview_bytes: int = 64 * 1024

    def _query_option_tool_arguments(self) -> dict[str, JsonValue]:
        excluded = {
            field_info.name
            for field_info in dataclasses.fields(PlateFileFilterOptionsMixin)
        }
        return {
            field_info.name: getattr(self, field_info.name)
            for field_info in dataclasses.fields(PlateFileQueryOptionsMixin)
            if field_info.name not in excluded
        }


@dataclass(frozen=True, kw_only=True)
class PlateFileTargetFieldsMixin:
    """Shared local plate target, optional result directory, and pattern format."""

    plate_path: str
    result_directory: str | None = None
    pattern_format: str | None = None


@dataclass(frozen=True, kw_only=True)
class PlateFileStreamOptionsMixin(PlateFileFilterOptionsMixin):
    """Shared viewer streaming options for explicit and selected-plate stream requests."""

    file_paths: tuple[str, ...] = ()
    viewer_config_key: str = NapariViewer.config_key
    connection: ExecutionConnectionSpec = field(default_factory=ExecutionConnectionSpec)
    fresh_viewer: bool = False


@dataclass(frozen=True, kw_only=True)
class PlateImageSampleOptionsMixin(ImageSampleWindowFields):
    """Shared spatial sample window and resolution options for plate image sampling."""

    resolution_index: int | None = None
    max_auto_resolution_size: int = (
        PlateInspectionDefaults.DEFAULT_MAX_AUTO_RESOLUTION_SIZE
    )
    include_array_values: bool = True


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

    def result_only_auto_detection(
        self,
        service: object,
        *,
        available_types: tuple[str, ...],
        plate_path: Path,
        bounds: PlateInspectionBounds,
    ) -> PlatePathInspectionResult | None:
        """Run result-only inspection when auto-detecting without an explicit pattern."""
        if not self.detects_source_format or self.pattern_format is not None:
            return None
        return service._result_only_inspection(
            request=self,
            available_types=available_types,
            plate_path=plate_path,
            bounds=bounds,
        )


@dataclass(frozen=True)
class PlateImageSampleRequest(PlateImageSampleOptionsMixin, DatasetTarget):
    """Request a bounded pixel sample from an image exposed by a plate."""

    plate_path: str
    image_path: str
    pattern_format: str | None = None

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
class PlateFileQueryRequest(
    PlateFileQueryOptionsMixin,
    PlateFileTargetFieldsMixin,
):
    """Query image/result files exposed by a local plate inventory."""

    def explicit_result_directory_query(
        self,
        service: object,
        plate_path: Path,
    ) -> PlateFileQueryResult | None:
        """Execute an explicit result-directory query when requested."""
        if self.result_directory is None:
            return None
        return service._query_explicit_result_directory(self, plate_path)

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
class PlateFileStreamRequest(
    PlateFileStreamOptionsMixin,
    PlateFileTargetFieldsMixin,
):
    """Stream image or ROI files exposed by a local plate inventory to a viewer."""

    context_plate_path: str | None = None
    limit: int = 1
    display_config: NapariDisplayConfig | None = None
    source_receipt: AgentResourceRef | None = None

    def apply_display_config(self, config):
        """Overlay this request's display config when one was declared."""
        if self.display_config is None:
            return config
        return config.with_display_config(self.display_config)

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

    def for_request_stream_files(self, owner, warnings, inventory_plate_path, context, launch_context) -> PlateFileStreamResult:
        """Handle request presence for PlateStreamingService.stream_files."""
        if self.context_plate_path is not None:
            resolved_plate_path, path_errors = owner._plate_inspection_service.resolve_plate_path(self.plate_path)
            if path_errors:
                return PlateFileStreamResult(schema_version=SCHEMA_VERSION, plate_path=self.plate_path, requested_source_format=self.source_format, viewer_config_key=self.viewer_config_key, errors=path_errors, warnings=warnings)
            if resolved_plate_path is None:
                raise RuntimeError('Plate path resolution returned no path and no error.')
            inventory_plate_path = resolved_plate_path
        config = None
        connection = self.connection
        result = PlateFileStreamResult(schema_version=SCHEMA_VERSION, plate_path=str(inventory_plate_path), requested_source_format=self.source_format, detected_source_format=context.source_format, handler_class=type(context.handler).__name__, parser_class=context.for_context_stream_files(), viewer_config_key=self.viewer_config_key, connection=connection, requested_paths=self.file_paths, warnings=warnings)
        try:
            stream_context = replace(context, plate_path=inventory_plate_path)
            config = owner._streaming_config(self)
            connection = replace(self.connection, host=config.host, port=config.port, transport_mode=config.transport_mode, persistent=config.persistent)
            result = replace(result, viewer_type=config.viewer_family.viewer_type(), connection=connection)
            if self.result_directory is not None:
                query_kind = self.kind
                if (query_kind is None or not query_kind.is_result) or bool(self.component_filters):
                    raise ValueError("Explicit result-directory streaming requires kind='result' and no acquisition-component filter.")
                result_path = owner._plate_inspection_service.resolve_readable_path(self.result_directory)
                owner._report_progress('Resolving retained result inventory')
                inventory = owner._plate_inspection_service.result_directory_inventory(result_path)
                inventory_warnings = context.warnings
            else:
                owner._report_progress('Resolving plate file inventory')
                inventory, inventory_warnings = owner._plate_inspection_service.file_inventory(stream_context, kind=None if self.file_paths else self.kind)
            resolved_records = owner._resolve_records(self, inventory)
            image_paths, roi_paths, roi_component_metadata_by_path, skipped_records = owner._streamable_paths(resolved_records)
            if self.result_directory is not None and image_paths and (self.source_receipt is None):
                raise ValueError('Explicit result images require an exact source receipt; artifact filenames do not establish source identity.')
            all_warnings = inventory_warnings
            if skipped_records:
                all_warnings = (*all_warnings, AgentWarning(code='plate_file_stream_skipped_records', message='Only image records and ROI result artifacts can be streamed to viewers.'))
            if not image_paths and (not roi_paths):
                return replace(result, resolved_records=owner._record_summaries(resolved_records), skipped_records=owner._record_summaries(skipped_records), errors=(AgentError(code='plate_file_stream_no_streamable_records', message='The resolved plate file records did not include any streamable images or ROI artifacts.'),), warnings=all_warnings)
            read_backend = stream_context.handler.get_primary_backend(stream_context.plate_path, stream_context.filemanager)
            if self.result_directory is not None:
                read_backend = Backend.DISK.value
            if self.source_receipt is None:
                image_request_type = ImageStreamingRequest
                source_projection = owner._inventory_source_projection(resolved_records, stream_context)
                producer = None
            else:
                image_request_type = FullWindowImageStreamingRequest
                source_projection, producer = owner._receipt_source_projection(self, resolved_records, stream_context)
            owner._report_progress('Checking managed viewer lifecycle and readiness')
            viewer = StreamingViewerLifecycle.get_or_create_visualizer(filemanager=stream_context.filemanager, config=config, fresh=self.fresh_viewer, ready_timeout=30.0, launch_context=launch_context)
            owner._report_progress('Managed viewer ready; preparing selected artifacts')
            streaming_service = StreamingService(filemanager=stream_context.filemanager, microscope_handler=stream_context.handler, plate_path=stream_context.plate_path)
            status_messages: list[str] = []
            record_status = partial(owner._record_stream_status, status_messages)
            if image_paths:
                streaming_service.stream_images(image_request_type(viewer=viewer, config=config, status_callback=record_status, error_callback=record_status, filenames=image_paths, read_backend=read_backend, source_projection=source_projection, producer=producer))
            if roi_paths:
                roi_producer = ViewerStreamProducer.from_identities((StreamProducerIdentity.fixed_output(FixedStreamProducerIdentityKind.MANUAL, record.key) for record in resolved_records if record.for_record_stream_files()))
                roi_streaming_service = StreamingService(filemanager=context.filemanager, microscope_handler=context.handler, plate_path=context.plate_path)
                roi_streaming_service.stream_rois(RoiStreamingRequest(viewer=viewer, config=config, status_callback=record_status, error_callback=record_status, roi_filenames=roi_paths, component_metadata_by_path=roi_component_metadata_by_path, producer=roi_producer, require_source_metadata=self.result_directory is not None))
            owner._report_progress('Selected artifacts published and viewer settlement completed')
        except ViewerGraphicalSessionUnavailableError as exc:
            return replace(
                result,
                viewer_type=None if config is None else config.viewer_family.viewer_type(),
                connection=connection,
                errors=(owner.interactive_viewer_unavailable_error(exc, plate_path=self.plate_path),),
            )
        except DetachedViewerLaunchFailure as exc:
            return replace(
                result,
                viewer_type=None if config is None else config.viewer_family.viewer_type(),
                connection=connection,
                errors=(owner.detached_viewer_launch_error(exc),),
            )
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return replace(
                result,
                viewer_type=None if config is None else config.viewer_family.viewer_type(),
                connection=connection,
                errors=(owner.stream_failed_error(exc, plate_path=self.plate_path),),
            )
        return replace(result, resolved_records=owner._record_summaries(resolved_records), streamed_image_paths=image_paths, streamed_roi_paths=roi_paths, skipped_records=owner._record_summaries(skipped_records), status_messages=tuple(status_messages), warnings=all_warnings)


@dataclass(frozen=True)
class PlateFileQueryRecordSummary(PlateFileRecordIdentityMixin):
    """One unified file record returned by a plate file query."""

    metadata: JsonObject = field(default_factory=dict)
    file_format: str | None = None
    preview: PlateInspectionResultFilePreview | None = None

    def render_query_lines(
        self,
        *,
        suffix: str,
        format_text: Callable[[object], str],
        preview_lines: Callable[[PlateInspectionResultFilePreview | None], list[str]],
    ) -> list[str]:
        """Render compact query summary lines owned by this file record."""
        head = f"- {self.kind.value} {self.key}"
        if self.source_path is not None:
            return [f"{head} -> {self.source_path}{suffix}"]
        if self.full_path is not None:
            return [
                f"{head} type={format_text(self.file_format)} -> {self.full_path}{suffix}",
                *preview_lines(self.preview),
            ]
        return [f"{head}{suffix}"]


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
class PlateImageSampleResult(
    OptionalPlateVirtualPathFieldsMixin,
    AgentResultEnvelope,
):
    """Bounded image sample resolved through plate virtual-workspace metadata."""

    plate_path: str
    requested_image_path: str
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
