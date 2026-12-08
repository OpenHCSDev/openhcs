from __future__ import annotations

import dataclasses
from dataclasses import dataclass, field

from python_introspect import JsonObject, JsonValue, to_jsonable
from zmqruntime.config import TransportMode

from formbridge.contracts import AgentResultEnvelope
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.plate import (
    DatasetTarget,
    PlateFileFilterOptionsMixin,
    PlateFileQueryOptionsMixin,
    PlateFileQueryRequest,
    PlateFileQueryResult,
    PlateFileStreamOptionsMixin,
    PlateFileStreamRequest,
    PlateFileStreamResult,
    PlateImageSampleOptionsMixin,
    PlateImageSampleRequest,
    PlateImageSampleResult,
    PlatePathInspectionRequest,
    PlatePathInspectionResult,
    SelectedPlateFileQueryTarget,
    SelectedRowRoot,
)
from openhcs.agent.dto.plate_inspection_summary_dto import (
    MaxSampleFilesMaxComponentValuesMixin,
    PlateInspectionDefaults,
)
from openhcs.core.axes.component_filters import ComponentFilters
from openhcs.core.config.streaming_config_declarations import NapariViewer
from openhcs.core.dataset_sources.source import AutoDetectedSource
from openhcs.core.plate.plate_file_inventory import (
    PlateFileInventoryQuery,
    PlateFileKind,
    PlateFileKindSelection,
)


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
            field_info.name: to_jsonable(getattr(self, field_info.name))
            for field_info in dataclasses.fields(SelectedPlateTargetOptions)
        }


@dataclass(frozen=True)
class SelectedPlateFileFilterOptions(
    PlateFileFilterOptionsMixin,
    SelectedPlateTargetOptions,
):
    """Shared file filtering controls for selected-plate operations."""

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
class SelectedPlateFileQueryRequest(
    PlateFileQueryOptionsMixin,
    SelectedPlateFileFilterOptions,
):
    """Query files for the plate currently selected in the UI."""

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
            **self._query_option_tool_arguments(),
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
class SelectedPlateImageSampleRequest(
    PlateImageSampleOptionsMixin,
    SelectedPlateTargetOptions,
):
    """Sample one image from the plate currently selected in the UI."""

    image_path: str | None = None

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
            field_info.name: to_jsonable(getattr(self, field_info.name))
            for field_info in dataclasses.fields(self)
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
class SelectedPlateFileStreamRequest(
    PlateFileStreamOptionsMixin,
    SelectedPlateFileFilterOptions,
):
    """Stream files from the plate currently selected in the UI."""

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


@dataclass(frozen=True, kw_only=True)
class SelectedPlateResultEnvelope(AgentResultEnvelope):
    """Shared selected-plate target context for UI selected-plate results."""

    selected_plate: JsonObject = field(default_factory=dict)
    target: type[SelectedPlateFileQueryTarget] = SelectedRowRoot


@dataclass(frozen=True, kw_only=True)
class SelectedPlateImageInspectionResult(SelectedPlateResultEnvelope):
    """Image inspection for the single plate currently selected in the UI."""

    inspection: PlatePathInspectionResult | None = None

    def render_inspection_line(
        self,
        renderer: object,
        *,
        target_prefix: str,
    ) -> str:
        """Render the owned inspection payload or explicit empty placeholder."""
        return (
            "Inspection: <none>"
            if self.inspection is None
            else renderer.inspection_text(
                self.inspection,
                lambda image_path: f"selected-plate-sample {target_prefix}{image_path}",
            )
        )


@dataclass(frozen=True, kw_only=True)
class SelectedPlateFileQueryResult(SelectedPlateResultEnvelope):
    """File query for the single plate currently selected in the UI."""

    query: PlateFileQueryResult | None = None


@dataclass(frozen=True, kw_only=True)
class SelectedPlateImageSampleResult(SelectedPlateResultEnvelope):
    """Bounded image sample for the single plate currently selected in the UI."""

    image_path: str | None = None
    auto_selected_image_path: bool = False
    sample: PlateImageSampleResult | None = None

    def render_sample_line(
        self,
        renderer: object,
        options: object,
    ) -> str:
        """Render the owned image sample payload or explicit empty placeholder."""
        return (
            "Sample: <none>"
            if self.sample is None
            else renderer.render_payload(self.sample, options)
        )


@dataclass(frozen=True, kw_only=True)
class SelectedPlateFileStreamResult(SelectedPlateResultEnvelope):
    """Streaming result for the single plate currently selected in the UI."""

    stream: PlateFileStreamResult | None = None

    def render_stream_line(
        self,
        renderer: object,
        options: object,
    ) -> str:
        """Render the owned file stream payload or explicit empty placeholder."""
        return (
            "Stream: <none>"
            if self.stream is None
            else renderer.render_payload(self.stream, options)
        )
