from __future__ import annotations

from dataclasses import dataclass, field

from typing import Annotated

from python_introspect import JsonObject, RegisteredClassChoices

from formbridge.contracts import AgentDataclassCliRequest, AgentResultEnvelope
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
)


@dataclass(frozen=True)
class SelectedPlateTargetOptions(DatasetTarget):
    """Shared target controls for PlateManager-selected plate operations."""

    pattern_format: str | None = None
    target: Annotated[
        type[SelectedPlateFileQueryTarget],
        RegisteredClassChoices(SelectedPlateFileQueryTarget),
    ] = SelectedRowRoot


@dataclass(frozen=True)
class SelectedPlateFileFilterOptions(
    PlateFileFilterOptionsMixin,
    SelectedPlateTargetOptions,
):
    """Shared file filtering controls for selected-plate operations."""

    limit: int = 1


@dataclass(frozen=True)
class SelectedPlateImageInspectionRequest(
    MaxSampleFilesMaxComponentValuesMixin,
    SelectedPlateTargetOptions,
    AgentDataclassCliRequest,
):
    """Inspect images for the plate currently selected in the UI."""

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
    AgentDataclassCliRequest,
):
    """Query files for the plate currently selected in the UI."""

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
    AgentDataclassCliRequest,
):
    """Sample one image from the plate currently selected in the UI."""

    image_path: str | None = None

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
    AgentDataclassCliRequest,
):
    """Stream files from the plate currently selected in the UI."""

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
