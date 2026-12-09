from __future__ import annotations

import dataclasses
from dataclasses import dataclass, field
from enum import Enum

from python_introspect import JsonObject, JsonValue

from openhcs.domains.microscopy.plate.plate_image_records import PlateVirtualPathFieldsMixin
from openhcs.domains.microscopy.plate.plate_result_preview import PlateResultFilePreview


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
class PlateInspectionImageRecordSummary(PlateVirtualPathFieldsMixin):
    """One bounded image record exposed by plate inventory inspection."""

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
class PlateInspectionResultFilePreview(PlateResultFilePreview):
    """Bounded preview for one analysis artifact."""

    def render_preview_lines(self, owner) -> list[str]:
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
