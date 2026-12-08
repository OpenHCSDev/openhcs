from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from formbridge.contracts import AgentError, AgentWarning
from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionConfidence,
    PlateInspectionParseSummary,
    PlateInspectionStatus,
    PlateInspectionWorkspacePreparation,
    PlateWorkspacePreparationOperation,
)
from openhcs.core.config.pipeline_config import GlobalPipelineConfig, PathPlanningConfig
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.dataset_sources.source import (
    DatasetSource,
    PreparedWorkspaceSource,
)

from polystore.filemanager import FileManager


class PlateInspectionText:
    """Static user-facing text for plate inspection issues and advice."""

    LOCAL_PATH_HINT = "Pass a plate folder under OPENHCS_AGENT_READ_ROOTS."
    DIRECTORY_HINT = "The inspection target must be a local directory."
    HANDLER_HINT = "Check source_format or make sure microscope metadata is present."
    LISTING_HINT = "The selected handler could not list image files read-only."
    NO_IMAGES_HINT = (
        "Check that image files exist under the plate root or selected source layout."
    )
    RESULT_FILES_AVAILABLE_HINT = (
        "This root has analysis result artifacts but no inspectable image "
        "inventory. Query result files, or inspect viewer payloads if the run "
        "streamed images."
    )
    PARSER_HINT = (
        "The selected handler has no filename parser available for read-only parsing."
    )
    PARSE_LIMIT_HINT = (
        "Increase max_files_to_parse if full filename coverage is needed."
    )
    LOW_PARSE_COVERAGE_HINT = (
        "This may be the wrong folder, source_format, or pattern_format. "
        "Inspect a more specific image folder or pass an explicit source_format."
    )
    RAW_WORKSPACE_PREPARATION_REASON = (
        "Raw microscope layouts usually need initialize_workspace before execution; "
        "this inspection did not mutate the plate."
    )
    PREPARED_WORKSPACE_REASON = (
        "OpenHCS metadata is already present; read-only inspection did not need "
        "workspace preparation."
    )


class PlateInspectionFileManagerFactory:
    """Create the FileManager expected by microscope handlers."""

    def create(self) -> FileManager:
        from polystore.base import ensure_storage_registry, storage_registry
        from polystore.filemanager import FileManager

        ensure_storage_registry()
        return FileManager(storage_registry)


@dataclass(frozen=True)
class PlateInspectionContext:
    """Resolved plate IO context shared by inspection, sampling, and streaming."""

    plate_path: Path
    filemanager: FileManager
    handler: DatasetSource
    parser: FilenameParser | None
    warnings: tuple[AgentWarning, ...] = ()

    @property
    def source_format(self) -> str:
        return self.handler.source_name

    def for_context_stream_files(self):
        """Handle context presence for PlateStreamingService.stream_files."""
        return None if self.parser is None else type(self.parser).__name__


@dataclass(frozen=True)
class PlateInspectionParseCoverage:
    """Parsed filename coverage for confidence and agent-facing warnings."""

    attempted_file_count: int
    parsed_file_count: int

    LOW_COVERAGE_MIN_ATTEMPTED = 10
    LOW_COVERAGE_RATIO = 0.5

    @classmethod
    def from_summary(
        cls,
        summary: PlateInspectionParseSummary,
    ) -> PlateInspectionParseCoverage:
        return cls(
            attempted_file_count=summary.attempted_file_count,
            parsed_file_count=summary.parsed_file_count,
        )

    @property
    def ratio(self) -> float:
        if self.attempted_file_count <= 0:
            return 0.0
        return self.parsed_file_count / self.attempted_file_count

    @property
    def is_low(self) -> bool:
        return (
            self.attempted_file_count >= self.LOW_COVERAGE_MIN_ATTEMPTED
            and self.ratio < self.LOW_COVERAGE_RATIO
        )

    @property
    def percent(self) -> float:
        return self.ratio * 100.0


class PlateInspectionStatusPolicy:
    """Derive status and confidence from inspection evidence."""

    def status(
        self,
        *,
        errors: tuple[AgentError, ...],
        warnings: tuple[AgentWarning, ...],
    ) -> PlateInspectionStatus:
        if errors:
            return PlateInspectionStatus.ERROR
        if warnings:
            return PlateInspectionStatus.PARTIAL
        return PlateInspectionStatus.OK

    def confidence(
        self,
        *,
        errors: tuple[AgentError, ...],
        image_file_count: int,
        parse_coverage: PlateInspectionParseCoverage,
    ) -> PlateInspectionConfidence:
        if errors:
            return PlateInspectionConfidence.NONE
        if not image_file_count:
            return PlateInspectionConfidence.LOW
        if parse_coverage.parsed_file_count <= 0:
            return PlateInspectionConfidence.LOW
        if parse_coverage.is_low:
            return PlateInspectionConfidence.LOW
        if parse_coverage.ratio < 1.0:
            return PlateInspectionConfidence.MEDIUM
        return PlateInspectionConfidence.HIGH


class PlateInspectionWorkspacePreparationPolicy:
    """Describe mutating workspace preparation without performing it."""

    def for_microscope(
        self,
        source_format: str,
    ) -> PlateInspectionWorkspacePreparation:

        if (
            source_format
            == PreparedWorkspaceSource.require_registered_source().source_name
        ):
            return PlateInspectionWorkspacePreparation(
                read_only_inspection=True,
                required_before_execution=False,
                operation=PlateWorkspacePreparationOperation.NONE,
                reason=PlateInspectionText.PREPARED_WORKSPACE_REASON,
            )
        return PlateInspectionWorkspacePreparation(
            read_only_inspection=True,
            required_before_execution=True,
            operation=PlateWorkspacePreparationOperation.INITIALIZE_WORKSPACE,
            reason=PlateInspectionText.RAW_WORKSPACE_PREPARATION_REASON,
        )


class PlateInspectionPathPlanningConfigProvider:
    """Resolve the saved global path-planning config used for result discovery."""

    def path_planning_config(self) -> PathPlanningConfig:
        from objectstate import get_saved_global_config

        global_config = get_saved_global_config(GlobalPipelineConfig)
        if global_config is None:
            return PathPlanningConfig()
        return global_config.path_planning_config
