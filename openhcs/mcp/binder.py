"""OpenHCS MCP server profile."""

from __future__ import annotations

from arraypipe.mcp.server import McpServerProfile
from enum import Enum
from functools import cached_property
from pathlib import Path
from arraypipe.agent.context import AgentContext
from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.dto.dataset_inspection import (
    DatasetPathInspectionRequest,
    DatasetPathInspectionResult,
)
from arraypipe.agent.path_policy import AgentPathPolicy, AgentPathPolicyError
from arraypipe.agent.services.dataset_inspection_service import DatasetInspectionService
from arraypipe.agent.services.function_catalog_service_base import (
    FunctionCatalogServiceABC,
)
from arraypipe.application import Application
from formbridge.contracts import AgentError
import openhcs.agent.services.llm_context_service  # noqa: F401  (registers OpenHCS authoring context sections)
import openhcs.agent.ui_bridge_application  # noqa: F401  (declares the OpenHCS bridge application)
from openhcs.agent.dto.plate_synthetic_dto import (
    SyntheticPlateGenerationRequest,
    SyntheticPlateGenerationResult,
)
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.application.zmq_config import OpenHCSZMQConfig
from openhcs.demo.synthetic_data import SyntheticMicroscopyGenerator
from openhcs.domains.microscopy.plate.synthetic_plate_generation import (
    SYNTHETIC_PLATE_GENERATION_PROFILE,
    SyntheticPlateFormat,
    SyntheticPlateGenerationProfile,
)
from openhcs.pyqt_gui.config import load_cached_ui_execution_endpoint_sync

class SyntheticPlateGenerationIssueCode(str, Enum):
    """Structured issue codes returned by synthetic plate generation."""

    hint: str

    def __new__(cls, value: str, hint: str) -> SyntheticPlateGenerationIssueCode:
        member = str.__new__(cls, value)
        member._value_ = value
        member.hint = hint
        return member

    PATH_POLICY_REJECTED = (
        "synthetic_plate_path_policy_rejected",
        "Pass output_dir under OPENHCS_AGENT_WRITE_ROOTS.",
    )
    OUTPUT_PATH_NOT_DIRECTORY = (
        "synthetic_plate_output_path_not_directory",
        "The synthetic plate output path must be a directory or creatable.",
    )
    INVALID_ARGUMENT = (
        "synthetic_plate_invalid_argument",
        "Use bounded positive dimensions and at least one well.",
    )
    GENERATION_FAILED = (
        "synthetic_plate_generation_failed",
        "Retry with a smaller plate or inspect the generator arguments.",
    )
class SyntheticPlateGenerationService:
    """Generate bounded synthetic microscopy plates through the shared generator."""

    def __init__(
        self,
        path_policy: AgentPathPolicy | None = None,
        dataset_inspection_service: DatasetInspectionService | None = None,
        profile: SyntheticPlateGenerationProfile = SYNTHETIC_PLATE_GENERATION_PROFILE,
    ) -> None:
        self._path_policy = path_policy or AgentPathPolicy.from_environment()
        self._dataset_inspection_service = (
            dataset_inspection_service or DatasetInspectionService(self._path_policy)
        )
        self._profile = profile

    def generate(
        self,
        request: SyntheticPlateGenerationRequest,
    ) -> SyntheticPlateGenerationResult:
        try:
            output_dir = self._path_policy.assert_writable(request.output_dir)
        except AgentPathPolicyError as exc:
            return self._issue_result(
                request, SyntheticPlateGenerationIssueCode.PATH_POLICY_REJECTED, exc
            )
        try:
            self._profile.validate(request)
            self._prepare_output_dir(output_dir)
            self._generate_dataset(request, output_dir)
        except ValueError as exc:
            return self._issue_result(
                request,
                SyntheticPlateGenerationIssueCode.INVALID_ARGUMENT,
                exc,
                output_dir=output_dir,
            )
        except NotADirectoryError as exc:
            return self._issue_result(
                request,
                SyntheticPlateGenerationIssueCode.OUTPUT_PATH_NOT_DIRECTORY,
                exc,
                output_dir=output_dir,
            )
        except Exception as exc:
            return self._issue_result(
                request,
                SyntheticPlateGenerationIssueCode.GENERATION_FAILED,
                exc,
                output_dir=output_dir,
            )

        inspection = self._dataset_inspection_service.inspect(
            DatasetPathInspectionRequest.from_fields(
                dataset_path=str(output_dir),
                max_sample_files=request.sample_file_limit,
            )
        )
        sampled_files = self._sampled_image_paths_from_inspection(inspection)
        return self._result_from_request(
            request,
            output_dir=str(output_dir),
            image_count=inspection.image_files.count,
            sampled_image_files=sampled_files,
            truncated_image_count=inspection.image_files.truncated_file_count,
            metadata_file_path=inspection.metadata_file_path,
            detected_source_format=inspection.detected_source_format,
            handler_class=inspection.handler_class,
            errors=inspection.errors,
            warnings=inspection.warnings,
        )

    def _generate_dataset(
        self,
        request: SyntheticPlateGenerationRequest,
        output_dir: Path,
    ) -> None:
        generator = SyntheticMicroscopyGenerator(
            output_dir=str(output_dir),
            grid_size=(request.grid_rows, request.grid_cols),
            tile_size=(request.tile_width, request.tile_height),
            overlap_percent=request.overlap_percent,
            stage_error_px=request.stage_error_px,
            wavelengths=request.wavelengths,
            z_stack_levels=request.z_stack_levels,
            num_cells=request.num_cells,
            shared_cell_fraction=request.shared_cell_fraction,
            wells=list(request.partition_values),
            format=self._profile.format_from_value(request.format).value,
            openhcs_format=request.openhcs_format,
            include_all_components=request.include_all_components,
            random_seed=request.random_seed,
        )
        generator.generate_dataset()

    @staticmethod
    def _prepare_output_dir(output_dir: Path) -> None:
        if output_dir.exists() and not output_dir.is_dir():
            raise NotADirectoryError(str(output_dir))
        output_dir.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def _sampled_image_paths_from_inspection(
        inspection: DatasetPathInspectionResult,
    ) -> tuple[str, ...]:
        sampled_records = inspection.image_files.sampled_records
        if sampled_records:
            return tuple(record.virtual_path for record in sampled_records)
        return inspection.image_files.sampled_files

    def _result_from_request(
        self,
        request: SyntheticPlateGenerationRequest,
        *,
        output_dir: str,
        image_count: int = 0,
        sampled_image_files: tuple[str, ...] = (),
        truncated_image_count: int = 0,
        metadata_file_path: str | None = None,
        detected_source_format: str | None = None,
        handler_class: str | None = None,
        errors: tuple[AgentError, ...] = (),
        warnings: tuple[AgentError, ...] = (),
    ) -> SyntheticPlateGenerationResult:
        return SyntheticPlateGenerationResult(
            schema_version=SCHEMA_VERSION,
            output_dir=output_dir,
            requested_format=self._result_format(request),
            grid_size=(request.grid_rows, request.grid_cols),
            tile_size=(request.tile_width, request.tile_height),
            overlap_percent=request.overlap_percent,
            stage_error_px=request.stage_error_px,
            partition_values=request.partition_values,
            wavelengths=request.wavelengths,
            z_stack_levels=request.z_stack_levels,
            num_cells=request.num_cells,
            shared_cell_fraction=request.shared_cell_fraction,
            image_count=image_count,
            sampled_image_files=sampled_image_files,
            truncated_image_count=truncated_image_count,
            metadata_file_path=metadata_file_path,
            detected_source_format=detected_source_format,
            handler_class=handler_class,
            include_all_components=request.include_all_components,
            errors=errors,
            warnings=warnings,
        )

    def _issue_result(
        self,
        request: SyntheticPlateGenerationRequest,
        code: SyntheticPlateGenerationIssueCode,
        exc: Exception,
        *,
        output_dir: Path | None = None,
    ) -> SyntheticPlateGenerationResult:
        resolved_dir = str(output_dir) if output_dir is not None else request.output_dir
        return self._result_from_request(
            request,
            output_dir=resolved_dir,
            errors=(
                AgentError.from_exception(
                    code.value, exc, hint=code.hint, path=resolved_dir
                ),
            ),
        )

    def _result_format(
        self,
        request: SyntheticPlateGenerationRequest,
    ) -> SyntheticPlateFormat:
        try:
            return self._profile.format_from_value(request.format)
        except ValueError:
            return self._profile.default_request.format
class OpenHCSAgentContext(AgentContext):
    """OpenHCS's microscopy agent services on top of ArrayPipe's AgentContext."""

    @classmethod
    def coerce_optional(cls, value: object) -> OpenHCSAgentContext | None:
        return value if isinstance(value, cls) else None

    def execution_endpoint(self) -> OpenHCSZMQConfig:
        """The running GUI's execution endpoint, as its UI config last published it."""
        return load_cached_ui_execution_endpoint_sync()

    @cached_property
    def synthetic_plate_service(self) -> SyntheticPlateGenerationService:
        return SyntheticPlateGenerationService(
            self.path_policy,
            self.dataset_inspection_service,
        )
class HostedOpenHCSAgentContext(OpenHCSAgentContext):
    """The hosted server's context: a self-contained in-process catalog, no GUI endpoint."""

    @cached_property
    def function_catalog(self) -> FunctionCatalogServiceABC:
        return FunctionCatalogService()
def create_agent_context() -> OpenHCSAgentContext:
    return OpenHCSAgentContext(
        path_policy=AgentPathPolicy.from_environment(),
        session_transport_config=load_cached_ui_execution_endpoint_sync(),
    )
def create_hosted_agent_context() -> OpenHCSAgentContext:
    """Create the self-contained catalog authority used by hosted MCP."""
    return HostedOpenHCSAgentContext(
        path_policy=AgentPathPolicy.from_environment(),
        session_transport_config=Application.active().zmq_config,
    )




class OpenHCSMcpServerProfile(McpServerProfile):
    """Registers OpenHCS's MCP context factories with the kernel."""

    application = "openhcs"

    @classmethod
    def create_agent_context(cls) -> OpenHCSAgentContext:
        return create_agent_context()

    @classmethod
    def create_hosted_agent_context(cls) -> OpenHCSAgentContext:
        return create_hosted_agent_context()
