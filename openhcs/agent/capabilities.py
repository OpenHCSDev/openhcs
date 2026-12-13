"""Capability registry for OpenHCS microscopy-specific agent integrations."""

from __future__ import annotations

from arraypipe.agent.capability_declarations import (
    AgentFromFieldsServiceInvocation,
    ProgressAcknowledgedCapability,
)
from arraypipe.agent.capability_transport import ToolName, tool_name
from arraypipe.agent.dataset_capabilities import DatasetPathCapability
from openhcs.agent.dto.plate_synthetic_dto import (
    SyntheticPlateGenerationRequest,
    SyntheticPlateGenerationResult,
)


class GenerateSyntheticPlateCapability(
    ProgressAcknowledgedCapability, DatasetPathCapability
):
    wire_name = ToolName("generate_synthetic_plate")
    cli_command = "generate-synthetic-plate"
    cli_aliases = ("synthetic-plate",)
    title = "Generate synthetic plate"
    description = (
        "Generates a bounded synthetic microscopy plate using the same "
        "SyntheticMicroscopyGenerator surfaced by the UI generator window. "
        "Use it to create small multi-channel, overlapping-site fixtures "
        f"before inspecting them with {tool_name('inspect_dataset_path')}."
    )
    service = "synthetic_plate_generation"
    mutating = True
    side_effects = ("writes_local_plate_files",)
    data_exposure = ("local_output_path", "generated_image_file_names")
    security_requirements = ("AgentPathPolicy writable root",)
    input_contract = SyntheticPlateGenerationRequest
    output_contract = SyntheticPlateGenerationResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.synthetic_plate_service,
        method=lambda service, request: service.generate(request),
    )
