from __future__ import annotations

from dataclasses import dataclass, field


from formbridge.contracts import (
    AGENT_CLI_ARGUMENT_METADATA_KEY,
    AgentDataclassCliRequest,
    AgentResultEnvelope,
    CliArgument,
)
from openhcs.domains.microscopy.plate.synthetic_plate_generation import (
    SYNTHETIC_PLATE_GENERATION_PROFILE,
    SyntheticPlateFormat,
    SyntheticPlateGenerationParameters,
)


@dataclass(frozen=True, kw_only=True)
class SyntheticPlateGenerationRequest(
    AgentDataclassCliRequest,
    SyntheticPlateGenerationParameters,
):
    """Request a bounded synthetic microscopy plate for MCP-driven workflows."""

    output_dir: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                positional=True,
                help="Synthetic plate output directory under OPENHCS_AGENT_WRITE_ROOTS.",
            ),
        },
    )
    partition_values: tuple[str, ...] = field(
        default=SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.partition_values,
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--partition-value",),
                action="append",
                help="Partition value to generate. Repeat for several.",
            ),
        },
    )
    openhcs_format: bool = field(
        default=SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.openhcs_format,
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--openhcs-format",),
                action="store_true",
                help="Also write openhcs_metadata.json for the generated plate.",
            ),
        },
    )
    include_all_components: bool = field(
        default=SYNTHETIC_PLATE_GENERATION_PROFILE.default_request.include_all_components,
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--omit-singleton-components",),
                action="store_false",
                help="Let the generator omit singleton filename components.",
            ),
        },
    )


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
