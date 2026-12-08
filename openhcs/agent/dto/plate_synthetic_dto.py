from __future__ import annotations

import dataclasses
from dataclasses import dataclass

from python_introspect import JsonValue

from formbridge.contracts import AgentResultEnvelope
from openhcs.agent.dto import _dto_wire_value
from openhcs.core.plate.synthetic_plate_generation import (
    SYNTHETIC_PLATE_GENERATION_PROFILE,
    SyntheticPlateFormat,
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
