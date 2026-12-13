"""Compact renderer for OpenHCS synthetic microscopy plate generation results."""

from __future__ import annotations

from arraypipe.mcp.dev_client_render_options import McpDevOutputRenderOptions
from arraypipe.mcp.dev_client_renderers.dataset import _dimensions_text
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from openhcs.agent.dto.plate_synthetic_dto import SyntheticPlateGenerationResult


class SyntheticPlateGenerationRenderer(McpDevOutputRenderer):
    """Compact renderer for synthetic plate generation results."""

    output_contract = SyntheticPlateGenerationResult
    unavailable_summary = "Synthetic plate generation: unavailable"

    @classmethod
    def render_payload(
        cls,
        payload: SyntheticPlateGenerationResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        if payload.errors:
            return "Synthetic plate generation: failed"
        lines = [
            f"Synthetic plate: {payload.output_dir}",
            (
                "Geometry: "
                f"grid={_dimensions_text(payload.grid_size)} "
                f"tile={_dimensions_text(payload.tile_size)} "
                f"overlap={payload.overlap_percent}% "
                f"stage_error_px={payload.stage_error_px}"
            ),
            (
                "Content: "
                f"partition_values={cls.sequence_text(payload.partition_values)} "
                f"channels={payload.wavelengths} "
                f"z={payload.z_stack_levels} "
                f"cells={payload.num_cells} "
                f"shared_fraction={payload.shared_cell_fraction}"
            ),
            (
                "Files: "
                f"images={payload.image_count} "
                f"sampled={len(payload.sampled_image_files)} "
                f"truncated={payload.truncated_image_count}"
            ),
            (
                "Metadata: "
                f"file={cls.text(payload.metadata_file_path)} "
                f"microscope={cls.text(payload.detected_source_format)} "
                f"handler={cls.text(payload.handler_class)}"
            ),
        ]
        if payload.sampled_image_files:
            lines.append("Sample images:")
            lines.extend(f"- {path}" for path in payload.sampled_image_files[:12])
        lines.append(f"Next: inspect-dataset {payload.output_dir}")
        lines.append(f"Next: query-dataset-files {payload.output_dir} --limit 10")
        return "\n".join(lines)
