from __future__ import annotations

from arraypipe.mcp.dev_client_render_options import McpDevOutputRenderOptions
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from python_introspect import dataclass_from_mapping

from openhcs.agent.dto.plate_selected_dto import (
    SelectedPlateFileQueryResult,
    SelectedPlateFileStreamResult,
    SelectedPlateImageInspectionResult,
    SelectedPlateImageSampleResult,
)
from openhcs.agent.dto.plate_synthetic_dto import SyntheticPlateGenerationResult
from arraypipe.agent.dto.session import DatasetRowState
from openhcs.mcp.dev_client_renderers.plate import (
    PlateFileQueryRenderer,
    PlateFileStreamRenderer,
    PlateImageSampleRenderer,
    PlateInspectionRenderer,
    _dimensions_text,
)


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
        lines.append(f"Next: inspect-plate {payload.output_dir}")
        lines.append(f"Next: query-plate-files {payload.output_dir} --limit 10")
        return "\n".join(lines)


class SelectedPlateRenderer(McpDevOutputRenderer):
    """Shared header of results scoped to the plate selected in the UI.

    Declares no output contract; each selected-plate result renders its nested
    plate result through that result's own renderer.
    """

    @classmethod
    def selected_plate_line(cls, payload) -> str:
        row = cls.selected_row(payload)
        return (
            "Selected plate: "
            f"{cls.text(None if row is None else row.name)} "
            f"root={cls.text(None if row is None else row.root)} "
            f"target={payload.target.name}"
        )

    @classmethod
    def selected_row(cls, payload) -> DatasetRowState | None:
        """The selected PlateManager row, declared by its state DTO."""
        return (
            dataclass_from_mapping(DatasetRowState, payload.selected_plate)
            if payload.selected_plate
            else None
        )


class SelectedPlateImagesRenderer(SelectedPlateRenderer):
    """Compact renderer for selected-plate image inspection."""

    output_contract = SelectedPlateImageInspectionResult
    unavailable_summary = "Selected plate images: unavailable"

    @classmethod
    def render_payload(
        cls,
        payload: SelectedPlateImageInspectionResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        lines = [cls.selected_plate_line(payload)]
        if payload.errors:
            return "\n".join(("Selected plate images: failed", *lines))
        target_prefix = (
            payload.target.cli_target_flag_prefix()
        )
        lines.append(
            payload.render_inspection_line(
                PlateInspectionRenderer,
                target_prefix=target_prefix,
            )
        )
        return "\n".join(lines)


class SelectedPlateFilesRenderer(SelectedPlateRenderer):
    """Compact renderer for selected-plate file queries."""

    output_contract = SelectedPlateFileQueryResult
    unavailable_summary = "Selected plate files: unavailable"

    @classmethod
    def render_payload(
        cls,
        payload: SelectedPlateFileQueryResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        lines = [cls.selected_plate_line(payload)]
        if payload.errors:
            return "\n".join(("Selected plate files: failed", *lines))
        query = payload.query
        if query is None:
            lines.append("Query: <none>")
            return "\n".join(lines)
        lines.append(PlateFileQueryRenderer.render_payload(query, options))
        row = cls.selected_row(payload)
        payload.target.for_is_selected_row_root_render_payload(row, query, lines)
        return "\n".join(lines)


class SelectedPlateSampleRenderer(SelectedPlateRenderer):
    """Compact renderer for selected-plate image sampling."""

    output_contract = SelectedPlateImageSampleResult
    unavailable_summary = "Selected plate sample: <unavailable>"

    @classmethod
    def render_payload(
        cls,
        payload: SelectedPlateImageSampleResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        lines = [
            cls.selected_plate_line(payload),
            (
                f"Selected image: {cls.text(payload.image_path)} "
                f"auto={payload.auto_selected_image_path}"
            ),
        ]
        if payload.errors:
            return "\n".join(("Selected plate sample: failed", *lines))
        lines.append(
            payload.render_sample_line(PlateImageSampleRenderer, options)
        )
        return "\n".join(lines)


class SelectedPlateStreamRenderer(SelectedPlateRenderer):
    """Compact renderer for selected-plate file streaming."""

    output_contract = SelectedPlateFileStreamResult
    unavailable_summary = "Selected plate stream: unavailable"

    @classmethod
    def render_payload(
        cls,
        payload: SelectedPlateFileStreamResult,
        options: McpDevOutputRenderOptions,
    ) -> str:
        header = cls.selected_plate_line(payload)
        if payload.errors:
            return "\n".join(("Selected plate stream: failed", header))
        return "\n".join(
            (
                header,
                payload.render_stream_line(PlateFileStreamRenderer, options),
            )
        )
