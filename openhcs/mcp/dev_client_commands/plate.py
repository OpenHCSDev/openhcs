"""Plate and selected-plate command declarations."""

from __future__ import annotations

import argparse

from python_introspect import JsonValue
from openhcs.agent.capability_declarations import agent_capabilities
from openhcs.agent.dto.plate import (
    PlateImageSampleRequest,
    PlatePathInspectionRequest,
)
from openhcs.agent.dto.plate_synthetic_dto import SyntheticPlateGenerationRequest
from openhcs.core.plate.synthetic_plate_generation import SYNTHETIC_PLATE_GENERATION_PROFILE
from openhcs.mcp.dev_client_cli_options import McpToolArguments
from openhcs.mcp.dev_client_cli_parsers import (
    add_request_field_option,
    request_field_bool_default,
    request_field_parameter,
)
from openhcs.mcp.dev_client_commanding import SingleToolCommandSpec


class GenerateSyntheticPlateCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.generate_synthetic_plate
    default_timeout_seconds = 30.0

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "output_dir",
            help="Synthetic plate output directory under OPENHCS_AGENT_WRITE_ROOTS.",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "grid_rows",
            "--grid-rows",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "grid_cols",
            "--grid-cols",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "tile_width",
            "--tile-width",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "tile_height",
            "--tile-height",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "overlap_percent",
            "--overlap-percent",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "stage_error_px",
            "--stage-error-px",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "wavelengths",
            "--wavelengths",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "z_stack_levels",
            "--z-stack-levels",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "num_cells",
            "--num-cells",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "shared_cell_fraction",
            "--shared-cell-fraction",
        )
        parser.add_argument(
            "--partition-value",
            dest="partition_values",
            action="append",
            help="Partition value to generate. Repeat for several.",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "format",
            "--format",
            choices=tuple(
                item.value
                for item in SYNTHETIC_PLATE_GENERATION_PROFILE.supported_formats
            ),
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "openhcs_format",
            "--openhcs-format",
            action="store_true",
            help="Also write openhcs_metadata.json for the generated plate.",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "include_all_components",
            "--omit-singleton-components",
            dest="include_all_components",
            action="store_false",
            help="Let the generator omit singleton filename components.",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "random_seed",
            "--random-seed",
        )
        add_request_field_option(
            parser,
            SyntheticPlateGenerationRequest,
            "sample_file_limit",
            "--sample-file-limit",
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = SyntheticPlateGenerationRequest.from_fields(
            output_dir=args.output_dir,
            grid_rows=args.grid_rows,
            grid_cols=args.grid_cols,
            tile_width=args.tile_width,
            tile_height=args.tile_height,
            overlap_percent=args.overlap_percent,
            stage_error_px=args.stage_error_px,
            wavelengths=args.wavelengths,
            z_stack_levels=args.z_stack_levels,
            num_cells=args.num_cells,
            shared_cell_fraction=args.shared_cell_fraction,
            partition_values=(
                args.partition_values
                or request_field_parameter(
                    SyntheticPlateGenerationRequest, "partition_values"
                ).default
            ),
            format=args.format,
            openhcs_format=args.openhcs_format,
            include_all_components=args.include_all_components,
            random_seed=args.random_seed,
            sample_file_limit=args.sample_file_limit,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class InspectPlateCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.inspect_plate_path

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "plate_path",
            help="Local plate folder path under OPENHCS_AGENT_READ_ROOTS.",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "max_sample_files",
            "--max-sample-files",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "max_component_values",
            "--max-component-values",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "max_parse_failure_samples",
            "--max-parse-failure-samples",
        )
        add_request_field_option(
            parser,
            PlatePathInspectionRequest,
            "max_files_to_parse",
            "--max-files-to-parse",
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = PlatePathInspectionRequest.from_fields(
            plate_path=args.plate_path,
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            max_sample_files=args.max_sample_files,
            max_component_values=args.max_component_values,
            max_parse_failure_samples=args.max_parse_failure_samples,
            max_files_to_parse=args.max_files_to_parse,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class SamplePlateImageCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.sample_plate_image

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "plate_path",
            help="Local plate folder path under OPENHCS_AGENT_READ_ROOTS.",
        )
        parser.add_argument(
            "image_path",
            help="Virtual path, full virtual path, source path, or unique basename.",
        )
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(parser, PlateImageSampleRequest, "y", "--y")
        add_request_field_option(parser, PlateImageSampleRequest, "x", "--x")
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "height",
            "--height",
        )
        add_request_field_option(parser, PlateImageSampleRequest, "width", "--width")
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "resolution_index",
            "--resolution-index",
            help=(
                "Exact native resolution index (0 is full resolution). Omit for "
                "bounded automatic native-level selection."
            ),
        )
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "max_auto_resolution_size",
            "--max-auto-resolution-size",
            help="Largest spatial edge preferred during automatic level selection.",
        )
        add_request_field_option(
            parser,
            PlateImageSampleRequest,
            "max_array_elements",
            "--max-array-elements",
            help="Largest sampled element count returned with pixel values.",
        )
        parser.add_argument(
            "--no-array-values",
            dest="no_array_values",
            action="store_true",
            default=not request_field_bool_default(
                PlateImageSampleRequest,
                "include_array_values",
            ),
            help="Return image stats and sample bounds without sample pixel values.",
        )
        parser.add_argument(
            "--include-array-values",
            dest="no_array_values",
            action="store_false",
            default=not request_field_bool_default(
                PlateImageSampleRequest,
                "include_array_values",
            ),
            help="Include sampled pixel values in the response.",
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = PlateImageSampleRequest.from_fields(
            plate_path=args.plate_path,
            image_path=args.image_path,
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            y=args.y,
            x=args.x,
            height=args.height,
            width=args.width,
            resolution_index=args.resolution_index,
            max_auto_resolution_size=args.max_auto_resolution_size,
            include_array_values=not args.no_array_values,
            max_array_elements=args.max_array_elements,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())
