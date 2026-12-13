"""Plate and selected-plate command declarations."""

from __future__ import annotations

import argparse

from arraypipe.agent.capability_declarations import agent_capabilities
from python_introspect import JsonValue
from openhcs.agent.dto.plate import (
    PlateImageSampleRequest,
    PlatePathInspectionRequest,
)
from arraypipe.mcp.dev_client_cli_options import McpToolArguments
from arraypipe.mcp.dev_client_cli_parsers import (
    add_request_field_option,
    request_field_bool_default,
)
from arraypipe.mcp.dev_client_commanding import SingleToolCommandSpec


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
