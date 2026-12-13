from __future__ import annotations

import argparse

from arraypipe.agent.capability_declarations import agent_capabilities
from python_introspect import JsonValue

from openhcs.agent.dto.plate import SelectedPlateFileQueryTarget
from openhcs.agent.dto.plate_selected_dto import (
    SelectedPlateFileQueryRequest,
    SelectedPlateFileStreamRequest,
    SelectedPlateImageInspectionRequest,
    SelectedPlateImageSampleRequest,
)
from openhcs.domains.microscopy.plate.plate_file_inventory import PlateFileSelection
from arraypipe.mcp.dev_client_cli_models import add_ui_connection_options
from arraypipe.mcp.dev_client_cli_options import McpToolArguments, ui_connection_arguments
from arraypipe.mcp.dev_client_cli_parsers import (
    add_component_filter_option,
    add_request_field_option,
    component_filter_argument,
    request_field_bool_default,
)
from arraypipe.mcp.dev_client_commanding import SingleToolCommandSpec
from openhcs.mcp.dev_client_commands.plate_file_commands import (
    PlateFileStreamCommandOptions,
    plate_file_stream_kind_default,
)


class SelectedPlateImagesCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.ui_inspect_selected_plate_images

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "target",
            "--target",
            choices=tuple(SelectedPlateFileQueryTarget.__registry__),
            help="Plate root to inspect from the selected PlateManager row.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "max_sample_files",
            "--max-sample-files",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "max_component_values",
            "--max-component-values",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "max_parse_failure_samples",
            "--max-parse-failure-samples",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageInspectionRequest,
            "max_files_to_parse",
            "--max-files-to-parse",
        )
        add_ui_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = SelectedPlateImageInspectionRequest.from_fields(
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            target=args.target,
            max_sample_files=args.max_sample_files,
            max_component_values=args.max_component_values,
            max_parse_failure_samples=args.max_parse_failure_samples,
            max_files_to_parse=args.max_files_to_parse,
        )
        payload = request.as_tool_arguments()
        payload["connection"] = ui_connection_arguments(
            args,
            timeout_ms=args.timeout_ms,
        )
        return McpToolArguments.from_payload(payload)


class SelectedPlateFilesCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.ui_query_selected_plate_files

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "kind",
            "--kind",
            type=PlateFileSelection.named,
            choices=PlateFileSelection.members(),
            metavar=PlateFileSelection.names(),
            help="File kind to return.",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "target",
            "--target",
            choices=tuple(SelectedPlateFileQueryTarget.__registry__),
            help="Plate root to query from the selected PlateManager row.",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "path_contains",
            "--path-contains",
        )
        add_component_filter_option(parser)
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "offset",
            "--offset",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "limit",
            "--limit",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "include_previews",
            "--include-previews",
            dest="include_previews",
            action="store_true",
            help="Include bounded previews for text-like result artifacts.",
        )
        parser.add_argument(
            "--no-previews",
            dest="include_previews",
            action="store_false",
            help="Do not include bounded previews for text-like result artifacts.",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "max_preview_lines",
            "--max-preview-lines",
        )
        add_request_field_option(
            parser,
            SelectedPlateFileQueryRequest,
            "max_preview_bytes",
            "--max-preview-bytes",
        )
        add_ui_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = SelectedPlateFileQueryRequest.from_fields(
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            kind=args.kind,
            target=args.target,
            path_contains=args.path_contains,
            component_filters=component_filter_argument(args),
            offset=args.offset,
            limit=args.limit,
            include_previews=args.include_previews,
            max_preview_lines=args.max_preview_lines,
            max_preview_bytes=args.max_preview_bytes,
        )
        payload = request.as_tool_arguments()
        payload["connection"] = ui_connection_arguments(
            args,
            timeout_ms=args.timeout_ms,
        )
        return McpToolArguments.from_payload(payload)


class SelectedPlateSampleCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.ui_sample_selected_plate_image

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "image_path",
            nargs="?",
            help=(
                "Virtual path, full virtual path, source path, or unique basename. "
                "If omitted, the first listed virtual image is sampled."
            ),
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "target",
            "--target",
            choices=tuple(SelectedPlateFileQueryTarget.__registry__),
            help="Plate root to sample from the selected PlateManager row.",
        )
        add_request_field_option(parser, SelectedPlateImageSampleRequest, "y", "--y")
        add_request_field_option(parser, SelectedPlateImageSampleRequest, "x", "--x")
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "height",
            "--height",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "width",
            "--width",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "resolution_index",
            "--resolution-index",
            help=(
                "Exact native resolution index (0 is full resolution). Omit for "
                "bounded automatic native-level selection."
            ),
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "max_auto_resolution_size",
            "--max-auto-resolution-size",
            help="Largest spatial edge preferred during automatic level selection.",
        )
        add_request_field_option(
            parser,
            SelectedPlateImageSampleRequest,
            "max_array_elements",
            "--max-array-elements",
            help="Largest sampled element count returned with pixel values.",
        )
        parser.add_argument(
            "--no-array-values",
            dest="no_array_values",
            action="store_true",
            default=not request_field_bool_default(
                SelectedPlateImageSampleRequest,
                "include_array_values",
            ),
            help="Return image stats and sample bounds without sample pixel values.",
        )
        parser.add_argument(
            "--include-array-values",
            dest="no_array_values",
            action="store_false",
            default=not request_field_bool_default(
                SelectedPlateImageSampleRequest,
                "include_array_values",
            ),
            help="Include sampled pixel values in the response.",
        )
        add_ui_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = SelectedPlateImageSampleRequest.from_fields(
            image_path=args.image_path,
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            target=args.target,
            y=args.y,
            x=args.x,
            height=args.height,
            width=args.width,
            resolution_index=args.resolution_index,
            max_auto_resolution_size=args.max_auto_resolution_size,
            include_array_values=not args.no_array_values,
            max_array_elements=args.max_array_elements,
        )
        payload = request.as_tool_arguments()
        payload["connection"] = ui_connection_arguments(
            args,
            timeout_ms=args.timeout_ms,
        )
        return McpToolArguments.from_payload(payload)


class SelectedPlateStreamCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.ui_stream_selected_plate_files_to_viewer
    default_timeout_seconds = 60.0

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        PlateFileStreamCommandOptions.configure_parser(
            parser,
            include_plate_path=False,
            include_selected_target=True,
            request_type=SelectedPlateFileStreamRequest,
        )
        add_ui_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = SelectedPlateFileStreamRequest.from_fields(
            file_paths=list(args.file_paths),
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            kind=(
                args.kind
                if args.kind is not None
                else plate_file_stream_kind_default(
                    SelectedPlateFileStreamRequest,
                    args.file_paths,
                )
            ),
            target=args.target,
            path_contains=args.path_contains,
            component_filters=component_filter_argument(args),
            limit=args.limit,
            viewer_config_key=args.viewer_config_key,
            host=args.viewer_host,
            port=args.viewer_port,
            transport_mode=args.viewer_transport_mode,
            persistent=args.persistent,
            fresh_viewer=args.fresh_viewer,
        )
        payload = request.as_tool_arguments()
        payload["connection"] = ui_connection_arguments(
            args,
            timeout_ms=args.timeout_ms,
        )
        return McpToolArguments.from_payload(payload)
