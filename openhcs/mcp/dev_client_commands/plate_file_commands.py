from __future__ import annotations

import argparse
from collections.abc import Sequence

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.mcp.dev_client_cli_options import McpToolArguments
from arraypipe.mcp.dev_client_cli_parsers import (
    add_component_filter_option,
    add_request_field_option,
    component_filter_argument,
    request_field_parameter,
)
from arraypipe.mcp.dev_client_commanding import SingleToolCommandSpec
from python_introspect import JsonValue

from openhcs.agent.dto.plate import (
    PlateFileQueryRequest,
    PlateFileStreamRequest,
    SelectedPlateFileQueryTarget,
)
from arraypipe.dataset_sources.file_inventory import (
    AllFileSelection,
    DatasetFileSelection,
)


def plate_file_stream_kind_default(
    request_type: type,
    file_paths: Sequence[str],
) -> type[DatasetFileSelection]:
    """Resolve the CLI stream-kind default through the request DTO."""
    if file_paths:
        return AllFileSelection
    return request_field_parameter(request_type, "kind").default


class QueryPlateFilesCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.query_plate_files

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        parser.add_argument(
            "plate_path",
            help="Local plate folder path under OPENHCS_AGENT_READ_ROOTS.",
        )
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
            "kind",
            "--kind",
            type=DatasetFileSelection.named,
            choices=DatasetFileSelection.members(),
            metavar=DatasetFileSelection.names(),
            help="File kind to return.",
        )
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
            "path_contains",
            "--path-contains",
        )
        add_component_filter_option(parser)
        add_request_field_option(parser, PlateFileQueryRequest, "offset", "--offset")
        add_request_field_option(parser, PlateFileQueryRequest, "limit", "--limit")
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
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
            PlateFileQueryRequest,
            "max_preview_lines",
            "--max-preview-lines",
        )
        add_request_field_option(
            parser,
            PlateFileQueryRequest,
            "max_preview_bytes",
            "--max-preview-bytes",
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = PlateFileQueryRequest.from_fields(
            plate_path=args.plate_path,
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            kind=args.kind,
            path_contains=args.path_contains,
            component_filters=component_filter_argument(args),
            offset=args.offset,
            limit=args.limit,
            include_previews=args.include_previews,
            max_preview_lines=args.max_preview_lines,
            max_preview_bytes=args.max_preview_bytes,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class PlateFileStreamCommandOptions:
    """Shared CLI options for plate file streaming commands."""

    @staticmethod
    def configure_parser(
        parser: argparse.ArgumentParser,
        *,
        include_plate_path: bool,
        include_selected_target: bool,
        include_viewer_connection_aliases: bool = False,
        request_type: type = PlateFileStreamRequest,
    ) -> None:
        if include_plate_path:
            parser.add_argument(
                "plate_path",
                help="Local plate folder path under OPENHCS_AGENT_READ_ROOTS.",
            )
        parser.add_argument(
            "file_paths",
            nargs="*",
            help=(
                "Virtual image paths, source paths, result paths, or unique basenames. "
                "If omitted, a bounded query selects streamable records."
            ),
        )
        add_request_field_option(
            parser,
            request_type,
            "source_format",
            "--source-format",
            help="Microscope type to use, or auto for handler detection.",
        )
        add_request_field_option(
            parser,
            request_type,
            "pattern_format",
            "--pattern-format",
            help="Optional filename pattern format forwarded to the handler parser.",
        )
        parser.add_argument(
            "--kind",
            type=DatasetFileSelection.named,
            choices=DatasetFileSelection.members(),
            metavar=DatasetFileSelection.names(),
            default=None,
            help=(
                "File kind to resolve. Defaults to all for explicit paths and image "
                "for query-based streaming."
            ),
        )
        if include_selected_target:
            add_request_field_option(
                parser,
                request_type,
                "target",
                "--target",
                choices=tuple(SelectedPlateFileQueryTarget.__registry__),
                help="Plate root to stream from the selected PlateManager row.",
            )
        parser.add_argument("--path-contains")
        add_component_filter_option(parser)
        add_request_field_option(
            parser,
            request_type,
            "limit",
            "--limit",
        )
        add_request_field_option(
            parser,
            request_type,
            "viewer_config_key",
            "--viewer-config-key",
            help="Streaming config key such as napari_streaming_config.",
        )
        viewer_host_options = ["--viewer-host"]
        viewer_port_options = ["--viewer-port"]
        viewer_transport_options = ["--viewer-transport-mode"]
        if include_viewer_connection_aliases:
            viewer_host_options.append("--host")
            viewer_port_options.append("--port")
            viewer_transport_options.append("--transport-mode")
        add_request_field_option(
            parser,
            request_type,
            "host",
            *viewer_host_options,
            dest="viewer_host",
        )
        add_request_field_option(
            parser,
            request_type,
            "port",
            *viewer_port_options,
            dest="viewer_port",
        )
        add_request_field_option(
            parser,
            request_type,
            "transport_mode",
            *viewer_transport_options,
            dest="viewer_transport_mode",
        )
        persistence = parser.add_mutually_exclusive_group()
        add_request_field_option(
            persistence,
            request_type,
            "persistent",
            "--persistent",
            dest="persistent",
            action="store_true",
        )
        persistence.add_argument(
            "--non-persistent",
            dest="persistent",
            action="store_false",
        )
        parser.add_argument("--fresh-viewer", action="store_true")


class StreamPlateFilesCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.stream_plate_files_to_viewer
    default_timeout_seconds = 60.0

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        PlateFileStreamCommandOptions.configure_parser(
            parser,
            include_plate_path=True,
            include_selected_target=False,
            include_viewer_connection_aliases=True,
        )

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        request = PlateFileStreamRequest.from_fields(
            plate_path=args.plate_path,
            file_paths=list(args.file_paths),
            source_format=args.source_format,
            pattern_format=args.pattern_format,
            kind=(
                args.kind
                if args.kind is not None
                else plate_file_stream_kind_default(
                    PlateFileStreamRequest,
                    args.file_paths,
                )
            ),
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
        return McpToolArguments.from_payload(request.as_tool_arguments())
