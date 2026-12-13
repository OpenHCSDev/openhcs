from __future__ import annotations

import argparse

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.dto.viewer import (
    ViewerNativeViewportPresentation,
    ViewerWindowSnapshotRequest,
    ViewerWindowViewportRequest,
)
from arraypipe.agent.dto.viewer_sample_roi_dto import ViewerWindowImageSampleRequest
from python_introspect import JsonValue

from formbridge.services.window_snapshot import WindowSnapshotCaptureScope
from openhcs.mcp.dev_client_cli_models import (
    ViewerConnectionArguments,
    add_viewer_connection_options,
    add_viewer_port_argument,
)
from openhcs.mcp.dev_client_cli_options import (
    McpToolArguments,
    viewer_route_key_argument,
)
from openhcs.mcp.dev_client_cli_parsers import (
    add_request_field_option,
    axis_indices_tool_argument,
    request_field_bool_default,
    request_field_string_default,
)
from openhcs.mcp.dev_client_commanding import SingleToolCommandSpec


class SnapshotViewerCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.viewer_snapshot_window

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        add_request_field_option(
            parser,
            ViewerWindowSnapshotRequest,
            "output_dir_path",
            "--output-dir-path",
        )
        parser.add_argument(
            "--capture-scope",
            choices=tuple(scope.value for scope in WindowSnapshotCaptureScope),
            default=request_field_string_default(
                ViewerWindowSnapshotRequest,
                "capture_scope",
            ),
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        connection_args = ViewerConnectionArguments.from_args(args)
        return ViewerWindowSnapshotRequest.from_fields(
            connection=connection_args.execution_connection,
            timeout_ms=(
                connection_args.window_control_timeout_ms
            ),
            output_dir_path=args.output_dir_path,
            capture_scope=args.capture_scope,
        ).as_tool_arguments()


class SampleViewerImageCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.sample_viewer_window_image

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument("route_key", nargs="?")
        parser.add_argument(
            "--route-key",
            dest="route_key_option",
            help="Image layer route key; alias for the positional route_key.",
        )
        parser.add_argument("--axis-indices")
        parser.add_argument(
            "--axis-index",
            action="append",
            default=[],
            metavar="NAME=INDEX",
            help="Route-local semantic payload axis index; repeat for multiple axes.",
        )
        add_request_field_option(parser, ViewerWindowImageSampleRequest, "y", "--y")
        add_request_field_option(parser, ViewerWindowImageSampleRequest, "x", "--x")
        add_request_field_option(
            parser,
            ViewerWindowImageSampleRequest,
            "height",
            "--height",
        )
        add_request_field_option(
            parser,
            ViewerWindowImageSampleRequest,
            "width",
            "--width",
        )
        parser.add_argument(
            "--include-array-values",
            dest="include_array_values",
            action="store_true",
            default=request_field_bool_default(
                ViewerWindowImageSampleRequest,
                "include_array_values",
            ),
            help="Include raw sampled pixel values in the response.",
        )
        parser.add_argument(
            "--no-array-values",
            dest="include_array_values",
            action="store_false",
            help="Return image stats and sample bounds without sampled pixel values.",
        )
        add_request_field_option(
            parser,
            ViewerWindowImageSampleRequest,
            "max_array_elements",
            "--max-array-elements",
        )
        add_request_field_option(
            parser,
            ViewerWindowImageSampleRequest,
            "max_records",
            "--max-records",
            "--limit",
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        connection = ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=True,
        )
        request = ViewerWindowImageSampleRequest.from_fields(
            connection=connection.execution_connection,
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            route_key=viewer_route_key_argument(
                args,
                args.route_key,
                args.route_key_option,
            ),
            axis_indices=axis_indices_tool_argument(args),
            y=args.y,
            x=args.x,
            height=args.height,
            width=args.width,
            include_array_values=args.include_array_values,
            max_array_elements=args.max_array_elements,
            max_records=args.max_records,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class SetViewerViewportCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.set_viewer_viewport

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument(
            "--center",
            action="append",
            required=True,
            metavar="FLOAT",
            help=(
                "Native 2D camera center as three world coordinates; "
                "repeat for y/x or pass all three members."
            ),
        )
        parser.add_argument(
            "--zoom",
            type=float,
            help="Positive canvas-per-world zoom; omit to preserve the current zoom.",
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        connection = ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=True,
        )
        center = tuple(float(value) for value in args.center)
        if len(center) == 2:
            center = (0.0, center[0], center[1])
        if len(center) != 3:
            raise SystemExit("--center requires two or three finite world coordinates.")
        presentation = ViewerNativeViewportPresentation(
            center=center,
            zoom=args.zoom if args.zoom is not None else 1.0,
        )
        request = ViewerWindowViewportRequest.from_fields(
            connection=connection.execution_connection,
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            presentation=presentation,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())
