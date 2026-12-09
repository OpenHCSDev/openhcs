from __future__ import annotations

import argparse

from python_introspect import JsonValue

from openhcs.agent.capability_declarations import agent_capabilities
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.viewer import (
    ViewerWindowIntensityWindowRequest,
    ViewerWindowPayloadRequest,
)
from openhcs.agent.dto.viewer_sample_roi_dto import ViewerWindowRoiSummaryRequest
from openhcs.mcp.dev_client_cli_models import (
    McpDevToolCall,
    ViewerConnectionArguments,
    add_viewer_connection_options,
    add_viewer_port_argument,
)
from openhcs.mcp.dev_client_cli_options import (
    McpToolArguments,
    required_viewer_route_key_argument,
    viewer_route_key_argument,
)
from openhcs.mcp.dev_client_cli_parsers import (
    add_request_field_option,
    axis_indices_tool_argument,
    axis_indices_wire_argument,
    parse_navigation_axis_indices,
    request_field_int_default,
)
from openhcs.mcp.dev_client_commanding import (
    CapabilityBackedCommandSpec,
    SingleToolCommandSpec,
)


class ViewerPayloadsCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.get_viewer_window_payloads

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        add_request_field_option(
            parser,
            ViewerWindowPayloadRequest,
            "route_key",
            "--route-key",
        )
        parser.add_argument("--axis-indices")
        parser.add_argument(
            "--axis-index",
            action="append",
            default=[],
            metavar="NAME=INDEX",
            help="Route-local semantic payload axis index; repeat for multiple axes.",
        )
        parser.add_argument(
            "--include-array-values",
            dest="include_array_values",
            action="store_true",
            default=None,
        )
        parser.add_argument(
            "--no-array-values",
            dest="include_array_values",
            action="store_false",
            default=None,
        )
        parser.add_argument(
            "--include-shape-payloads",
            dest="include_shape_payloads",
            action="store_true",
            default=None,
        )
        parser.add_argument(
            "--no-shape-payloads",
            dest="include_shape_payloads",
            action="store_false",
            default=None,
        )
        add_request_field_option(
            parser,
            ViewerWindowPayloadRequest,
            "max_array_elements",
            "--max-array-elements",
        )
        add_request_field_option(
            parser,
            ViewerWindowPayloadRequest,
            "max_shape_payloads",
            "--max-shape-payloads",
        )
        parser.add_argument("--host", default=ExecutionConnectionSpec().host)
        parser.add_argument("--transport-mode")
        parser.add_argument(
            "--control-timeout-ms",
            "--timeout-ms",
            dest="timeout_ms",
            type=int,
            help="Viewer control timeout in milliseconds.",
        )

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        connection_args = ViewerConnectionArguments.from_args(args)
        request = ViewerWindowPayloadRequest.from_fields(
            connection=ExecutionConnectionSpec(
                host=connection_args.host,
                port=connection_args.port,
                transport_mode=connection_args.transport_mode,
            ),
            timeout_ms=(
                connection_args.window_control_timeout_ms
            ),
            route_key=args.route_key,
            axis_indices=axis_indices_wire_argument(args),
            include_array_values=args.include_array_values,
            max_array_elements=args.max_array_elements,
            include_shape_payloads=args.include_shape_payloads,
            max_shape_payloads=args.max_shape_payloads,
        )
        return (
            McpDevToolCall(
                self.capability.name,
                request.as_tool_arguments(),
            ),
        )


class ViewerRoisCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.summarize_viewer_window_rois

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument(
            "route_key",
            nargs="?",
            help="Optional ROI/shapes route key; omitted summarizes all ROI layers.",
        )
        parser.add_argument(
            "--route-key",
            dest="route_key_option",
            help="Optional ROI/shapes route key; alias for the positional route_key.",
        )
        parser.add_argument("--axis-indices")
        parser.add_argument(
            "--axis-index",
            action="append",
            default=[],
            metavar="NAME=INDEX",
            help="Route-local semantic payload axis index; repeat for multiple axes.",
        )
        parser.add_argument(
            "--max-rois",
            "--limit",
            dest="max_rois",
            type=int,
            default=request_field_int_default(
                ViewerWindowRoiSummaryRequest,
                "max_rois",
            ),
        )
        add_request_field_option(
            parser,
            ViewerWindowRoiSummaryRequest,
            "max_examples",
            "--max-examples",
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        route_key = viewer_route_key_argument(
            args,
            args.route_key,
            args.route_key_option,
        )
        connection = ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=True,
        )
        request = ViewerWindowRoiSummaryRequest.from_fields(
            connection=ExecutionConnectionSpec(
                host=connection.host,
                port=connection.port,
                transport_mode=connection.transport_mode,
            ),
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            route_key=route_key,
            axis_indices=axis_indices_tool_argument(args),
            max_rois=args.max_rois,
            max_examples=args.max_examples,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class ViewerIntensityWindowCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.apply_viewer_intensity_window

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument("route_key", nargs="?")
        parser.add_argument(
            "--route-key",
            dest="route_key_option",
            help="Target image route key; alias for the positional route_key.",
        )
        parser.add_argument(
            "--axis-index",
            action="append",
            metavar="NAME=INDEX",
            help=(
                "Semantic route coordinate selector; repeat for multiple axes. "
                "Omit to include every real payload coordinate on the route."
            ),
        )
        add_request_field_option(
            parser,
            ViewerWindowIntensityWindowRequest,
            "low_percentile",
            "--low-percentile",
        )
        add_request_field_option(
            parser,
            ViewerWindowIntensityWindowRequest,
            "high_percentile",
            "--high-percentile",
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
        request = ViewerWindowIntensityWindowRequest.from_fields(
            connection=ExecutionConnectionSpec(
                host=connection.host,
                port=connection.port,
                transport_mode=connection.transport_mode,
            ),
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            route_key=required_viewer_route_key_argument(
                args,
                args.route_key,
                args.route_key_option,
            ),
            axis_indices=parse_navigation_axis_indices(args.axis_index),
            low_percentile=args.low_percentile,
            high_percentile=args.high_percentile,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())
