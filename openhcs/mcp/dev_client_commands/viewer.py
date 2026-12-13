"""Viewer command declarations."""

from __future__ import annotations

import argparse


from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.dto.viewer import (
    ViewerWindowLayerIsolationRequest,
    ViewerWindowLayerRetirementRequest,
    ViewerWindowNavigationRequest,
)
from arraypipe.runtime.viewer.viewer_navigation_controls import ViewerNavigationControlOptions
from python_introspect import JsonValue
from openhcs.mcp.dev_client_cli_models import (
    ViewerConnectionArguments,
    add_viewer_connection_options,
    add_viewer_port_argument,
)
from openhcs.mcp.dev_client_cli_options import (
    McpToolArguments,
    required_viewer_route_key_argument,
    viewer_visible_route_keys_argument,
)
from openhcs.mcp.dev_client_cli_parsers import (
    parse_json_object,
    parse_navigation_axis_indices,
    request_field_bool_default,
)
from openhcs.mcp.dev_client_commanding import SingleToolCommandSpec


class NavigateViewerCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.navigate_viewer_window

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument("route_key", nargs="?")
        parser.add_argument(
            "--route-key",
            dest="route_key_option",
            help="Target layer route key; alias for the positional route_key.",
        )
        parser.add_argument(
            "--axis-index",
            action="append",
            metavar="NAME=INDEX",
            help="Route-local semantic axis index; repeat for multiple axes.",
        )
        parser.add_argument(
            "--data-index",
            type=int,
            help=(
                f"{ViewerNavigationControlOptions.DATA_INDEX_SEMANTICS} "
                "so the overlay and feature table highlight stay linked. Omit "
                "--data-index when hiding or deselecting a layer."
            ),
        )
        visibility = parser.add_mutually_exclusive_group()
        visibility.add_argument(
            "--visible",
            dest="visible",
            action="store_const",
            const=True,
            default=request_field_bool_default(
                ViewerWindowNavigationRequest,
                "visible",
            ),
            help="Show the target layer after navigation.",
        )
        visibility.add_argument(
            "--hidden",
            dest="visible",
            action="store_false",
            help="Hide the target layer after navigation.",
        )
        visibility.add_argument(
            "--no-visible-change",
            dest="visible",
            action="store_const",
            const=None,
            help="Leave target layer visibility unchanged.",
        )
        selection = parser.add_mutually_exclusive_group()
        selection.add_argument(
            "--selected",
            dest="selected",
            action="store_const",
            const=True,
            default=request_field_bool_default(
                ViewerWindowNavigationRequest,
                "selected",
            ),
            help="Select the target layer after navigation.",
        )
        selection.add_argument(
            "--deselected",
            dest="selected",
            action="store_false",
            help="Deselect the target layer after navigation.",
        )
        selection.add_argument(
            "--no-selection-change",
            dest="selected",
            action="store_const",
            const=None,
            help="Leave target layer selection unchanged.",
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
        request = ViewerWindowNavigationRequest.from_fields(
            connection=connection.execution_connection,
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            route_key=required_viewer_route_key_argument(
                args,
                args.route_key,
                args.route_key_option,
            ),
            axis_indices=parse_navigation_axis_indices(args.axis_index),
            visible=args.visible,
            selected=args.selected,
            data_index=args.data_index,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class RetireViewerCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.retire_viewer_window_layers

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument(
            "--expected-producers", required=True, type=parse_json_object,
            help="JSON route-key mapping to complete producer_identities from viewer state.",
        )
        add_viewer_connection_options(parser)

    def tool_arguments(self, args: argparse.Namespace) -> dict[str, JsonValue]:
        connection = ViewerConnectionArguments.from_args(args)
        request = ViewerWindowLayerRetirementRequest.from_fields(
            connection=connection.execution_connection,
            timeout_ms=connection.window_control_timeout_ms,
            expected_producers=args.expected_producers,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())


class IsolateViewerCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.isolate_viewer_window_layers

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        parser.add_argument("visible_route_keys", nargs="*")
        parser.add_argument("--selected-route-key")
        parser.add_argument(
            "--axis-index",
            action="append",
            metavar="NAME=INDEX",
            help="Route-local semantic axis index for the selected route.",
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
        request = ViewerWindowLayerIsolationRequest.from_fields(
            connection=connection.execution_connection,
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            visible_route_keys=viewer_visible_route_keys_argument(args),
            selected_route_key=args.selected_route_key,
            axis_indices=parse_navigation_axis_indices(args.axis_index),
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())
