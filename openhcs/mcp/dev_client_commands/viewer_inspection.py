from __future__ import annotations

import argparse

from python_introspect import JsonValue

from openhcs.agent.capability_declarations import agent_capabilities
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.viewer import ViewerWindowStateRequest
from openhcs.agent.dto.viewer_validation_dto import ViewerWindowValidationRequest
from openhcs.mcp.dev_client_cli_models import (
    ViewerConnectionArguments,
    add_viewer_connection_options,
    add_viewer_port_argument,
)
from openhcs.mcp.dev_client_cli_options import McpToolArguments
from openhcs.mcp.dev_client_cli_parsers import (
    add_request_field_option,
    extend_required_component_labels,
    parse_required_axis_labels,
    request_factory_parameter,
    request_field_bool_default,
    request_field_parameter,
)
from openhcs.mcp.dev_client_commanding import SingleToolCommandSpec


class ViewerStateCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.get_viewer_window_state

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        cli_factory = ViewerWindowStateRequest.from_cli_fields
        add_viewer_port_argument(parser)
        parser.add_argument(
            "--route-key",
            default=request_factory_parameter(cli_factory, "route_key").default,
        )
        parser.add_argument(
            "--no-component-values",
            action="store_false",
            dest="include_component_values",
            default=request_factory_parameter(
                cli_factory,
                "include_component_values",
            ).default,
        )
        parser.add_argument(
            "--max-component-values-per-layer",
            type=int,
            default=request_factory_parameter(
                cli_factory,
                "max_component_values_per_layer",
            ).default,
        )
        parser.add_argument(
            "--no-payload-summaries",
            action="store_false",
            dest="include_payload_summaries",
            default=request_factory_parameter(
                cli_factory,
                "include_payload_summaries",
            ).default,
        )
        parser.add_argument(
            "--max-payload-summaries-per-layer",
            type=int,
            default=request_factory_parameter(
                cli_factory,
                "max_payload_summaries_per_layer",
            ).default,
        )
        parser.add_argument(
            "--include-response",
            action="store_true",
            default=request_factory_parameter(cli_factory, "include_response").default,
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        connection_args = ViewerConnectionArguments.from_args(args)
        return ViewerWindowStateRequest.from_cli_fields(
            connection=ExecutionConnectionSpec(
                host=connection_args.host,
                port=connection_args.port,
                transport_mode=connection_args.transport_mode,
            ),
            timeout_ms=(
                connection_args.window_control_timeout_ms
            ),
            route_key=args.route_key,
            include_component_values=args.include_component_values,
            max_component_values_per_layer=args.max_component_values_per_layer,
            include_payload_summaries=args.include_payload_summaries,
            max_payload_summaries_per_layer=args.max_payload_summaries_per_layer,
            include_response=args.include_response,
        ).as_tool_arguments()


class ValidateViewerCommandSpec(SingleToolCommandSpec):
    capability = agent_capabilities.validate_viewer_window_state

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        add_request_field_option(
            parser,
            ViewerWindowValidationRequest,
            "route_key",
            "--route-key",
        )
        add_request_field_option(
            parser,
            ViewerWindowValidationRequest,
            "expected_layer_count",
            "--expected-layer-count",
        )
        parser.add_argument(
            "--required-axis-label",
            "--required-axis",
            "--require-axis",
            action="append",
            default=list(
                request_field_parameter(
                    ViewerWindowValidationRequest,
                    "required_axis_labels",
                ).default
            ),
            help=(
                "Required axis label; repeat or pass comma/slash-separated labels "
                "such as channel,y,x or channel/y/x."
            ),
        )
        parser.add_argument(
            "--required-component-label",
            "--required-component",
            "--require-component",
            action="append",
            default=list(
                request_field_parameter(
                    ViewerWindowValidationRequest,
                    "required_component_labels",
                ).default
            ),
            help=(
                "Required biological/component metadata label; repeat or pass "
                "comma/slash-separated labels such as well,site,timepoint."
            ),
        )
        parser.add_argument(
            "--require-components",
            action="store_true",
            help="Require every OpenHCS component label declared by the active axis family.",
        )
        parser.add_argument(
            "--allow-zero-payloads",
            action="store_true",
            default=not request_field_bool_default(
                ViewerWindowValidationRequest,
                "require_nonzero_payloads",
            ),
            help="Do not require payload records to contain nonzero data.",
        )
        parser.add_argument(
            "--require-nonzero-payloads",
            dest="allow_zero_payloads",
            action="store_false",
            default=not request_field_bool_default(
                ViewerWindowValidationRequest,
                "require_nonzero_payloads",
            ),
            help="Require nonzero payload records. This is the default.",
        )
        add_request_field_option(
            parser,
            ViewerWindowValidationRequest,
            "include_state",
            "--include-state",
            action="store_true",
        )
        add_viewer_connection_options(parser)

    def tool_arguments(
        self,
        args: argparse.Namespace,
    ) -> dict[str, JsonValue]:
        connection = ViewerConnectionArguments.from_args(args)
        request = ViewerWindowValidationRequest.from_fields(
            connection=ExecutionConnectionSpec(
                host=connection.host,
                port=connection.port,
                transport_mode=connection.transport_mode,
            ),
            timeout_ms=(
                connection.window_control_timeout_ms
            ),
            route_key=args.route_key,
            expected_layer_count=args.expected_layer_count,
            required_axis_labels=parse_required_axis_labels(args.required_axis_label),
            required_component_labels=extend_required_component_labels(
                args.required_component_label,
                require_all_components=args.require_components,
            ),
            require_nonzero_payloads=not args.allow_zero_payloads,
            include_state=args.include_state,
        )
        return McpToolArguments.from_payload(request.as_tool_arguments())
