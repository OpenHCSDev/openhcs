from __future__ import annotations

import argparse
import inspect
from dataclasses import dataclass

from arraypipe.agent.dto.execution import RuntimeServerConnectionToolRequest
from arraypipe.agent.viewer_capabilities import ViewerCapabilityCliProjection
from arraypipe.mcp.control_timeout import McpUiBridgeTimeoutPolicy
from arraypipe.mcp.dev_client_call_models import McpDevCliUsageError
from arraypipe.mcp.dev_client_wire_models import mcp_tool_timeout_seconds
from python_introspect import JsonValue

from formbridge.contracts import AgentCliArgumentSpec, AgentCliRequest
from arraypipe.agent.ui_connection import UiBridgeCapabilityCliProjection
from openhcs.mcp.dev_client_cli_models import (
    add_runtime_connection_options,
    add_ui_connection_options,
    add_viewer_connection_options,
    add_viewer_port_argument,
)
from openhcs.mcp.dev_client_cli_options import (
    McpToolArguments,
    ui_tool_arguments,
    viewer_connection_arguments,
)
from openhcs.mcp.dev_client_cli_parsers import add_request_factory_option


@dataclass(frozen=True, slots=True)
class AgentCliRequestProjection:
    """CLI options and tool arguments projected from one ``AgentCliRequest``.

    Runtime-server connection requests share the dev client's connection
    options instead of restating their connection fields per command.
    """

    request_type: type[AgentCliRequest]

    @property
    def request_factory(self):
        return self.request_type.agent_cli_factory()

    @property
    def uses_runtime_connection_options(self) -> bool:
        return RuntimeServerConnectionToolRequest.accepts_request_type(
            self.request_type
        )

    @staticmethod
    def runtime_connection_parameter_names() -> frozenset[str]:
        return frozenset(
            inspect.signature(RuntimeServerConnectionToolRequest.from_fields).parameters
        )

    def request_factory_parameters(self) -> tuple[inspect.Parameter, ...]:
        runtime_connection_names = (
            self.runtime_connection_parameter_names()
            if self.uses_runtime_connection_options
            else frozenset()
        )
        return tuple(
            parameter
            for parameter in inspect.signature(self.request_factory).parameters.values()
            if parameter.name not in runtime_connection_names
        )

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        if self.uses_runtime_connection_options:
            add_runtime_connection_options(parser, include_port=True)
        argument_specs = {
            argument_spec.field_name: argument_spec
            for argument_spec in self.request_type.agent_cli_argument_specs()
        }
        for parameter in self.request_factory_parameters():
            argument_spec = argument_specs.get(parameter.name)
            flags = (
                (f"--{parameter.name.replace('_', '-')}",)
                if argument_spec is None
                else self.argument_flags(parameter.name, argument_spec)
            )
            kwargs = {} if argument_spec is None else self.argument_kwargs(argument_spec)
            add_request_factory_option(
                parser,
                self.request_factory,
                parameter.name,
                *flags,
                **kwargs,
            )

    @staticmethod
    def argument_flags(
        field_name: str,
        argument_spec: AgentCliArgumentSpec,
    ) -> tuple[str, ...]:
        if argument_spec.positional:
            return (field_name,)
        if argument_spec.flags:
            return argument_spec.flags
        return (f"--{field_name.replace('_', '-')}",)

    @staticmethod
    def argument_kwargs(
        argument_spec: AgentCliArgumentSpec,
    ) -> dict[str, object]:
        declared = {
            "nargs": argument_spec.nargs,
            "action": argument_spec.action,
            "help": argument_spec.help,
        }
        return {key: value for key, value in declared.items() if value is not None}

    def tool_arguments(self, args: argparse.Namespace) -> dict[str, JsonValue]:
        argument_values = vars(args)
        field_names = (
            *(
                self.runtime_connection_parameter_names()
                if self.uses_runtime_connection_options
                else ()
            ),
            *(parameter.name for parameter in self.request_factory_parameters()),
        )
        try:
            request = self.request_factory(
                **{
                    field_name: argument_values[field_name]
                    for field_name in field_names
                    if field_name in argument_values
                }
            )
        except (TypeError, ValueError) as exc:
            raise McpDevCliUsageError(str(exc)) from exc
        return McpToolArguments.from_payload(request.as_tool_arguments())


class McpDevCliProjection(UiBridgeCapabilityCliProjection, ViewerCapabilityCliProjection):
    """Dev-client argument primitives a capability invocation composes."""

    @staticmethod
    def configure_ui_connection(parser: argparse.ArgumentParser) -> None:
        add_ui_connection_options(parser)

    @staticmethod
    def ui_connection_arguments(args: argparse.Namespace) -> dict[str, JsonValue]:
        return ui_tool_arguments(args, timeout_ms=args.timeout_ms)

    @staticmethod
    def ui_timeout_seconds(args: argparse.Namespace, timeout_seconds: float) -> float:
        """Keep the MCP deadline outside the request-owned bridge deadline."""
        return mcp_tool_timeout_seconds(
            McpUiBridgeTimeoutPolicy.resolve(args.timeout_ms),
            timeout_seconds=timeout_seconds,
        )

    @staticmethod
    def configure_viewer_connection(parser: argparse.ArgumentParser) -> None:
        add_viewer_port_argument(parser)
        add_viewer_connection_options(parser)

    @staticmethod
    def viewer_connection_arguments(args: argparse.Namespace) -> dict[str, JsonValue]:
        return viewer_connection_arguments(args)

    @staticmethod
    def configure_request(parser: argparse.ArgumentParser, request_type: type) -> None:
        if issubclass(request_type, AgentCliRequest):
            AgentCliRequestProjection(request_type).configure_parser(parser)

    @staticmethod
    def request_tool_arguments(
        args: argparse.Namespace,
        request_type: type,
    ) -> dict[str, JsonValue]:
        if issubclass(request_type, AgentCliRequest):
            return AgentCliRequestProjection(request_type).tool_arguments(args)
        return {}
