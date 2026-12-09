"""OpenHCS's running-UI bridge connection, as transport primitives its capabilities compose."""

from __future__ import annotations

from abc import abstractmethod
from argparse import ArgumentParser, Namespace
from collections.abc import Mapping
from inspect import Parameter

from arraypipe.agent.capability_declarations import (
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
    CapabilityMcpBinder,
)
from arraypipe.agent.capability_transport import CapabilityCliProjection
from formbridge.bridge.dto import UiBridgeConnectionSpec
from python_introspect import JsonValue



class UiBridgeCapabilityMcpBinder(CapabilityMcpBinder):
    """An MCP binder that resolves the running UI bridge connection."""

    @staticmethod
    @abstractmethod
    def ui_connection_parameter() -> Parameter:
        ...

    @abstractmethod
    def ui_connection(self, arguments: Mapping[str, JsonValue]) -> UiBridgeConnectionSpec:
        ...


class UiBridgeCapabilityCliProjection(CapabilityCliProjection):
    """A dev-client projection that carries the running UI bridge connection."""

    @staticmethod
    @abstractmethod
    def configure_ui_connection(parser: ArgumentParser) -> None:
        ...

    @staticmethod
    @abstractmethod
    def ui_connection_arguments(args: Namespace) -> dict[str, JsonValue]:
        ...

    @staticmethod
    @abstractmethod
    def ui_timeout_seconds(args: Namespace, timeout_seconds: float) -> float:
        ...


class AgentUiConnectionMixin:
    """Running-UI bridge connection resolved from the MCP connection request."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        return (
            *super().tool_parameters(declaration, binder),
            binder.ui_connection_parameter(),
        )

    def call_arguments(self, declaration, binder, arguments):
        return (
            *super().call_arguments(declaration, binder, arguments),
            binder.ui_connection(arguments),
        )

    def configure_cli(self, declaration, parser, cli):
        cli.configure_ui_connection(parser)
        super().configure_cli(declaration, parser, cli)

    def cli_tool_arguments(self, declaration, args, cli):
        return {
            **super().cli_tool_arguments(declaration, args, cli),
            **cli.ui_connection_arguments(args),
        }

    def cli_timeout_seconds(self, args, timeout_seconds, cli):
        return cli.ui_timeout_seconds(args, timeout_seconds)


class AgentConnectionRequestServiceInvocation(
    AgentUiConnectionMixin,
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
):
    __slots__ = ()
