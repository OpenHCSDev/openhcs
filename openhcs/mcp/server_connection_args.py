from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, fields as dataclass_fields, replace
from inspect import Parameter, signature as inspect_signature
from typing import Annotated, Self, get_type_hints

from pydantic import Field as PydanticField, WithJsonSchema
from python_introspect import JsonValue, dataclass_from_mapping
from zmqruntime.config import TransportMode

from formbridge.bridge.dto import UiBridgeConnectionRequest, UiBridgeConnectionSpec
from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from openhcs.mcp.context import OpenHCSAgentContext
from openhcs.mcp.control_timeout import (
    McpControlTimeoutPolicy,
    McpUiBridgeTimeoutPolicy,
    McpViewerTimeoutPolicy,
)


def _timeout_parameter_annotation(
    timeout_policy: type[McpControlTimeoutPolicy],
):
    """Project one timeout policy's authoritative bounds into JSON Schema."""

    return Annotated[
        int | None,
        PydanticField(
            description=(
                f"Bounded {timeout_policy.label.lower()} timeout in milliseconds "
                f"({timeout_policy.min_ms}..{timeout_policy.max_ms})."
            )
        ),
        WithJsonSchema(
            {
                "anyOf": [
                    {
                        "type": "integer",
                        "minimum": timeout_policy.min_ms,
                        "maximum": timeout_policy.max_ms,
                    },
                    {"type": "null"},
                ]
            }
        ),
    ]


_McpUiBridgeTimeoutParameter = _timeout_parameter_annotation(McpUiBridgeTimeoutPolicy)


@dataclass(frozen=True, slots=True, kw_only=True)
class McpViewerConnectionToolFields:
    """Raw MCP viewer connection arguments before policy resolution."""

    port: int
    host: str = "localhost"
    transport_mode: TransportMode | None = None
    timeout_ms: int | None = None

    @classmethod
    def from_tool_arguments(
        cls,
        arguments: Mapping[str, JsonValue],
    ) -> Self:
        """Reconstruct this record from its own declared tool fields."""
        declared_names = tuple(
            declared_field.name
            for declared_field in dataclass_fields(cls)
            if declared_field.init
        )
        return dataclass_from_mapping(
            cls,
            {
                field_name: arguments[field_name]
                for field_name in declared_names
                if field_name in arguments
            },
        )

    @classmethod
    def signature_parameters(
        cls,
        timeout_policy: type[McpControlTimeoutPolicy],
    ) -> tuple[Parameter, ...]:
        """Project the public tool signature from the declared field types."""
        annotations = get_type_hints(cls)
        return tuple(
            parameter.replace(
                annotation=(
                    _timeout_parameter_annotation(timeout_policy)
                    if parameter.name == "timeout_ms"
                    else annotations[parameter.name]
                )
            )
            for parameter in inspect_signature(cls).parameters.values()
        )

    def to_control_args(
        self,
        timeout_policy: type[McpControlTimeoutPolicy] = McpViewerTimeoutPolicy,
    ) -> McpViewerConnectionToolArgs:
        resolved_timeout_ms = (
            timeout_policy.default_ms
            if self.timeout_ms is None
            else timeout_policy.validate(self.timeout_ms)
        )
        return McpViewerConnectionToolArgs.from_fields(
            port=self.port,
            host=self.host,
            transport_mode=self.transport_mode,
            timeout_ms=resolved_timeout_ms,
        )


@dataclass(frozen=True, slots=True)
class McpViewerConnectionToolArgs(ViewerWindowControlRequest):
    """MCP viewer connection fields projected into agent viewer request DTOs."""

    @classmethod
    def from_fields(
        cls,
        *,
        port: int,
        host: str,
        transport_mode: TransportMode | None,
        timeout_ms: int,
    ) -> Self:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
            ),
            timeout_ms=timeout_ms,
        )


@dataclass(frozen=True, slots=True)
class McpUiBridgeConnectionRequest(UiBridgeConnectionRequest):
    """UI bridge request with the MCP timeout schema annotation."""

    timeout_ms: _McpUiBridgeTimeoutParameter = None


class UiBridgeConnectionToolArgs:
    """MCP tool argument adapter for a UI bridge connection request."""

    def __init__(self, request: UiBridgeConnectionRequest) -> None:
        self._request = request

    @classmethod
    def default(cls) -> Self:
        return cls(UiBridgeConnectionRequest())

    @classmethod
    def from_request(
        cls,
        value: McpUiBridgeConnectionRequest | UiBridgeConnectionRequest,
    ) -> Self:
        if isinstance(value, UiBridgeConnectionRequest):
            return cls(value)
        raise TypeError(
            "UI bridge connection must use the declared MCP connection request."
        )

    def resolve(
        self,
        context: OpenHCSAgentContext,
        *,
        timeout_policy: type[McpControlTimeoutPolicy] = McpUiBridgeTimeoutPolicy,
    ) -> UiBridgeConnectionSpec:
        return context.ui_bridge_service.connection_from_fields(
            replace(
                self._request,
                timeout_ms=(
                    timeout_policy.default_ms
                    if self._request.timeout_ms is None
                    else timeout_policy.validate(self._request.timeout_ms)
                ),
            )
        )
