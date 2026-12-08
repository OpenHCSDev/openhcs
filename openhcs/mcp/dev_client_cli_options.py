"""CLI option builders and typed argument parsers for the MCP dev client."""

from __future__ import annotations

import argparse
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import ClassVar, Generic, TypeVar

from python_introspect import JsonValue
from zmqruntime.config import TransportMode

from formbridge.bridge.dto import (
    UiBridgeOperationWaitRequest,
    UiStateSurfaceRequest,
)
from formbridge.contracts import AgentCliRequest
from openhcs.agent.capabilities import get_agent_capability
from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    LocalCapabilitySurfaceProfile,
)
from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowKind,
    UiSelectedPlateWorkflowRequest,
)
from openhcs.agent.dto.viewer import VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
from openhcs.mcp.control_timeout import (
    McpControlTimeoutPolicy,
    McpUiBridgeTimeoutPolicy,
    McpViewerTimeoutPolicy,
)

AliasValueT = TypeVar("AliasValueT")


class McpDevCliUsageError(argparse.ArgumentTypeError, ValueError):
    """Local command-line validation failure before an MCP call is made."""


@dataclass(frozen=True, slots=True)
class PositionalOptionAlias(Generic[AliasValueT]):
    """Resolve one CLI positional/option convenience pair without duplicating semantics."""

    positional: AliasValueT | None
    option: AliasValueT | None
    default: AliasValueT | None
    value_name: str
    option_name: str

    def resolve(self) -> AliasValueT | None:
        if self.option is not None:
            if self.positional is not None and self.positional != self.option:
                raise McpDevCliUsageError(
                    f"Cannot pass both positional {self.value_name} and "
                    f"{self.option_name} with different values."
                )
            return self.option
        return self.positional if self.positional is not None else self.default


@dataclass(frozen=True, slots=True)
class McpDevToolCall:
    """One MCP tool invocation issued against a fresh stdio server."""

    name: str
    arguments: dict[str, JsonValue]

    def require_surface_profile(
        self,
        profile: LocalCapabilitySurfaceProfile,
    ) -> None:
        """Reject a call absent from the selected declaration-derived surface."""

        try:
            capability = get_agent_capability(self.name)
        except KeyError as exc:
            raise McpDevCliUsageError(
                f"{self.name!r} is not a declared current-source OpenHCS capability."
            ) from exc
        if capability.supports_surface_profile(profile):
            return
        supported_profiles = LocalCapabilitySurfaceProfile.names_including(capability)
        surface_options = ", ".join(
            f"--surface {surface_name}" for surface_name in supported_profiles
        )
        raise McpDevCliUsageError(
            f"{self.name!r} is not available on the {profile.name!r} MCP surface. "
            f"Use one of: {surface_options}."
        )


class McpToolArgumentRecord(ABC):
    """Nominal record that can project to MCP tool arguments."""

    @abstractmethod
    def as_tool_arguments(self) -> dict[str, JsonValue]:
        """Return the sparse JSON object passed to an MCP tool."""


class McpToolArguments:
    """Project typed command payloads to MCP tool argument mappings."""

    @staticmethod
    def from_payload(payload: JsonValue) -> dict[str, JsonValue]:
        if not isinstance(payload, dict):
            raise TypeError("MCP tool arguments must project to a JSON object.")
        return payload

    @classmethod
    def from_record(
        cls,
        payload: McpToolArgumentRecord,
    ) -> dict[str, JsonValue]:
        return cls.from_payload(payload.as_tool_arguments())


class McpTimeoutValidatedArguments:
    """Shared CLI-side timeout validation for MCP control argument records."""

    timeout_policy: ClassVar[type[McpControlTimeoutPolicy]]
    timeout_option_name: ClassVar[str] = "--timeout-ms"
    timeout_ms: int | None

    def __post_init__(self) -> None:
        if self.timeout_ms is not None:
            try:
                resolved = self.timeout_policy.validate(self.timeout_ms)
            except ValueError as exc:
                raise McpDevCliUsageError(f"{self.timeout_option_name}: {exc}") from exc
            object.__setattr__(self, "timeout_ms", resolved)


@dataclass(frozen=True, slots=True)
class ViewerConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for viewer control tools."""

    timeout_policy = McpViewerTimeoutPolicy

    port: int
    host: str
    transport_mode: TransportMode | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        allow_positional_value_after_port_option: bool = False,
    ) -> ViewerConnectionArguments:
        return cls(
            port=viewer_port_argument(
                args,
                allow_positional_value_after_port_option=(
                    allow_positional_value_after_port_option
                ),
            ),
            host=args.host,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            timeout_ms=args.timeout_ms,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {
            "port": self.port,
            "host": self.host,
        }
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload

    @property
    def window_control_timeout_ms(self) -> int:
        return (
            VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
            if self.timeout_ms is None
            else self.timeout_ms
        )


@dataclass(frozen=True, slots=True)
class UiConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for UI bridge tools."""

    timeout_policy = McpUiBridgeTimeoutPolicy

    host: str | None
    port: int | None
    transport_mode: TransportMode | None
    auth_token: str | None
    descriptor_file_path: str | None
    bridge_instance_id: str | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        timeout_ms: int | None,
    ) -> UiConnectionArguments:
        return cls(
            host=args.host,
            port=args.port,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            auth_token=args.auth_token,
            descriptor_file_path=args.descriptor_file_path,
            bridge_instance_id=args.bridge_instance_id,
            timeout_ms=timeout_ms,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {}
        if self.host is not None:
            payload["host"] = self.host
        if self.port is not None:
            payload["port"] = self.port
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.auth_token is not None:
            payload["auth_token"] = self.auth_token
        if self.descriptor_file_path is not None:
            payload["descriptor_file_path"] = self.descriptor_file_path
        if self.bridge_instance_id is not None:
            payload["bridge_instance_id"] = self.bridge_instance_id
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload


@dataclass(frozen=True, slots=True)
class UiToolArguments(McpToolArgumentRecord):
    """Typed top-level arguments for UI bridge tools that only need connection."""

    connection: UiConnectionArguments

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {"connection": self.connection.as_tool_arguments()}


def viewer_connection_arguments(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=(
                allow_positional_value_after_port_option
            ),
        )
    )


def optional_route_key_argument(
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    if (
        positional_route_key
        and option_route_key
        and positional_route_key != option_route_key
    ):
        raise McpDevCliUsageError(
            "Cannot pass both positional route_key and --route-key with different values."
        )
    return option_route_key or positional_route_key


def add_viewer_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    parser.add_argument("--timeout-ms", type=int)


def add_viewer_port_argument(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("port", nargs="?")
    parser.add_argument(
        "--port",
        dest="port_option",
        type=int,
        help="Viewer control port; alias for the positional port argument.",
    )


def _optional_int_text(value: str) -> int | None:
    try:
        return int(value)
    except ValueError:
        return None


def viewer_positional_value_after_port_option(args: argparse.Namespace) -> str | None:
    positional_value = args.port
    if args.port_option is None or positional_value is None:
        return None
    if _optional_int_text(positional_value) is not None:
        return None
    return positional_value


def viewer_port_argument(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> int:
    positional_port = args.port
    option_port = args.port_option
    if positional_port is None and option_port is None:
        raise McpDevCliUsageError("Viewer command requires a port argument or --port.")
    positional_port_value = (
        None if positional_port is None else _optional_int_text(positional_port)
    )
    if positional_port is not None and positional_port_value is None:
        if allow_positional_value_after_port_option and option_port is not None:
            return option_port
        raise McpDevCliUsageError("Viewer positional port must be an integer.")
    if (
        positional_port_value is not None
        and option_port is not None
        and positional_port_value != option_port
    ):
        raise McpDevCliUsageError(
            "Viewer positional port and --port must match when both are set."
        )
    return option_port if option_port is not None else positional_port_value


def viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    return optional_route_key_argument(
        port_alias_route_key or positional_route_key,
        option_route_key,
    )


def required_viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str:
    route_key = viewer_route_key_argument(args, positional_route_key, option_route_key)
    if route_key is None:
        raise McpDevCliUsageError(
            "Viewer command requires a route key argument or --route-key."
        )
    return route_key


def viewer_visible_route_keys_argument(args: argparse.Namespace) -> list[str]:
    route_keys = list(args.visible_route_keys)
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    if port_alias_route_key is not None:
        route_keys.insert(0, port_alias_route_key)
    if not route_keys:
        raise McpDevCliUsageError(
            "Viewer isolation requires at least one visible route key."
        )
    return route_keys


def add_runtime_connection_options(
    parser: argparse.ArgumentParser,
    *,
    include_port: bool,
) -> None:
    if include_port:
        parser.add_argument("port", type=int)
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    persistence = parser.add_mutually_exclusive_group()
    persistence.add_argument(
        "--persistent",
        dest="persistent",
        action="store_true",
        default=True,
    )
    persistence.add_argument(
        "--non-persistent",
        dest="persistent",
        action="store_false",
    )
    parser.add_argument("--timeout-ms", type=int)


def add_ui_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host")
    parser.add_argument("--port", type=int)
    parser.add_argument("--transport-mode")
    parser.add_argument("--auth-token")
    parser.add_argument("--descriptor-file-path")
    parser.add_argument("--bridge-instance-id")
    parser.add_argument("--timeout-ms", type=int)


def ui_connection_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiConnectionArguments.from_args(args, timeout_ms=timeout_ms)
    )


def ui_tool_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiToolArguments(
            connection=UiConnectionArguments.from_args(
                args,
                timeout_ms=timeout_ms,
            )
        )
    )


def selected_workflow_tool_arguments(
    args: argparse.Namespace,
) -> dict[str, JsonValue]:
    request = UiSelectedPlateWorkflowRequest.from_fields(
        workflow=UiSelectedPlateWorkflowKind(args.workflow),
        require_confirmation=args.require_confirmation,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def ui_request_tool_arguments(
    args: argparse.Namespace,
    request: AgentCliRequest,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    """Add a UI connection envelope to request-owned MCP arguments."""

    arguments = McpToolArguments.from_payload(request.as_tool_arguments())
    arguments["connection"] = ui_connection_arguments(
        args,
        timeout_ms=timeout_ms,
    )
    return arguments


def workflow_operation_receipt_tool_arguments(
    args: argparse.Namespace,
    *,
    operation_id: str,
) -> dict[str, JsonValue]:
    """Project one accepted workflow's declared bridge-receipt request."""

    receipt_request = UiBridgeOperationWaitRequest.from_fields(
        operation_id=operation_id,
        timeout_seconds=min(max(args.poll_timeout_seconds, 0.0), 120.0),
        poll_interval_seconds=min(max(args.poll_interval_seconds, 0.05), 5.0),
    )
    return ui_request_tool_arguments(
        args,
        timeout_ms=args.timeout_ms,
        request=receipt_request,
    )


def state_surface_tool_arguments(
    args: argparse.Namespace,
    *,
    surface_id: str,
    selection_mode: str,
    base_revision_token: str | None = None,
) -> dict[str, JsonValue]:
    request = UiStateSurfaceRequest.from_fields(
        surface_id=surface_id,
        selection_mode=selection_mode,
        base_revision_token=base_revision_token,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def mcp_dev_command_key(
    name: str,
    command_spec_type: type,
) -> str | None:
    """Return the declared CLI command key for a dev-client command spec."""
    del name
    declared_command = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "command", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_command, str):
        return declared_command
    declared_capability = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "capability", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_capability, type) and issubclass(
        declared_capability, AgentCapabilityDeclaration
    ):
        return declared_capability.cli_command
    return None
