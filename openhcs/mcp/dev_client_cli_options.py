"""CLI option builders and typed argument parsers for the MCP dev client."""

from __future__ import annotations

import argparse

from arraypipe.mcp.dev_client_call_models import McpDevCliUsageError
from python_introspect import JsonValue

from formbridge.bridge.dto import (
    UiBridgeOperationWaitRequest,
    UiStateSurfaceRequest,
)
from formbridge.contracts import AgentCliRequest
from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowKind,
    UiSelectedPlateWorkflowRequest,
)
from openhcs.mcp.dev_client_cli_models import (
    McpToolArgumentRecord,
    UiConnectionArguments,
    UiToolArguments,
    ViewerConnectionArguments,
    _optional_int_text,
)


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


def viewer_positional_value_after_port_option(args: argparse.Namespace) -> str | None:
    positional_value = args.port
    if args.port_option is None or positional_value is None:
        return None
    if _optional_int_text(positional_value) is not None:
        return None
    return positional_value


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
