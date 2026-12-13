"""OpenHCS MCP capability binder and server profile."""

from __future__ import annotations

from collections.abc import Mapping
from inspect import Parameter

from arraypipe.agent.viewer_capabilities import ViewerCapabilityMcpBinder
from arraypipe.mcp.server import McpCapabilityBinder, McpServerProfile
from arraypipe.mcp.server_connection_args import (
    McpUiBridgeConnectionRequest,
    McpViewerConnectionToolArgs,
    McpViewerConnectionToolFields,
    UiBridgeConnectionToolArgs,
)
from arraypipe.mcp.viewer_timeout import McpViewerTimeoutPolicy
from arraypipe.util.jsonable import JsonValue
from formbridge.bridge.transport import UiBridgeConnectionSpec

from arraypipe.agent.ui_connection import UiBridgeCapabilityMcpBinder
from openhcs.mcp.context import (
    OpenHCSAgentContext,
    create_agent_context,
    create_hosted_agent_context,
)


class OpenHCSMcpCapabilityBinder(
    McpCapabilityBinder,
    UiBridgeCapabilityMcpBinder,
    ViewerCapabilityMcpBinder,
):
    """MCP binder with OpenHCS UI-bridge and viewer connection parameters."""

    context: OpenHCSAgentContext

    @staticmethod
    def ui_connection_parameter() -> Parameter:
        return Parameter(
            "connection",
            Parameter.KEYWORD_ONLY,
            default=None,
            annotation=McpUiBridgeConnectionRequest | None,
        )

    def ui_connection(self, arguments: Mapping[str, JsonValue]) -> UiBridgeConnectionSpec:
        connection = arguments["connection"]
        tool_args = (
            UiBridgeConnectionToolArgs.default()
            if connection is None
            else UiBridgeConnectionToolArgs.from_request(connection)
        )
        return tool_args.resolve(self.context)

    @staticmethod
    def viewer_connection_parameters() -> tuple[Parameter, ...]:
        return McpViewerConnectionToolFields.signature_parameters(McpViewerTimeoutPolicy)

    @staticmethod
    def viewer_control(
        arguments: Mapping[str, JsonValue],
    ) -> McpViewerConnectionToolArgs:
        return McpViewerConnectionToolFields.from_tool_arguments(
            arguments
        ).to_control_args(McpViewerTimeoutPolicy)


class OpenHCSMcpServerProfile(McpServerProfile):
    """Registers OpenHCS's MCP context factories and UI/viewer binder with the kernel."""

    application = "openhcs"
    binder_type = OpenHCSMcpCapabilityBinder

    @classmethod
    def create_agent_context(cls) -> OpenHCSAgentContext:
        return create_agent_context()

    @classmethod
    def create_hosted_agent_context(cls) -> OpenHCSAgentContext:
        return create_hosted_agent_context()
