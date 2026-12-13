"""OpenHCS MCP capability binder and server profile."""

from __future__ import annotations

from arraypipe.mcp.binder import ApplicationMcpCapabilityBinder
from arraypipe.mcp.server import McpServerProfile

from openhcs.mcp.context import (
    OpenHCSAgentContext,
    create_agent_context,
    create_hosted_agent_context,
)


class OpenHCSMcpCapabilityBinder(ApplicationMcpCapabilityBinder):
    """MCP binder typed for OpenHCS's agent context."""

    context: OpenHCSAgentContext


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
