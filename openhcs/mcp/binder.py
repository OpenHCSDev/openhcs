"""OpenHCS MCP server profile."""

from __future__ import annotations

from arraypipe.mcp.server import McpServerProfile

from openhcs.mcp.context import (
    OpenHCSAgentContext,
    create_agent_context,
    create_hosted_agent_context,
)


class OpenHCSMcpServerProfile(McpServerProfile):
    """Registers OpenHCS's MCP context factories with the kernel."""

    application = "openhcs"

    @classmethod
    def create_agent_context(cls) -> OpenHCSAgentContext:
        return create_agent_context()

    @classmethod
    def create_hosted_agent_context(cls) -> OpenHCSAgentContext:
        return create_hosted_agent_context()
