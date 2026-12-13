"""The viewer control timeout, an OpenHCS policy on the kernel's MCP control timeout base."""

from __future__ import annotations

from arraypipe.agent.dto.viewer_window_control_request import VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
from arraypipe.mcp.control_timeout import McpControlTimeoutPolicy



class McpViewerTimeoutPolicy(McpControlTimeoutPolicy):
    """MCP projection of the viewer control timeout contract."""

    label = "Viewer"
    default_ms = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
    max_ms = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
