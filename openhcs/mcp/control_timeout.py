"""Shared fail-fast timeout policy for MCP control endpoints."""

from __future__ import annotations

from typing import ClassVar

from formbridge.bridge.service import DEFAULT_UI_BRIDGE_TIMEOUT_MS
from openhcs.agent.dto.viewer_window_control_request import VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

MIN_MCP_CONTROL_TIMEOUT_MS = 1


class McpControlTimeoutPolicy:
    """Shared bounds mechanism for declaration-owned MCP control timeouts."""

    label: ClassVar[str]
    default_ms: ClassVar[int]
    min_ms: ClassVar[int] = MIN_MCP_CONTROL_TIMEOUT_MS
    max_ms: ClassVar[int]

    @classmethod
    def resolve(cls, requested_timeout_ms: int | None) -> int:
        """An omitted timeout at a CLI or script boundary means this policy's default."""
        if requested_timeout_ms is None:
            return cls.default_ms
        return cls.validate(requested_timeout_ms)

    @classmethod
    def validate(cls, requested_timeout_ms: int) -> int:
        if requested_timeout_ms < cls.min_ms:
            raise ValueError(
                f"{cls.label} MCP timeout must be at least {cls.min_ms}ms."
            )
        if requested_timeout_ms > cls.max_ms:
            raise ValueError(
                f"{cls.label} MCP timeout must not exceed {cls.max_ms}ms."
            )
        return requested_timeout_ms


class McpUiBridgeTimeoutPolicy(McpControlTimeoutPolicy):
    """MCP projection of the UI bridge connection timeout contract."""

    label = "UI bridge"
    default_ms = DEFAULT_UI_BRIDGE_TIMEOUT_MS
    max_ms = DEFAULT_UI_BRIDGE_TIMEOUT_MS


class McpViewerTimeoutPolicy(McpControlTimeoutPolicy):
    """MCP projection of the viewer control timeout contract."""

    label = "Viewer"
    default_ms = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
    max_ms = VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
