from __future__ import annotations

import asyncio
import json
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TextIO, cast

from python_introspect import JsonValue

from openhcs.mcp.dev_client_cli_models import McpDevToolCall
from openhcs.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolListResponse,
    McpDevToolResult,
)
from openhcs.mcp.dev_client_sessions import McpDevStdioSession
from openhcs.mcp.dev_client_wire_models import (
    McpDevProtocolError,
    McpDevServerSpec,
    mcp_tool_metadata_from_wire,
)


async def call_mcp_tool(
    session: McpDevStdioSession,
    call: McpDevToolCall,
    timeout_seconds: float,
) -> McpDevToolResult:
    call.require_surface_profile(session.server_spec.surface_profile)
    result = await session.call_tool(
        call.name,
        call.arguments,
        timeout_seconds=timeout_seconds,
    )
    return McpDevToolResult.from_payload(call.name, result)


class McpDevSocketSession(McpDevStdioSession):
    """MCP JSON-RPC session over a resident server's unix socket.

    The socket transport speaks the identical newline-framed JSON-RPC wire
    format as the stdio transport, so every protocol method above is reused;
    only channel ownership differs (one socket stream pair instead of one
    subprocess pipe pair).
    """

    def __init__(
        self,
        server_spec: McpDevServerSpec,
        server_stderr: TextIO,
        socket_path: Path,
    ) -> None:
        super().__init__(server_spec, server_stderr)
        self.socket_path = socket_path
        self._reader: asyncio.StreamReader | None = None
        self._writer: asyncio.StreamWriter | None = None

    async def __aenter__(self) -> McpDevSocketSession:
        self._reader, self._writer = await asyncio.open_unix_connection(
            str(self.socket_path)
        )
        return self

    async def __aexit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback,
    ) -> None:
        del exc_type, exc_value, traceback
        if self._writer is not None:
            self._writer.close()
            try:
                await self._writer.wait_closed()
            except (BrokenPipeError, OSError):
                pass
            self._writer = None
            self._reader = None

    def require_process(self) -> asyncio.subprocess.Process:
        raise McpDevProtocolError("Socket sessions do not own a subprocess.")

    async def write_message(self, message: Mapping[str, JsonValue]) -> None:
        if self._writer is None:
            raise McpDevProtocolError("MCP socket session is not connected.")
        self._writer.write(self._encode_json_line(message))
        await self._writer.drain()

    async def read_message(self, *, timeout_seconds: float) -> Mapping[str, JsonValue]:
        if self._reader is None:
            raise McpDevProtocolError("MCP socket session is not connected.")
        line = await self._read_json_line(self._reader, timeout_seconds)
        try:
            message = json.loads(line.decode("utf-8"))
        except json.JSONDecodeError as exc:
            raise McpDevProtocolError("MCP socket emitted invalid JSON.") from exc
        if not isinstance(message, Mapping):
            raise McpDevProtocolError("MCP socket emitted a non-object message.")
        return cast(Mapping[str, JsonValue], message)


async def call_mcp_session(
    session: McpDevStdioSession,
    calls: Sequence[McpDevToolCall],
    *,
    timeout_seconds: float,
) -> McpDevToolBatchResponse:
    """Issue tool calls through an initialized MCP session."""
    results: list[McpDevToolResult] = []
    for call in calls:
        results.append(await call_mcp_tool(session, call, timeout_seconds))
    return McpDevToolBatchResponse.from_results(
        session.server_spec,
        tuple(results),
    )


async def list_mcp_session_tools(
    session: McpDevStdioSession,
    *,
    timeout_seconds: float,
) -> McpDevToolListResponse:
    """Return registered tools from an initialized MCP session."""
    result = await session.list_tools(timeout_seconds=timeout_seconds)
    return McpDevToolListResponse.from_tools(
        session.server_spec,
        tuple(mcp_tool_metadata_from_wire(tool) for tool in result),
    )
