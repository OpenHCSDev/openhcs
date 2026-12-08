from __future__ import annotations

import asyncio
import json
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import ClassVar, TextIO, cast

from mcp.types import ProgressNotification
from python_introspect import JsonValue

from openhcs import __version__ as OPENHCS_VERSION
from openhcs.mcp.dev_client_cli_models import McpDevToolCall
from openhcs.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolListResponse,
    McpDevToolResult,
)
from openhcs.mcp.dev_client_wire_models import (
    McpDevJsonRpcError,
    McpDevProtocolError,
    McpDevServerSpec,
    McpWireMethod,
    McpWireProtocolVersion,
    _JsonRpcIncomingMessage,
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


class McpDevStdioSession:
    """Minimal MCP JSON-RPC stdio transport reusable across dev-client commands."""

    stdout_read_chunk_bytes: ClassVar[int] = 64 * 1024
    teardown_timeout_seconds: ClassVar[float] = 2.0

    def __init__(self, server_spec: McpDevServerSpec, server_stderr: TextIO) -> None:
        self.server_spec = server_spec
        self.server_stderr = server_stderr
        self.process: asyncio.subprocess.Process | None = None
        self.request_id = 0
        self._stdout_buffer = bytearray()

    async def __aenter__(self) -> McpDevStdioSession:
        self.process = await asyncio.create_subprocess_exec(
            self.server_spec.python_executable,
            *self.server_spec.process_args(),
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
            stderr=self.server_stderr,
            env=self.server_spec.environment(),
        )
        return self

    async def __aexit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback,
    ) -> None:
        del exc_type, exc_value, traceback
        process = self.require_process()
        # EOF is the stdio server's normal shutdown request. Give its original
        # resource owners the existing teardown budget before sending a signal.
        # Pipe closure and graceful exit share one deadline, not two waits.
        try:
            async with asyncio.timeout(self.teardown_timeout_seconds):
                if process.stdin is not None:
                    process.stdin.close()
                    try:
                        await process.stdin.wait_closed()
                    except BrokenPipeError:
                        pass
                await process.wait()
        except asyncio.TimeoutError:
            pass
        if process.returncode is None:
            try:
                process.terminate()
            except ProcessLookupError:
                pass
            try:
                await asyncio.wait_for(
                    process.wait(), timeout=self.teardown_timeout_seconds
                )
            except asyncio.TimeoutError:
                process.kill()
                await process.wait()

    def require_process(self) -> asyncio.subprocess.Process:
        if self.process is None:
            raise McpDevProtocolError("MCP stdio process was not started.")
        return self.process

    def next_request_id(self) -> int:
        self.request_id += 1
        return self.request_id

    async def initialize(self, *, timeout_seconds: float) -> None:
        result = await self.request(
            McpWireMethod.INITIALIZE,
            {
                "protocolVersion": McpWireProtocolVersion.LATEST.value,
                "capabilities": {},
                "clientInfo": {
                    "name": "openhcs-mcp-dev-client",
                    "version": OPENHCS_VERSION,
                },
            },
            timeout_seconds=timeout_seconds,
        )
        protocol_version = result.get("protocolVersion")
        if (
            not isinstance(protocol_version, str)
            or protocol_version not in McpWireProtocolVersion.supported_values()
        ):
            raise McpDevProtocolError(
                f"Unsupported MCP protocol version: {protocol_version!r}"
            )
        await self.notification(McpWireMethod.INITIALIZED)

    async def list_tools(
        self,
        *,
        timeout_seconds: float,
    ) -> tuple[Mapping[str, JsonValue], ...]:
        result = await self.request_without_params(
            McpWireMethod.LIST_TOOLS,
            timeout_seconds=timeout_seconds,
        )
        tools = result.get("tools")
        if not isinstance(tools, list):
            raise McpDevProtocolError("MCP tools/list response did not contain tools.")
        tool_records: list[Mapping[str, JsonValue]] = []
        for tool in tools:
            if not isinstance(tool, Mapping):
                raise McpDevProtocolError(
                    "MCP tools/list response contained a non-object tool."
                )
            tool_records.append(tool)
        return tuple(tool_records)

    async def call_tool(
        self,
        name: str,
        arguments: Mapping[str, JsonValue],
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        result = await self.request(
            McpWireMethod.CALL_TOOL,
            {
                "name": name,
                "arguments": arguments,
            },
            timeout_seconds=timeout_seconds,
        )
        return result

    async def request_without_params(
        self,
        method: McpWireMethod,
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        request_id = self.next_request_id()
        message: dict[str, JsonValue] = {
            "jsonrpc": "2.0",
            "id": request_id,
            "method": method.value,
        }
        return await self._send_request(
            request_id,
            method,
            message,
            timeout_seconds=timeout_seconds,
        )

    async def request(
        self,
        method: McpWireMethod,
        params: Mapping[str, JsonValue],
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        request_id = self.next_request_id()
        request_params = dict(params)
        if method.attaches_progress_token:
            request_params["_meta"] = {"progressToken": request_id}
        message: dict[str, JsonValue] = {
            "jsonrpc": "2.0",
            "id": request_id,
            "method": method.value,
            "params": request_params,
        }
        return await self._send_request(
            request_id,
            method,
            message,
            timeout_seconds=timeout_seconds,
        )

    async def _send_request(
        self,
        request_id: int,
        method: McpWireMethod,
        message: dict[str, JsonValue],
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        await self.write_message(message)
        loop = asyncio.get_running_loop()
        async with asyncio.timeout(timeout_seconds) as inactivity:
            while True:
                response = await self.read_message(timeout_seconds=timeout_seconds)
                _decoded_response = _JsonRpcIncomingMessage.from_mapping(response)
                if McpWireMethod.is_progress_method(_decoded_response.method):
                    notification = ProgressNotification.model_validate(response)
                    if notification.params.progressToken == request_id:
                        self.record_progress_notification(notification)
                        inactivity.reschedule(loop.time() + timeout_seconds)
                if _decoded_response.id != request_id:
                    continue
                error = _decoded_response.error
                if isinstance(error, Mapping):
                    raise McpDevJsonRpcError(method, error)
                result = _decoded_response.result
                if not isinstance(result, Mapping):
                    raise McpDevProtocolError(
                        f"MCP {method.value} response did not contain an object result."
                    )
                return result

    def record_progress_notification(
        self,
        notification: ProgressNotification,
    ) -> None:
        """Write one standard progress notification to the diagnostic stream."""

        progress = notification.params.progress
        message = notification.params.message
        self.server_stderr.write(
            f"MCP progress: progress={progress!r} message={message!r}\n"
        )
        self.server_stderr.flush()

    async def notification(self, method: McpWireMethod) -> None:
        await self.write_message(
            {
                "jsonrpc": "2.0",
                "method": method.value,
            }
        )

    @staticmethod
    def _encode_json_line(message: Mapping[str, JsonValue]) -> bytes:
        return json.dumps(message, separators=(",", ":")).encode("utf-8") + b"\n"

    async def write_message(self, message: Mapping[str, JsonValue]) -> None:
        process = self.require_process()
        if process.stdin is None:
            raise McpDevProtocolError("MCP subprocess stdin is unavailable.")
        process.stdin.write(self._encode_json_line(message))
        await process.stdin.drain()

    async def read_message(self, *, timeout_seconds: float) -> Mapping[str, JsonValue]:
        process = self.require_process()
        if process.stdout is None:
            raise McpDevProtocolError("MCP subprocess stdout is unavailable.")
        line = await self._read_json_line(process.stdout, timeout_seconds)
        try:
            message = json.loads(line.decode("utf-8"))
        except json.JSONDecodeError as exc:
            raise McpDevProtocolError("MCP subprocess emitted invalid JSON.") from exc
        if not isinstance(message, Mapping):
            raise McpDevProtocolError("MCP subprocess emitted a non-object message.")
        return cast(Mapping[str, JsonValue], message)

    async def _read_json_line(
        self,
        stdout: asyncio.StreamReader,
        timeout_seconds: float,
    ) -> bytes:
        """Assemble one newline-framed JSON message without a line-size ceiling."""

        deadline = asyncio.get_running_loop().time() + timeout_seconds
        search_start = 0
        while True:
            newline_index = self._stdout_buffer.find(b"\n", search_start)
            if newline_index >= 0:
                line = bytes(self._stdout_buffer[:newline_index])
                del self._stdout_buffer[: newline_index + 1]
                return line

            search_start = len(self._stdout_buffer)
            remaining_seconds = deadline - asyncio.get_running_loop().time()
            if remaining_seconds <= 0:
                raise TimeoutError
            chunk = await asyncio.wait_for(
                stdout.read(self.stdout_read_chunk_bytes),
                timeout=remaining_seconds,
            )
            if not chunk:
                if self._stdout_buffer:
                    raise McpDevProtocolError(
                        "MCP subprocess closed stdout during a JSON message."
                    )
                raise McpDevProtocolError("MCP subprocess closed stdout.")
            self._stdout_buffer.extend(chunk)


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
