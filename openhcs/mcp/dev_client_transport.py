"""Wire transport, JSON-RPC sessions, and response models for the MCP dev client."""

from __future__ import annotations

import os
import subprocess
import time
from collections.abc import Callable
from contextlib import AsyncExitStack, asynccontextmanager
from pathlib import Path
from typing import TextIO


from openhcs.core.util.process_environment import BOOL_TRUE_STRINGS
from openhcs.mcp.bootstrap import (
    MCP_SERVE_TRANSPORT_ARGUMENT,
    MCP_SERVE_TRANSPORT_SOCKET,
    MCP_SOCKET_PATH_ARGUMENT,
)
from openhcs.mcp.dev_client_sessions import McpDevStdioSession
from openhcs.mcp.dev_client_socket_sessions import McpDevSocketSession
from openhcs.mcp.dev_client_wire_models import (
    McpDevJsonRpcError,
    McpDevProtocolError,
    McpDevServerSpec,
)
from openhcs.mcp.socket import (
    MCP_SOCKET_SESSION_LOG_FILE_NAME,
    mcp_dev_socket_path,
    probe_socket_alive,
    wait_for_socket,
)


class McpDevTransportAuthority:
    """Select the dev-client transport: resident socket first, stdio fallback.

    The resident socket is entry-point policy: the interactive CLI enables it
    by default (its per-command processes must not pay server construction per
    call), while library callers and unit tests keep the deterministic
    per-command stdio session unless they explicitly request residency or set
    the daemon environment variable.
    """

    daemon_environment_variable = "OPENHCS_MCP_DEV_DAEMON"
    socket_ready_timeout_seconds = 12.0
    daemon_failure_marker_window_seconds = 300.0

    @classmethod
    def daemon_enabled(cls) -> bool:
        """Return whether the daemon environment variable opts in."""


        return os.getenv(cls.daemon_environment_variable, "").strip().lower() in BOOL_TRUE_STRINGS

    @classmethod
    def spawn_failure_marker_path(cls, socket_path: Path) -> Path:
        return socket_path.with_name(socket_path.name + ".spawn-failed")

    @classmethod
    def record_spawn_failure(cls, socket_path: Path) -> None:
        """Record one failed resident-server bring-up for a cooldown window."""

        marker = cls.spawn_failure_marker_path(socket_path)
        try:
            marker.write_text(str(time.time()), encoding="utf-8")
        except OSError:
            pass

    @classmethod
    def recent_spawn_failure(cls, socket_path: Path) -> bool:
        marker = cls.spawn_failure_marker_path(socket_path)
        try:
            recorded = float(marker.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return False
        return (time.time() - recorded) < cls.daemon_failure_marker_window_seconds

    @classmethod
    def clear_spawn_failure(cls, socket_path: Path) -> None:
        try:
            cls.spawn_failure_marker_path(socket_path).unlink()
        except FileNotFoundError:
            return
        except OSError:
            return

    @classmethod
    def resident_server_launch_arguments(
        cls,
        server_spec: McpDevServerSpec,
        socket_path: Path,
    ) -> tuple[str, ...]:
        """Project one server spec to resident-server process arguments."""


        return (
            *server_spec.process_args(),
            MCP_SERVE_TRANSPORT_ARGUMENT,
            MCP_SERVE_TRANSPORT_SOCKET,
            MCP_SOCKET_PATH_ARGUMENT,
            str(socket_path),
        )

    @classmethod
    def spawn_resident_server(
        cls,
        server_spec: McpDevServerSpec,
        socket_path: Path,
        server_stderr: TextIO,
    ) -> subprocess.Popen:
        """Launch one detached resident server for this checkout/surface.

        The resident process always logs to the shared daemon log file so a
        startup failure stays diagnosable after the client returns.
        """


        socket_path.parent.mkdir(parents=True, exist_ok=True)
        log_file = open(socket_path.parent / MCP_SOCKET_SESSION_LOG_FILE_NAME, "ab")
        try:
            return subprocess.Popen(
                (
                    server_spec.python_executable,
                    *cls.resident_server_launch_arguments(server_spec, socket_path),
                ),
                stdout=log_file,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                env=server_spec.environment(),
                start_new_session=True,
            )
        finally:
            log_file.close()


@asynccontextmanager
async def open_mcp_dev_session(
    server_spec: McpDevServerSpec,
    server_stderr: TextIO,
    *,
    initialize_timeout_seconds: float,
    use_resident_server: bool | None = None,
    stdio_session_factory: Callable[[], McpDevStdioSession] | None = None,
):
    """Yield an initialized MCP dev session, reusing the resident server.

    Transport selection: connect to the resident server's socket when it is
    live, otherwise launch one detached resident server and wait for it. When
    the socket transport is unavailable or disabled, fall back to the
    per-command stdio session without changing any protocol behavior.
    """


    def _default_stdio_session() -> McpDevStdioSession:
        return McpDevStdioSession(server_spec, server_stderr)

    new_stdio_session = stdio_session_factory or _default_stdio_session

    resident_requested = (
        McpDevTransportAuthority.daemon_enabled()
        if use_resident_server is None
        else use_resident_server
    )
    if not resident_requested:
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    socket_path = mcp_dev_socket_path(server_spec.surface_profile.name)

    @asynccontextmanager
    async def _socket_session():
        async with McpDevSocketSession(server_spec, server_stderr, socket_path) as s:
            await s.initialize(timeout_seconds=initialize_timeout_seconds)
            yield s

    if probe_socket_alive(socket_path):
        McpDevTransportAuthority.clear_spawn_failure(socket_path)
        async with AsyncExitStack() as connected_session:
            try:
                session = await connected_session.enter_async_context(_socket_session())
            except (OSError, McpDevProtocolError, McpDevJsonRpcError):
                pass
            else:
                # Only establishment failures can select another transport.
                # Once yielded, a request may have taken effect: propagate its
                # failure without spawning a server or yielding a second time.
                yield session
                return

    if McpDevTransportAuthority.recent_spawn_failure(socket_path):
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    try:
        McpDevTransportAuthority.spawn_resident_server(
            server_spec,
            socket_path,
            server_stderr,
        )
    except OSError:
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    if not wait_for_socket(
        socket_path,
        timeout_seconds=McpDevTransportAuthority.socket_ready_timeout_seconds,
    ):
        McpDevTransportAuthority.record_spawn_failure(socket_path)
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    async with _socket_session() as session:
        yield session
