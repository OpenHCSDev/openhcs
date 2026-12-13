from __future__ import annotations

import argparse
import asyncio
import sys
import tempfile
from collections.abc import Callable, Sequence
from contextlib import AbstractContextManager, nullcontext
from dataclasses import dataclass
from typing import TextIO

from arraypipe.agent.capability_declarations import (
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
)
from arraypipe.mcp.dev_client_call_models import McpDevCliUsageError
from arraypipe.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolListResponse,
)
from arraypipe.mcp.dev_client_sessions import McpDevStdioSession
from arraypipe.mcp.dev_client_transport import open_mcp_dev_session
from arraypipe.mcp.dev_client_wire_models import (
    DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS,
    McpDevServerSpec,
    captured_server_stderr_tail,
)
from python_introspect import JsonObject, to_jsonable

from openhcs.mcp.dev_client_cli_parsers import require_json_object_payload
from openhcs.mcp.dev_client_commanding import McpDevCommandSpec
from openhcs.mcp.dev_client_parser import _build_parser


@dataclass(frozen=True, slots=True)
class McpDevCommandExecution:
    """One canonical dev-client command executed on a persistent MCP session."""

    argv: tuple[str, ...]
    payload: JsonObject
    rendered_output: str
    returncode: int
    server_stderr_tail: str | None


class McpDevClient:
    """Synchronous command client backed by one initialized MCP stdio session."""

    def __init__(
        self,
        python_executable: str = sys.executable,
        *,
        surface_profile: LocalCapabilitySurfaceProfile | None = None,
        initialize_timeout_seconds: float = DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS,
        server_stderr: TextIO | None = None,
        use_resident_server: bool | None = None,
        stdin_context: Callable[[], AbstractContextManager[None]] = nullcontext,
    ) -> None:
        self.server_spec = McpDevServerSpec(
            python_executable,
            surface_profile=(
                FullLocalCapabilitySurfaceProfile()
                if surface_profile is None
                else surface_profile
            ),
        )
        self.initialize_timeout_seconds = initialize_timeout_seconds
        self._parser = _build_parser()
        self._runner = asyncio.Runner()
        self._owns_server_stderr = server_stderr is None
        self._server_stderr = (
            tempfile.TemporaryFile(
                mode="w+",
                encoding="utf-8",
                errors="replace",
            )
            if server_stderr is None
            else server_stderr
        )
        self._session = McpDevStdioSession(self.server_spec, self._server_stderr)
        self._session_cm = None
        self._use_resident_server = use_resident_server
        self._stdin_context = stdin_context
        self._session_started = False
        self._closed = False

    async def _start(self) -> None:
        self._session_cm = open_mcp_dev_session(
            self.server_spec,
            self._server_stderr,
            initialize_timeout_seconds=self.initialize_timeout_seconds,
            use_resident_server=self._use_resident_server,
            stdio_session_factory=lambda: McpDevStdioSession(
                self.server_spec, self._server_stderr
            ),
        )
        self._session = await self._session_cm.__aenter__()
        self._session_started = True

    def start(self) -> McpDevClient:
        """Start and initialize the owned stdio session."""
        if self._session_started or self._closed:
            raise RuntimeError("MCP dev client cannot be started in its current state.")
        try:
            self._runner.run(self._start())
        except BaseException:
            self.close()
            raise
        return self

    def __enter__(self) -> McpDevClient:
        return self.start()

    async def _execute_session(
        self,
        command_spec: McpDevCommandSpec,
        args: argparse.Namespace,
    ) -> McpDevToolBatchResponse | McpDevToolListResponse:
        command_spec.prepare_input(args, stdin_context=self._stdin_context)
        prepared_calls = command_spec.calls_from_args(args)
        for call in prepared_calls:
            call.require_surface_profile(self.server_spec.surface_profile)
        return await command_spec.run_session(
            self._session,
            args,
            prepared_calls=prepared_calls,
        )

    def execute(
        self,
        argv: Sequence[str],
        *,
        timeout_seconds: float | None = None,
    ) -> McpDevCommandExecution:
        """Execute one command with an optional transport-inactivity override."""
        if not self._session_started or self._closed:
            raise RuntimeError("MCP dev client is not active.")
        normalized_argv = tuple(argv)
        args = self._parser.parse_args(normalized_argv)
        if timeout_seconds is not None:
            args.timeout_seconds = timeout_seconds
        command_spec = McpDevCommandSpec.for_name(args.command)
        try:
            response = self._runner.run(self._execute_session(command_spec, args))
        except McpDevCliUsageError:
            raise
        except Exception as exc:
            response = command_spec.transport_failure_response(
                self.server_spec,
                command_spec.execution_phase,
                exc,
                server_stderr_tail=captured_server_stderr_tail(self._server_stderr),
            )
        payload = require_json_object_payload(to_jsonable(response))
        returncode = 0 if args.allow_error_payloads else int(response.has_errors())
        return McpDevCommandExecution(
            argv=normalized_argv,
            payload=payload,
            rendered_output=command_spec.render_result(response, args),
            returncode=returncode,
            server_stderr_tail=captured_server_stderr_tail(self._server_stderr),
        )

    def close(self) -> None:
        if self._closed:
            return
        try:
            if self._session_started and self._session_cm is not None:
                self._runner.run(self._session_cm.__aexit__(None, None, None))
                self._session_cm = None
        finally:
            self._session_started = False
            self._runner.close()
            if self._owns_server_stderr:
                self._server_stderr.close()
            self._closed = True

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback,
    ) -> None:
        del exc_type, exc_value, traceback
        self.close()
