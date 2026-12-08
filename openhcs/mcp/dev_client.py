"""MCP development client for the active OpenHCS checkout."""

from __future__ import annotations

import argparse
import asyncio
import logging
import os
import shlex
import sys
import tempfile
from collections.abc import Callable, Iterator, Sequence
from contextlib import AbstractContextManager, contextmanager, nullcontext
from dataclasses import dataclass
from typing import TextIO

from python_introspect import JsonObject, to_jsonable
from openhcs.agent.capability_declarations import (
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
)
from openhcs.mcp.dev_client_cli_options import (
    McpDevCliUsageError,
    McpDevToolCall,
    state_surface_tool_arguments as state_surface_tool_arguments,
)
from openhcs.mcp.dev_client_cli_parsers import (
    parse_json_object,
    require_json_object_payload,
)
from openhcs.mcp.dev_client_commanding import McpDevCommandSpec
from openhcs.mcp import dev_client_commands as dev_client_commands
from openhcs.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolListResponse,
    McpDevToolResult as McpDevToolResult,
    _command_failed,
)
from openhcs.mcp.dev_client_rendering import (
    DEFAULT_CODE_DOCUMENT_MAX_CHARS as DEFAULT_CODE_DOCUMENT_MAX_CHARS,
)
from openhcs.mcp.dev_client_transport import (
    McpDevStdioSession,
    open_mcp_dev_session,
)
from openhcs.mcp.dev_client_wire_models import (
    DEFAULT_CALL_TIMEOUT_SECONDS,
    DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS as DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS,
    McpDevClientPhase as McpDevClientPhase,
    McpDevServerSpec,
    McpDevTransportFailure as McpDevTransportFailure,
    captured_server_stderr_tail,
)
from openhcs.mcp.dev_client_workflow_polling import (
    WorkflowPollSummaryStatus as WorkflowPollSummaryStatus,
    WorkflowStatePollPolicy as WorkflowStatePollPolicy,
    workflow_poll_has_reached_terminal_state as workflow_poll_has_reached_terminal_state,
    workflow_poll_summary_result as workflow_poll_summary_result,
    workflow_poll_terminal_status as workflow_poll_terminal_status,
)

_DECLARATION_MODULES = (dev_client_commands,)

__all__ = (
    "DEFAULT_CODE_DOCUMENT_MAX_CHARS",
    "DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS",
    "McpDevCliUsageError",
    "McpDevClientPhase",
    "McpDevClient",
    "McpDevCommandExecution",
    "McpDevCommandSpec",
    "McpDevServerSpec",
    "McpDevToolCall",
    "McpDevToolResult",
    "McpDevTransportFailure",
    "WorkflowPollSummaryStatus",
    "WorkflowStatePollPolicy",
    "_build_parser",
    "_calls_from_args",
    "_command_failed",
    "main",
    "parse_json_object",
    "state_surface_tool_arguments",
    "workflow_poll_has_reached_terminal_state",
    "workflow_poll_summary_result",
    "workflow_poll_terminal_status",
)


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


def _build_parser() -> argparse.ArgumentParser:
    root_options = argparse.ArgumentParser(add_help=False)
    _add_common_options(root_options, suppress_defaults=False)
    command_options = argparse.ArgumentParser(
        add_help=False,
        argument_default=argparse.SUPPRESS,
    )
    _add_common_options(command_options, suppress_defaults=True)

    parser = argparse.ArgumentParser(
        description=(
            "Launch a fresh OpenHCS MCP stdio server from this checkout and "
            "call development tools without relying on Codex MCP process reuse."
        ),
        parents=[root_options],
    )

    subparsers = parser.add_subparsers(dest="command", required=True)
    for command_spec in McpDevCommandSpec.all_specs():
        command_spec.register_parser(subparsers, command_options)
    shell_parser = subparsers.add_parser(
        _SHELL_COMMAND_NAME,
        aliases=_SHELL_COMMAND_ALIASES,
        help="Run multiple dev-client commands through one persistent MCP session.",
        parents=[command_options],
    )
    shell_parser.set_defaults(command=_SHELL_COMMAND_NAME)
    shell_parser.add_argument(
        "--command",
        dest="command_lines",
        action="append",
        help="Execute one command line; repeat for a non-interactive batch.",
    )
    shell_parser.add_argument(
        "--stop-on-error",
        action="store_true",
        help="Stop the session after the first usage, transport, or tool error.",
    )
    shell_parser.add_argument(
        "--no-prompt",
        action="store_true",
        help="Do not print the interactive shell prompt.",
    )
    return parser


def _add_common_options(
    parser: argparse.ArgumentParser,
    *,
    suppress_defaults: bool,
) -> None:
    if suppress_defaults:
        parser.add_argument(
            "--python",
            help="Python executable used to launch `-m openhcs.mcp`.",
        )
        parser.add_argument(
            "--timeout-seconds",
            type=float,
            help="Client-side timeout for initialize, list, and each tool call.",
        )
        parser.add_argument(
            "--allow-error-payloads",
            action="store_true",
            help="Exit zero even when a tool returns MCP or OpenHCS agent errors.",
        )
        parser.add_argument(
            "--surface",
            choices=LocalCapabilitySurfaceProfile.names(),
            help="MCP capability surface used by the fresh server.",
        )
        parser.add_argument(
            "--resident",
            dest="resident_server",
            action=argparse.BooleanOptionalAction,
            help=(
                "Reuse a resident MCP server over a unix socket across "
                "command invocations. --no-resident uses a fresh stdio "
                "server per command."
            ),
        )
        return

    parser.add_argument(
        "--python",
        default=sys.executable,
        help="Python executable used to launch `-m openhcs.mcp`.",
    )
    parser.add_argument(
        "--timeout-seconds",
        type=float,
        default=DEFAULT_CALL_TIMEOUT_SECONDS,
        help="Client-side timeout for initialize, list, and each tool call.",
    )
    parser.add_argument(
        "--allow-error-payloads",
        action="store_true",
        default=False,
        help="Exit zero even when a tool returns MCP or OpenHCS agent errors.",
    )
    parser.add_argument(
        "--surface",
        choices=LocalCapabilitySurfaceProfile.names(),
        default=FullLocalCapabilitySurfaceProfile.name,
        help="MCP capability surface used by the fresh server (default: full).",
    )
    parser.add_argument(
        "--resident",
        dest="resident_server",
        action=argparse.BooleanOptionalAction,
        default=True,
        help=(
            "Reuse a resident MCP server over a unix socket across command "
            "invocations (default). --no-resident uses a fresh stdio server "
            "per command."
        ),
    )


def _calls_from_args(args: argparse.Namespace) -> tuple[McpDevToolCall, ...]:
    command_spec = McpDevCommandSpec.for_name(args.command)
    command_spec.prepare_input(args)
    return command_spec.calls_from_args(args)


def write_stdout(text: str) -> bool:
    """Write CLI output without traceback when downstream pipes close early."""
    try:
        sys.stdout.write(text)
        sys.stdout.write("\n")
        sys.stdout.flush()
    except BrokenPipeError:
        sys.stdout = open(os.devnull, "w")
        return False
    return True


async def _run_async(
    args: argparse.Namespace,
) -> McpDevToolBatchResponse | McpDevToolListResponse:
    server_spec = McpDevServerSpec(
        args.python,
        surface_profile=LocalCapabilitySurfaceProfile.for_name(args.surface),
    )
    return await McpDevCommandSpec.for_name(args.command).run(server_spec, args)


_SHELL_COMMAND_NAME = "shell"
_SHELL_COMMAND_ALIASES = ("session", "batch")
_SHELL_COMMAND_NAMES = frozenset((_SHELL_COMMAND_NAME, *_SHELL_COMMAND_ALIASES))


def _persistent_command_argv(
    command_line: str,
    args: argparse.Namespace,
) -> tuple[str, ...]:
    command_argv = tuple(shlex.split(command_line))
    if command_argv[:1] and command_argv[0] in _SHELL_COMMAND_NAMES:
        raise McpDevCliUsageError(
            "A persistent shell cannot start another shell session."
        )
    prefix = ["--timeout-seconds", str(args.timeout_seconds)]
    if args.allow_error_payloads:
        prefix.append("--allow-error-payloads")
    return (*prefix, *command_argv)


@contextmanager
def _persistent_shell_terminal(
    stdin: TextIO,
) -> Iterator[Callable[[], AbstractContextManager[None]]]:
    """Own terminal mode for the whole session, including queued commands."""
    if os.name != "posix":
        yield nullcontext
        return
    # input() uses this standard editor's native hook, not canonical line assembly.
    import readline  # noqa: F401
    import termios
    import tty

    descriptor = stdin.fileno()
    original_mode = termios.tcgetattr(descriptor)

    @contextmanager
    def source_input() -> Iterator[None]:
        # Preserve the existing stdin-source EOF and exact-byte semantics.
        # Re-enter command mode immediately after preparation, not after a tool.
        termios.tcsetattr(descriptor, termios.TCSANOW, original_mode)
        try:
            yield
        finally:
            tty.setcbreak(descriptor, termios.TCSANOW)

    try:
        # TCSANOW preserves input already queued; TCSAFLUSH would discard it.
        tty.setcbreak(descriptor, termios.TCSANOW)
        yield source_input
    finally:
        termios.tcsetattr(descriptor, termios.TCSANOW, original_mode)


def _run_persistent_shell(
    args: argparse.Namespace,
    *,
    stdin: TextIO | None = None,
    stdout: TextIO | None = None,
    stderr: TextIO | None = None,
) -> int:
    """Run line-oriented commands through one initialized current-source server."""
    stdin = sys.stdin if stdin is None else stdin
    stdout = sys.stdout if stdout is None else stdout
    stderr = sys.stderr if stderr is None else stderr
    command_lines = args.command_lines
    interactive = command_lines is None and stdin.isatty()
    aggregate_returncode = 0
    profile = LocalCapabilitySurfaceProfile.for_name(args.surface)

    try:
        with (
            _persistent_shell_terminal(stdin)
            if interactive else nullcontext(nullcontext)
        ) as stdin_context, McpDevClient(
            args.python,
            surface_profile=profile,
            initialize_timeout_seconds=max(
                args.timeout_seconds,
                DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS,
            ),
            use_resident_server=args.resident_server,
            stdin_context=stdin_context,
        ) as client:
            while True:
                if command_lines is None:
                    if interactive:
                        try:
                            command_line = input(
                                "" if args.no_prompt else "openhcs-mcp-dev> "
                            ) + "\n"
                        except EOFError:
                            break
                    else:
                        command_line = stdin.readline()
                    if command_line == "":
                        break
                else:
                    if not command_lines:
                        break
                    command_line = command_lines.pop(0)

                stripped_line = command_line.strip()
                if not stripped_line or stripped_line.startswith("#"):
                    continue
                if stripped_line in {"exit", "quit"}:
                    break
                try:
                    command_argv = _persistent_command_argv(stripped_line, args)
                    execution = client.execute(command_argv)
                except (McpDevCliUsageError, ValueError) as exc:
                    stderr.write(f"error: {exc}\n")
                    aggregate_returncode = 2
                except SystemExit as exc:
                    aggregate_returncode = max(
                        aggregate_returncode,
                        int(exc.code) if isinstance(exc.code, int) else 2,
                    )
                else:
                    stdout.write(execution.rendered_output)
                    stdout.write("\n")
                    stdout.flush()
                    aggregate_returncode = max(
                        aggregate_returncode,
                        execution.returncode,
                    )
                if args.stop_on_error and aggregate_returncode:
                    break
    except Exception as exc:
        stderr.write(f"MCP persistent session failed: {exc}\n")
        return 1
    return aggregate_returncode


def main(argv: Sequence[str] | None = None) -> int:
    disabled_level = logging.root.manager.disable
    registry_logger = logging.getLogger("metaclass_registry.cache")
    registry_level = registry_logger.level
    try:
        if os.getenv("OPENHCS_MCP_DEV_CLIENT_VERBOSE") is None:
            logging.disable(logging.WARNING)
        else:
            registry_logger.setLevel(logging.WARNING)
        parser = _build_parser()
        args = parser.parse_args(argv)
        if args.command == "shell":
            return _run_persistent_shell(args)
        command_spec = McpDevCommandSpec.for_name(args.command)
        try:
            response = asyncio.run(_run_async(args))
        except McpDevCliUsageError as exc:
            parser.error(str(exc))
        if not write_stdout(command_spec.render_result(response, args)):
            return 0
        if args.allow_error_payloads:
            return 0
        return int(response.has_errors())
    finally:
        logging.disable(disabled_level)
        registry_logger.setLevel(registry_level)


if __name__ == "__main__":
    raise SystemExit(main())
