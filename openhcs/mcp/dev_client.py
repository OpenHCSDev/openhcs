"""MCP development client for the active OpenHCS checkout."""

from __future__ import annotations

import argparse
import asyncio
import logging
import os
import shlex
import sys
from collections.abc import Callable, Iterator, Sequence
from contextlib import AbstractContextManager, contextmanager, nullcontext
from typing import TextIO

from arraypipe.agent.capability_declarations import LocalCapabilitySurfaceProfile

from openhcs.mcp.dev_client_cli_models import (
    McpDevCliUsageError,
    McpDevToolCall,
)
from openhcs.mcp.dev_client_cli_options import state_surface_tool_arguments as state_surface_tool_arguments
from openhcs.mcp.dev_client_cli_parsers import parse_json_object
from openhcs.mcp.dev_client_commanding import McpDevCommandSpec
from openhcs.mcp import dev_client_commands as dev_client_commands
from openhcs.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolListResponse,
    McpDevToolResult as McpDevToolResult,
    _command_failed,
)
from openhcs.mcp.dev_client_parser import (
    _SHELL_COMMAND_ALIASES,
    _SHELL_COMMAND_NAME,
    _build_parser,
)
from openhcs.mcp.dev_client_render_options import DEFAULT_CODE_DOCUMENT_MAX_CHARS as DEFAULT_CODE_DOCUMENT_MAX_CHARS
from openhcs.mcp.dev_client_runner import McpDevClient
from openhcs.mcp.dev_client_wire_models import (
    DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS as DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS,
    McpDevClientPhase as McpDevClientPhase,
    McpDevServerSpec,
    McpDevTransportFailure as McpDevTransportFailure,
)
from openhcs.mcp.dev_client_workflow_poll_models import (
    WorkflowPollSummaryStatus as WorkflowPollSummaryStatus,
    WorkflowStatePollPolicy as WorkflowStatePollPolicy,
)
from openhcs.mcp.dev_client_workflow_polling import (
    workflow_poll_has_reached_terminal_state as workflow_poll_has_reached_terminal_state,
    workflow_poll_summary_result as workflow_poll_summary_result,
    workflow_poll_terminal_status as workflow_poll_terminal_status,
)

_DECLARATION_MODULES = (dev_client_commands,)

__all__ = (
    'DEFAULT_CODE_DOCUMENT_MAX_CHARS',
    'DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS',
    'McpDevCliUsageError',
    'McpDevClientPhase',
    'McpDevCommandSpec',
    'McpDevServerSpec',
    'McpDevToolCall',
    'McpDevToolResult',
    'McpDevTransportFailure',
    'WorkflowPollSummaryStatus',
    'WorkflowStatePollPolicy',
    '_calls_from_args',
    '_command_failed',
    'main',
    'parse_json_object',
    'state_surface_tool_arguments',
    'workflow_poll_has_reached_terminal_state',
    'workflow_poll_summary_result',
    'workflow_poll_terminal_status',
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
