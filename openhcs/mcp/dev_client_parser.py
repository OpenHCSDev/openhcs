"""Argument parser construction for the MCP dev client CLI."""

from __future__ import annotations

import argparse
import sys

from arraypipe.agent.capability_declarations import (
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
)
from arraypipe.mcp.dev_client_wire_models import DEFAULT_CALL_TIMEOUT_SECONDS

from openhcs.mcp.dev_client_commanding import McpDevCommandSpec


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


_SHELL_COMMAND_NAME = "shell"


_SHELL_COMMAND_ALIASES = ("session", "batch")
