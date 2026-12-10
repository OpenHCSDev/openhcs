"""OpenHCS console entrypoints that activate OpenHCS before running arraypipe MCP."""

from __future__ import annotations

from collections.abc import Sequence

import openhcs  # noqa: F401
from arraypipe.mcp.bootstrap import main as _bootstrap_main
from arraypipe.mcp.http import main as _http_main


def main_stdio(argv: Sequence[str] | None = None) -> int:
    return _bootstrap_main(argv)


def main_http(argv: Sequence[str] | None = None) -> int:
    return _http_main(argv)
