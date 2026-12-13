"""MCP development client entrypoint for the active OpenHCS checkout."""

from __future__ import annotations

import openhcs as _openhcs
from arraypipe.mcp.dev_client import main

_ACTIVE_APP = _openhcs


if __name__ == "__main__":
    raise SystemExit(main())
