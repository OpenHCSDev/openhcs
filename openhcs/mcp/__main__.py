"""Run the OpenHCS MCP server via `python -m openhcs.mcp`."""

import openhcs  # noqa: F401
from arraypipe.mcp.bootstrap import main

if __name__ == "__main__":
    raise SystemExit(main())
