"""MCPB entry point for the PyPI-distributed OpenHCS MCP server."""

from openhcs.mcp.entrypoints import main_stdio


if __name__ == "__main__":
    raise SystemExit(main_stdio())
