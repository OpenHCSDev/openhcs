"""OpenHCS microscopy and workflow command declarations for the MCP dev client."""

from openhcs.mcp.dev_client_commands import (
    knowledge_pipeline as knowledge_pipeline,
    plate as plate,
    plate_file_commands as plate_file_commands,
    selected_plate as selected_plate,
    ui_inspection_commands as ui_inspection_commands,
    ui_workflow as ui_workflow,
)

__all__ = (
    "knowledge_pipeline",
    "plate",
    "plate_file_commands",
    "selected_plate",
    "ui_inspection_commands",
    "ui_workflow",
)
