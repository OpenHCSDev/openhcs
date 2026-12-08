"""Domain command declarations for the MCP dev client."""

from openhcs.mcp.dev_client_commands import (
    knowledge_pipeline as knowledge_pipeline,
    plate_file_commands as plate_file_commands,
    selected_plate as selected_plate,
    ui_object_state as ui_object_state,
    ui_workflow as ui_workflow,
    viewer_inspection as viewer_inspection,
)
from openhcs.mcp.dev_client_commands import plate as plate
from openhcs.mcp.dev_client_commands import ui as ui
from openhcs.mcp.dev_client_commands import viewer as viewer

__all__ = (
    "knowledge_pipeline",
    "plate",
    "ui",
    "viewer",
)
