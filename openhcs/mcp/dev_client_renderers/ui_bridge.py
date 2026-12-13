"""UI bridge renderers for the MCP dev client."""

from __future__ import annotations





from arraypipe.mcp.dev_client_renderers.ui_bridge import UiActionResultRenderer
from formbridge.bridge.dto import UiActionInvokeResult
from openhcs.agent.dto.ui_bridge import UiSelectedPlateWorkflowResult


class UiSelectedPlateWorkflowRenderer(UiActionResultRenderer):
    """Workflow wrapper owns its nested action, not a second action schema."""

    output_contract = UiSelectedPlateWorkflowResult

    @classmethod
    def action_result(
        cls, payload: UiSelectedPlateWorkflowResult
    ) -> UiActionInvokeResult:
        return payload.action_result

    @classmethod
    def introduction_lines(
        cls, payload: UiSelectedPlateWorkflowResult
    ) -> tuple[str, ...]:
        return (
            f"Workflow: {payload.workflow.value} state_surface={payload.state_surface_id}",
        )
