"""The OpenHCS UI-bridge operations and its bridge connection environment."""

from __future__ import annotations


from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.agent.services.ui_bridge_service import ApplicationUiBridgeService

from formbridge.bridge.dto import (
    ActionUnavailable,
    UI_BRIDGE_UNKNOWN_WIDGET,
    UiActionIdentity,
    UiActionInvokeResult,
    UiMutationReceipt,
)
from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowRequest,
    UiSelectedPlateWorkflowResult,
)
import openhcs.agent.ui_bridge_application  # noqa: F401  (declares the OpenHCS bridge application)
from formbridge.bridge.service import UiBridgeOperation


class UiBridgeSelectedPlateWorkflowOperation(UiBridgeOperation):
    name = "selected_plate_workflow"
    request_type = UiSelectedPlateWorkflowRequest
    result_type = UiSelectedPlateWorkflowResult
    bridge_feature = "selected_plate_workflows"

    @classmethod
    def failed(cls, request, errors):
        return UiSelectedPlateWorkflowResult(
            schema_version=SCHEMA_VERSION,
            workflow=request.workflow,
            action_result=UiActionInvokeResult(
                schema_version=SCHEMA_VERSION,
                identity=UiActionIdentity(
                    widget_id=UI_BRIDGE_UNKNOWN_WIDGET,
                    action_id=request.workflow.value,
                ),
                status=ActionUnavailable,
                receipt=UiMutationReceipt.rejected_for(request.request_token),
                errors=errors,
            ),
            errors=errors,
        )


class OpenHCSUiBridgeService(ApplicationUiBridgeService):
    """OpenHCS's UI-bridge client."""
