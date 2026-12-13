"""The OpenHCS GUI's in-process UI bridge specialization."""

from __future__ import annotations

from dataclasses import replace

from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.authoring.ui_identities import (
    DatasetListStateSurfaceIdentity,
    DatasetListWidgetIdentity,
)
from arraypipe.qt.services.ui_agent_bridge import ArrayPipeUiAgentBridgeService
from formbridge.bridge.dto import UiActionInvokeRequest
from formbridge.bridge.service import serves

from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowRequest,
    UiSelectedPlateWorkflowResult,
)
from openhcs.agent.services.ui_bridge_service import (
    UiBridgeSelectedPlateWorkflowOperation,
)


class OpenHCSUiAgentBridgeService(ArrayPipeUiAgentBridgeService):
    """OpenHCS GUI in-process bridge: ArrayPipe's generic bridge plus plate workflow."""

    @serves(UiBridgeSelectedPlateWorkflowOperation)
    def selected_plate_workflow(
        self,
        request: UiSelectedPlateWorkflowRequest,
    ) -> UiSelectedPlateWorkflowResult:
        action_result = self.invoke_action(
            UiActionInvokeRequest(
                widget_id=DatasetListWidgetIdentity.require_value(),
                action_id=request.workflow.value,
                selected_scope_ids=request.selected_scope_ids,
                observed_selection_revision_token=(
                    request.observed_selection_revision_token
                ),
                request_token=request.request_token,
                confirmation_requirement=request.confirmation_requirement,
            )
        )
        if not action_result.workflow_status_surface_ids:
            action_result = replace(
                action_result,
                workflow_status_surface_ids=(
                    DatasetListStateSurfaceIdentity.require_value(),
                ),
            )
        return UiSelectedPlateWorkflowResult(
            schema_version=SCHEMA_VERSION,
            workflow=request.workflow,
            action_result=action_result,
            errors=action_result.errors,
            warnings=action_result.warnings,
        )
