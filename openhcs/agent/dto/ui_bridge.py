"""The OpenHCS UI-bridge state surfaces: datasets, pipeline editor, debug session, live measurements."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum

from arraypipe.authoring.ui_identities import DatasetListStateSurfaceIdentity
from python_introspect import (
    JsonObject,
)
import openhcs.agent.ui_bridge_application  # noqa: F401  (declares the OpenHCS bridge application)
from formbridge.contracts import (
    AGENT_PARAMETER_DESCRIPTION_METADATA_KEY,
    AGENT_PARAMETER_PRODUCER_OUTPUT_CONTRACT_METADATA_KEY,
    AgentCliRequest,
    AgentError,
    AgentWarning,
)
from arraypipe.authoring.session.operations import SessionOperation
from arraypipe.authoring.session.operations.datasets import DatasetWorkflowOperation
from formbridge.selection import (
    SelectedScopeIdsArgument,
    SelectedScopeIdsCarrier,
)
from formbridge.bridge.dto import (
    UiActionCatalog,
    UiActionInvokeResult,
    UiBridgeConfirmationRequirement,
    UiBridgeConfirmationRequirementCarrier,
    UiMutationRequestToken,
    UiMutationRequestTokenCarrier,
)


def _dataset_workflow_enum() -> type[Enum]:
    """The dataset workflow operations, as a wire enum of operation ids."""
    members = {
        operation.workflow_name: operation.operation_id
        for operation in SessionOperation.all()
        if issubclass(operation, DatasetWorkflowOperation)
    }
    return Enum("UiSelectedPlateWorkflowKind", members, type=str)


UiSelectedPlateWorkflowKind = _dataset_workflow_enum()


@dataclass(frozen=True, slots=True)
class UiSelectedPlateWorkflowRequest(
    SelectedScopeIdsCarrier,
    UiBridgeConfirmationRequirementCarrier,
    UiMutationRequestTokenCarrier,
    AgentCliRequest,
):
    workflow: UiSelectedPlateWorkflowKind
    observed_selection_revision_token: str | None = field(
        default=None,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                "Action-selection revision returned as selection_revision_token by "
                "the action-catalog producer for the same selected-plate workflow; "
                "do not pass a PlateManager state revision token."
            ),
            AGENT_PARAMETER_PRODUCER_OUTPUT_CONTRACT_METADATA_KEY: UiActionCatalog,
        },
    )

    @classmethod
    def from_fields(
        cls,
        *,
        workflow: UiSelectedPlateWorkflowKind,
        target_scope_ids: list[str] | None = None,
        observed_selection_revision_token: str | None = None,
        request_token: str | None = None,
        require_confirmation: bool = False,
    ) -> UiSelectedPlateWorkflowRequest:
        selected_scope_ids = SelectedScopeIdsArgument.from_optional_iterable(
            target_scope_ids
        )
        return cls(
            workflow=workflow,
            selected_scope_ids=selected_scope_ids.selected_scope_ids,
            observed_selection_revision_token=observed_selection_revision_token,
            request_token=UiMutationRequestToken(value=request_token),
            confirmation_requirement=UiBridgeConfirmationRequirement.from_flag(
                require_confirmation
            ),
        )

    def as_tool_arguments(self) -> JsonObject:
        """Project the declared workflow factory fields to MCP arguments."""

        return {
            "workflow": self.workflow.value,
            "target_scope_ids": list(self.selected_scope_ids),
            "observed_selection_revision_token": (
                self.observed_selection_revision_token
            ),
            "request_token": self.request_token.value,
            "require_confirmation": self.confirmation_is_required(),
        }


@dataclass(frozen=True, slots=True)
class UiSelectedPlateWorkflowResult:
    schema_version: str
    workflow: UiSelectedPlateWorkflowKind
    action_result: UiActionInvokeResult
    state_surface_id: str = DatasetListStateSurfaceIdentity.require_value()
    errors: tuple[AgentError, ...] = ()
    warnings: tuple[AgentWarning, ...] = ()
