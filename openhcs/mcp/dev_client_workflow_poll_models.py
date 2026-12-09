from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
from python_introspect import JsonValue, dataclass_from_mapping

from formbridge.bridge.dto import UiStateSurfaceDocument
from openhcs.agent.dto.ui_bridge import UiPlateManagerState, UiSelectedPlateWorkflowKind
from openhcs.authoring.session.operations import SessionOperation
from openhcs.authoring.session.operations.datasets import DatasetWorkflowOperation
from openhcs.core.util.jsonable import Jsonable
from openhcs.mcp.dev_client_models import McpDevToolResult

DEFAULT_WORKFLOW_POLL_INTERVAL_SECONDS = 0.5


DEFAULT_WORKFLOW_POLL_TIMEOUT_SECONDS = 30.0


class WorkflowPollSummaryStatus(ABC, metaclass=AutoRegisterMeta):
    """Machine-readable selected-workflow polling outcome; ``name`` is its spelling."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None

    @classmethod
    def handle_mcp_error(cls) -> bool:
        """Dispatch behavior for mcp_error."""
        return True

    @classmethod
    def handle_poll_workflow_state(cls) -> bool:
        """Dispatch behavior for _poll_workflow_state."""
        return False


class PollCompleted(WorkflowPollSummaryStatus):
    name = "completed"

    @classmethod
    def handle_mcp_error(cls) -> bool:
        return False

    @classmethod
    def handle_poll_workflow_state(cls) -> bool:
        return True


class PollFailed(WorkflowPollSummaryStatus):
    name = "failed"


class PollTimedOut(WorkflowPollSummaryStatus):
    name = "timeout"


class PollSkipped(WorkflowPollSummaryStatus):
    name = "skipped"


class WorkflowPollSkipReason(str, Enum):
    """Machine-readable reason selected-workflow polling did not start."""

    poll_status: type[WorkflowPollSummaryStatus]

    WORKFLOW_NOT_ACCEPTED = (
        "workflow_not_accepted",
        PollSkipped,
    )
    WORKFLOW_TOOL_ERROR = (
        "workflow_tool_error",
        PollSkipped,
    )
    OPERATION_RECEIPT_MISSING = (
        "operation_receipt_missing",
        PollFailed,
    )
    OPERATION_RECEIPT_FAILED = (
        "operation_receipt_failed",
        PollFailed,
    )
    OPERATION_RECEIPT_TIMEOUT = (
        "operation_receipt_timeout",
        PollTimedOut,
    )

    def __new__(
        cls,
        value: str,
        poll_status: type[WorkflowPollSummaryStatus],
    ) -> WorkflowPollSkipReason:
        member = str.__new__(cls, value)
        member._value_ = value
        member.poll_status = poll_status
        return member


@dataclass(frozen=True, slots=True)
class WorkflowStatePollPolicy:
    """Terminal-state policy for one selected dataset workflow step."""

    operation: type[DatasetWorkflowOperation]

    @classmethod
    def from_workflow_text(cls, workflow: str) -> WorkflowStatePollPolicy:
        operation = SessionOperation.named(UiSelectedPlateWorkflowKind(workflow).value)
        if not issubclass(operation, DatasetWorkflowOperation):
            raise TypeError(f"{workflow!r} is not a dataset workflow step.")
        return cls(operation=operation)

    def can_evaluate(
        self,
        result: McpDevToolResult,
        baseline: WorkflowPollBaseline,
    ) -> bool:
        """Return whether this observation can prove workflow terminality."""
        return baseline.changed_by(result) or self.operation.terminal_state_is_idempotent


@dataclass(frozen=True, slots=True)
class WorkflowPollSummary(Jsonable):
    """Structured selected-workflow polling summary for agent recovery logic."""

    tool_name: ClassVar[str] = "mcp_dev_selected_workflow_poll"
    workflow: str | None
    status: type[WorkflowPollSummaryStatus]
    poll_requested: bool
    poll_completed: bool
    poll_count: int
    target_scope_ids: tuple[str, ...]
    skip_reason: WorkflowPollSkipReason | None
    action_status: str | None
    transient_poll_error_count: int = 0

    @property
    def mcp_error(self) -> bool:
        return self.status.handle_mcp_error()

    def append_skip_reason_line(self, lines: list[str]) -> None:
        """Append the formatted skip-reason line when this summary recorded one."""
        if self.skip_reason is not None:
            lines.append(f"Skip reason: {self.skip_reason.value}")

    def as_payload(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {
            "poll_status": self.status.name,
            "poll_requested": self.poll_requested,
            "poll_completed": self.poll_completed,
            "poll_count": self.poll_count,
            "target_scope_ids": list(self.target_scope_ids),
        }
        if self.workflow is not None:
            payload["workflow"] = self.workflow
        if self.skip_reason is not None:
            payload["skip_reason"] = self.skip_reason.value
        if self.action_status is not None:
            payload["action_status"] = self.action_status
        if self.transient_poll_error_count:
            payload["transient_poll_error_count"] = self.transient_poll_error_count
        return payload

    def to_jsonable(self) -> JsonValue:
        """The owning summary preserves its existing external CLI projection."""
        return self.as_payload()


@dataclass(frozen=True, slots=True)
class WorkflowPollBaseline:
    """State-surface identity captured before dispatching a UI workflow."""

    revision_token: str | None
    object_state_token: int | None

    @classmethod
    def from_result(
        cls,
        result: McpDevToolResult,
    ) -> WorkflowPollBaseline | None:
        state = plate_manager_state(result)
        if state is None:
            return None
        return cls(
            revision_token=state.current_revision_token,
            object_state_token=state.object_state_token,
        )

    def changed_by(self, result: McpDevToolResult) -> bool:
        state = plate_manager_state(result)
        if state is None:
            return False
        return state.for_state_changed_by(self)


def state_surface_document(result: McpDevToolResult) -> UiStateSurfaceDocument | None:
    """Retain the declared envelope; only its dynamic document body is JSON."""
    return result.decoded_payload_as(UiStateSurfaceDocument)


def plate_manager_state(result: McpDevToolResult) -> UiPlateManagerState | None:
    """The PlateManager state carried by a state-surface read, decoded once."""
    document = state_surface_document(result)
    if document is None or not document.payload:
        return None
    return dataclass_from_mapping(UiPlateManagerState, document.payload)
