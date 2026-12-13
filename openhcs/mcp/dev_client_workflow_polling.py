"""Shared primitives for the MCP dev client."""

from __future__ import annotations

from arraypipe.execution.manager_execution_state import ManagerExecutionState



from arraypipe.agent.dto.session import DatasetRowState
from arraypipe.mcp.dev_client_models import McpDevToolResult
from formbridge.bridge.dto import (
    UiBridgeOperationRef,
    UiBridgeOperationStatus,
)
from openhcs.agent.dto.ui_bridge import UiSelectedPlateWorkflowResult
from openhcs.mcp.dev_client_workflow_poll_models import (
    PollCompleted,
    PollFailed,
    PollTimedOut,
    WorkflowPollSkipReason,
    WorkflowPollSummary,
    WorkflowPollSummaryStatus,
    WorkflowStatePollPolicy,
    plate_manager_state,
)


def workflow_result_was_accepted(result: McpDevToolResult) -> bool:
    payload = workflow_result_payload(result)
    return payload is not None and payload.action_result.status.accepted


def workflow_result_action_status(result: McpDevToolResult) -> str | None:
    payload = workflow_result_payload(result)
    return None if payload is None else payload.action_result.status.name


def workflow_result_event_sequence(result: McpDevToolResult) -> int:
    """The session event sequence the accepted workflow started at."""
    return workflow_result_payload(result).action_result.event_sequence


def workflow_result_operation_id(result: McpDevToolResult) -> str | None:
    payload = workflow_result_payload(result)
    if payload is None:
        return None
    return payload.action_result.receipt.bridge_operation_id


def workflow_result_payload(
    result: McpDevToolResult,
) -> UiSelectedPlateWorkflowResult | None:
    """Consume the same nominal result already descended at wire ingress."""
    return result.decoded_payload_as(UiSelectedPlateWorkflowResult)


def workflow_poll_skip_reason(result: McpDevToolResult) -> WorkflowPollSkipReason:
    if result.mcp_error:
        return WorkflowPollSkipReason.WORKFLOW_TOOL_ERROR
    return WorkflowPollSkipReason.WORKFLOW_NOT_ACCEPTED


def workflow_result_target_scope_ids(result: McpDevToolResult) -> tuple[str, ...]:
    payload = workflow_result_payload(result)
    return () if payload is None else payload.action_result.target_scope_ids


def ui_bridge_operation_result(
    result: McpDevToolResult,
) -> UiBridgeOperationRef | None:
    """Consume the bridge-operation contract already decoded at ingress."""
    return result.decoded_payload_as(UiBridgeOperationRef)


def workflow_operation_receipt_skip_reason(
    result: McpDevToolResult,
) -> WorkflowPollSkipReason | None:
    """Return why a bridge receipt prevents domain-state polling, if any."""

    operation = ui_bridge_operation_result(result)
    if operation is None or operation.errors:
        return WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED
    try:
        status = UiBridgeOperationStatus.named(operation.status)
    except ValueError:
        return WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED
    return status.select_completion(
        active=WorkflowPollSkipReason.OPERATION_RECEIPT_TIMEOUT,
        succeeded=None,
        failed=WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED,
    )


def workflow_poll_has_reached_terminal_state(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
    policy: WorkflowStatePollPolicy,
) -> bool:
    if not workflow_poll_manager_is_idle(result):
        return False
    rows = workflow_poll_target_rows(
        result,
        target_scope_ids=target_scope_ids,
    )
    if not rows:
        return False

    return all(policy.operation.terminal_for_row(row) for row in rows)


def workflow_poll_terminal_status(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
    policy: WorkflowStatePollPolicy,
) -> type[WorkflowPollSummaryStatus] | None:
    if not workflow_poll_manager_is_idle(result):
        return None
    rows = workflow_poll_target_rows(
        result,
        target_scope_ids=target_scope_ids,
    )
    if not rows:
        return None
    if any(policy.operation.failed_for_row(row) for row in rows):
        return PollFailed
    if all(policy.operation.terminal_for_row(row) for row in rows):
        return PollCompleted
    return None


def workflow_poll_manager_is_idle(result: McpDevToolResult) -> bool:
    """Return whether the workflow owner has completed batch finalization."""

    state = plate_manager_state(result)
    if state is None:
        return False
    try:
        return not ManagerExecutionState(state.manager_execution_state).busy
    except ValueError:
        return False


def workflow_poll_target_rows(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
) -> tuple[DatasetRowState, ...]:
    state = plate_manager_state(result)
    if state is None:
        return ()
    if not target_scope_ids:
        return state.rows
    return tuple(row for row in state.rows if row.scope_id in target_scope_ids)


def workflow_poll_summary_result(
    *,
    workflow: str | None = None,
    status: type[WorkflowPollSummaryStatus] | None = None,
    poll_requested: bool,
    poll_completed: bool,
    poll_count: int,
    target_scope_ids: tuple[str, ...] = (),
    skip_reason: WorkflowPollSkipReason | None = None,
    action_status: str | None = None,
    transient_poll_error_count: int = 0,
) -> McpDevToolResult:
    if status is None:
        status = (
            PollCompleted
            if poll_completed
            else PollTimedOut
        )
    summary = WorkflowPollSummary(
        workflow=workflow,
        status=status,
        poll_requested=poll_requested,
        poll_completed=poll_completed,
        poll_count=poll_count,
        target_scope_ids=target_scope_ids,
        skip_reason=skip_reason,
        action_status=action_status,
        transient_poll_error_count=transient_poll_error_count,
    )
    return McpDevToolResult(
        tool=WorkflowPollSummary.tool_name,
        mcp_error=summary.mcp_error,
        payloads=(summary,),
    )
