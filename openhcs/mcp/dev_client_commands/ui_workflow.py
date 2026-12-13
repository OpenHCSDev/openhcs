from __future__ import annotations

import argparse
import asyncio
from typing import cast

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.mcp.dev_client_call_models import McpDevToolCall
from arraypipe.mcp.dev_client_models import (
    McpDevToolBatchResponse,
    McpDevToolResult,
)
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from arraypipe.mcp.dev_client_sessions import McpDevStdioSession
from arraypipe.mcp.dev_client_socket_sessions import call_mcp_tool
from arraypipe.mcp.dev_client_wire_models import MCP_TOOL_TIMEOUT_MARGIN_SECONDS
from formbridge.bridge.service import (
    DEFAULT_UI_BRIDGE_TIMEOUT_MS,
    UiBridgeGatewayTimeoutError,
)
from formbridge.selection import SelectedItems, SelectionScope
from arraypipe.agent.dto.session import (
    DatasetRowState,
    SessionEventBatch,
    SessionEventsRequest,
)
from arraypipe.mcp.dev_client_cli_models import add_ui_connection_options
from arraypipe.mcp.dev_client_cli_options import (
    state_surface_tool_arguments,
    ui_request_tool_arguments,
    workflow_operation_receipt_tool_arguments,
)
from arraypipe.mcp.dev_client_commanding import CapabilityBackedCommandSpec
from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowKind,
    UiSelectedPlateWorkflowRequest,
)
from openhcs.agent.ui_bridge_identities import DatasetListStateSurfaceIdentity
from python_introspect import JsonValue


def selected_workflow_tool_arguments(
    args: argparse.Namespace,
) -> dict[str, JsonValue]:
    request = UiSelectedPlateWorkflowRequest.from_fields(
        workflow=UiSelectedPlateWorkflowKind(args.workflow),
        require_confirmation=args.require_confirmation,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )
from openhcs.mcp.dev_client_renderers.ui_state_surfaces import PlateManagerStateSurfaceRenderer
from openhcs.mcp.dev_client_workflow_poll_models import (
    DEFAULT_WORKFLOW_POLL_INTERVAL_SECONDS,
    DEFAULT_WORKFLOW_POLL_TIMEOUT_SECONDS,
    PollFailed,
    PollTimedOut,
    WorkflowPollBaseline,
    WorkflowPollSkipReason,
    WorkflowPollSummary,
    WorkflowPollSummaryStatus,
    WorkflowStatePollPolicy,
    state_surface_document,
)
from openhcs.mcp.dev_client_workflow_polling import (
    workflow_operation_receipt_skip_reason,
    workflow_poll_skip_reason,
    workflow_poll_summary_result,
    workflow_poll_terminal_status,
    workflow_result_action_status,
    workflow_result_event_sequence,
    workflow_result_operation_id,
    workflow_result_target_scope_ids,
    workflow_result_was_accepted,
)


class SelectedWorkflowCommandSpec(CapabilityBackedCommandSpec):
    capability = agent_capabilities.ui_selected_plate_workflow

    def configure_parser(self, parser: argparse.ArgumentParser) -> None:
        state_surface_id = DatasetListStateSurfaceIdentity.require_value()
        parser.add_argument(
            "workflow",
            choices=tuple(workflow.value for workflow in UiSelectedPlateWorkflowKind),
        )
        parser.add_argument(
            "--require-confirmation",
            action="store_true",
            help="Ask the UI bridge to reject the workflow unless confirmation is disabled.",
        )
        parser.add_argument(
            "--wait",
            "--poll-state",
            dest="poll_state",
            action="store_true",
            help=(
                f"After accepted dispatch, wait on {state_surface_id} until the "
                "selected workflow reaches its terminal state. This is workflow "
                "completion, not the wait for a UI operation receipt."
            ),
        )
        parser.add_argument(
            "--wait-selection-mode",
            "--poll-selection-mode",
            dest="poll_selection_mode",
            choices=tuple(SelectionScope.__registry__),
            default=SelectedItems.name,
            help=(f"Selection mode used while waiting on {state_surface_id}."),
        )
        parser.add_argument(
            "--wait-interval-seconds",
            "--poll-interval-seconds",
            dest="poll_interval_seconds",
            type=float,
            default=DEFAULT_WORKFLOW_POLL_INTERVAL_SECONDS,
            help="Advanced delay between bridge receipt checks.",
        )
        parser.add_argument(
            "--wait-timeout-seconds",
            "--poll-timeout-seconds",
            dest="poll_timeout_seconds",
            type=float,
            default=DEFAULT_WORKFLOW_POLL_TIMEOUT_SECONDS,
            help=f"Maximum elapsed time spent waiting on {state_surface_id}.",
        )
        add_ui_connection_options(parser)

    def calls_from_args(
        self,
        args: argparse.Namespace,
    ) -> tuple[McpDevToolCall, ...]:
        return (
            McpDevToolCall(
                self.capability.name,
                selected_workflow_tool_arguments(args),
            ),
        )

    async def _execute_session(
        self,
        session: McpDevStdioSession,
        args: argparse.Namespace,
        *,
        timeout_seconds: float,
        prepared_calls: tuple[McpDevToolCall, ...] | None = None,
    ) -> McpDevToolBatchResponse:
        if not args.poll_state:
            return cast(
                McpDevToolBatchResponse,
                await super()._execute_session(
                    session,
                    args,
                    timeout_seconds=timeout_seconds,
                    prepared_calls=prepared_calls,
                ),
            )

        state_call = McpDevToolCall(
            agent_capabilities.ui_get_state_surface.name,
            state_surface_tool_arguments(
                args,
                surface_id=(
                    DatasetListStateSurfaceIdentity.require_value()
                ),
                selection_mode=args.poll_selection_mode,
            ),
        )
        baseline_result = await call_mcp_tool(session, state_call, timeout_seconds)
        baseline_timed_out = baseline_result.has_only_agent_error_code(
            UiBridgeGatewayTimeoutError.agent_error_code
        )
        workflow_call = (
            self.calls_from_args(args)[0]
            if prepared_calls is None
            else prepared_calls[0]
        )
        workflow_result = await call_mcp_tool(
            session,
            workflow_call,
            timeout_seconds,
        )
        results = (
            [workflow_result]
            if baseline_timed_out
            else [baseline_result, workflow_result]
        )
        baseline = WorkflowPollBaseline.from_result(baseline_result)
        poll_completed = False
        poll_count = 0
        target_scope_ids = workflow_result_target_scope_ids(workflow_result)
        transient_poll_error_count = int(baseline_timed_out)
        skip_reason: WorkflowPollSkipReason | None = None
        action_status = workflow_result_action_status(workflow_result)

        if workflow_result_was_accepted(workflow_result):
            operation_id = workflow_result_operation_id(workflow_result)
            if operation_id is None:
                skip_reason = WorkflowPollSkipReason.OPERATION_RECEIPT_MISSING
                poll_status = skip_reason.poll_status
            else:
                receipt_wait_seconds = min(
                    max(args.poll_timeout_seconds, 0.0),
                    120.0,
                )
                receipt_result = await call_mcp_tool(
                    session,
                    McpDevToolCall(
                        agent_capabilities.ui_wait_for_operation_receipt.name,
                        workflow_operation_receipt_tool_arguments(
                            args,
                            operation_id=operation_id,
                        ),
                    ),
                    max(
                        timeout_seconds,
                        receipt_wait_seconds + MCP_TOOL_TIMEOUT_MARGIN_SECONDS,
                    ),
                )
                results.append(receipt_result)
                receipt_skip_reason = workflow_operation_receipt_skip_reason(
                    receipt_result
                )
                if receipt_skip_reason is None:
                    (
                        poll_status,
                        poll_completed,
                        poll_count,
                        transient_poll_error_count,
                    ) = await self._poll_workflow_state(
                        session=session,
                        state_call=state_call,
                        timeout_seconds=timeout_seconds,
                        args=args,
                        events_after=workflow_result_event_sequence(workflow_result),
                        workflow=args.workflow,
                        target_scope_ids=target_scope_ids,
                        baseline=baseline,
                        results=results,
                        transient_poll_error_count=transient_poll_error_count,
                    )
                else:
                    skip_reason = receipt_skip_reason
                    poll_status = skip_reason.poll_status
        else:
            skip_reason = workflow_poll_skip_reason(workflow_result)
            poll_status = skip_reason.poll_status

        results.append(
            workflow_poll_summary_result(
                workflow=args.workflow,
                status=poll_status,
                poll_requested=True,
                poll_completed=poll_completed,
                poll_count=poll_count,
                target_scope_ids=target_scope_ids,
                skip_reason=skip_reason,
                action_status=action_status,
                transient_poll_error_count=transient_poll_error_count,
            )
        )
        return McpDevToolBatchResponse.from_results(
            session.server_spec,
            tuple(results),
        )

    @staticmethod
    async def _poll_workflow_state(
        *,
        session: McpDevStdioSession,
        state_call: McpDevToolCall,
        timeout_seconds: float,
        args: argparse.Namespace,
        events_after: int,
        workflow: str,
        target_scope_ids: tuple[str, ...],
        results: list[McpDevToolResult],
        transient_poll_error_count: int,
        baseline: WorkflowPollBaseline | None = None,
    ) -> tuple[type[WorkflowPollSummaryStatus], bool, int, int]:
        """Re-read the workflow's state each time the session publishes events.

        Starts after the bridge receipt completes; between reads it waits on
        the running UI's session events instead of sleeping.
        """

        policy = WorkflowStatePollPolicy.from_workflow_text(workflow)
        loop = asyncio.get_running_loop()
        poll_deadline = loop.time() + args.poll_timeout_seconds

        async def await_events(after_sequence: int) -> int:
            connection_seconds = (args.timeout_ms or DEFAULT_UI_BRIDGE_TIMEOUT_MS) / 1000
            wait_seconds = min(
                max(poll_deadline - loop.time(), 0.0), 0.8 * connection_seconds
            )
            events = await call_mcp_tool(
                session,
                McpDevToolCall(
                    agent_capabilities.ui_session_events.name,
                    ui_request_tool_arguments(
                        args,
                        SessionEventsRequest(
                            after_sequence=after_sequence,
                            timeout_seconds=wait_seconds,
                        ),
                        timeout_ms=args.timeout_ms,
                    ),
                ),
                timeout_seconds + wait_seconds,
            )
            batch = events.decoded_payload_as(SessionEventBatch)
            return after_sequence if batch is None else batch.last_sequence

        poll_count = 0
        terminal_status: type[WorkflowPollSummaryStatus] | None = None
        while True:
            poll_result = await call_mcp_tool(
                session,
                state_call,
                timeout_seconds,
            )
            poll_count += 1
            if poll_result.has_errors():
                if poll_result.has_only_agent_error_code(
                    UiBridgeGatewayTimeoutError.agent_error_code
                ):
                    transient_poll_error_count += 1
                    if loop.time() >= poll_deadline:
                        results.append(poll_result)
                        break
                    events_after = await await_events(events_after)
                    continue
                results.append(poll_result)
                terminal_status = PollFailed
                break
            results.append(poll_result)
            if baseline is None or policy.can_evaluate(poll_result, baseline):
                terminal_status = workflow_poll_terminal_status(
                    poll_result,
                    target_scope_ids=target_scope_ids,
                    policy=policy,
                )
                if terminal_status is not None:
                    break
            if loop.time() >= poll_deadline:
                break
            events_after = await await_events(events_after)

        status = terminal_status or PollTimedOut
        return (
            status,
            status.handle_poll_workflow_state,
            poll_count,
            transient_poll_error_count,
        )

    def render_compact(self, response, args: argparse.Namespace) -> str:

        response = McpDevToolBatchResponse.for_rendering(response)
        summary = next(
            (
                result.first_decoded_payload()
                for result in response.results
                if result.tool == WorkflowPollSummary.tool_name
            ),
            None,
        )
        if summary is None:
            return super().render_compact(response, args)
        lines = [
            f"Workflow: {McpDevOutputRenderer.text(summary.workflow)}",
            (
                "Action: "
                f"{McpDevOutputRenderer.text(summary.action_status)} "
                f"poll={summary.status.name} count={summary.poll_count}"
            ),
        ]
        if summary.target_scope_ids:
            lines.append(f"Targets: {', '.join(summary.target_scope_ids)}")
        summary.append_skip_reason_line(lines)
        lines.extend(McpDevOutputRenderer.diagnostic_lines(response.diagnostic_errors()))
        final_rows = self._final_state_rows(response)
        if final_rows:
            lines.append("Rows:")
            lines.extend(PlateManagerStateSurfaceRenderer.row_lines(final_rows))
        return "\n".join(lines)

    @staticmethod
    def _final_state_rows(
        response: McpDevToolBatchResponse,
    ) -> tuple[DatasetRowState, ...]:
        result = next(
            (
                result
                for result in reversed(response.results)
                if result.tool == agent_capabilities.ui_get_state_surface.name
            ),
            None,
        )
        if result is None or result.has_errors():
            return ()

        # The selected workflow targets PlateManager, whose state renderer
        # decodes the document body into its declared state record.
        document = state_surface_document(result)
        if document is None:
            return ()
        return PlateManagerStateSurfaceRenderer.state_from_document(document).rows
