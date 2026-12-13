"""UI bridge renderers for the MCP dev client."""

from __future__ import annotations

from abc import ABC, abstractmethod

from arraypipe.agent.capability_declarations import agent_capabilities
from arraypipe.agent.dto.mcp import McpServerHealthResult



from arraypipe.mcp.dev_client_models import McpDevToolBatchResponse
from arraypipe.mcp.dev_client_render_options import (
    McpDevOutputRenderOptions,
    UiActionCatalogRenderOptions,
)
from arraypipe.mcp.dev_client_rendering import (
    McpDevOutputRenderer,
    diagnostic_lines,
)
from formbridge.contracts import AgentWarning
from formbridge.bridge.dto import (
    QT_TOP_LEVEL_WINDOW_KIND,
    UiActionCatalog,
    UiActionInvokeResult,
    UiActionSummary,
    UiBridgeCatalog,
    UiBridgeStatus,
    UiWidgetActionInvokeResult,
    UiWindowCatalog,
    UiWindowSummary,
)
from openhcs.agent.dto.ui_bridge import UiSelectedPlateWorkflowResult
from openhcs.agent.ui_bridge_identities import MainWindowWidgetIdentity


class UiBridgeStatusRenderer(McpDevOutputRenderer):
    """Compact renderer for live UI bridge status."""

    output_contract = UiBridgeStatus
    unavailable_summary = "UI bridge: unavailable"

    @classmethod
    def render_payload(
        cls, payload: UiBridgeStatus, options: McpDevOutputRenderOptions
    ) -> str:
        pid = payload.descriptors[0].pid if payload.descriptors else None
        connection = payload.connection
        return "\n".join(
            (
                f"UI bridge: reachable={payload.reachable} "
                f"descriptor={cls.text(payload.descriptor_status)}",
                f"Instance: {cls.text(payload.bridge_instance_id)} pid={cls.text(pid)}",
                f"Connection: {cls.text(connection.transport_mode)} "
                f"{connection.host}:{cls.text(connection.port)}",
                f"Descriptor: {cls.text(payload.descriptor_file_path)}",
                f"Capabilities: {len(payload.supported_operations)} operations, "
                f"{len(payload.bridge_features)} features",
            )
        )


class UiWindowCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for UI window catalogs."""

    output_contract = UiWindowCatalog
    unavailable_summary = "Windows: unavailable"

    @classmethod
    def render_payload(
        cls, payload: UiWindowCatalog, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [f"Windows: {len(payload.windows)}"]
        attention_windows = tuple(
            window for window in payload.windows if cls._needs_attention(window)
        )
        if attention_windows:
            lines.append(
                f"Attention: {len(attention_windows)} visible top-level window(s): "
                + ", ".join(
                    f"{window.window_id} title={cls.quoted(window.title)}"
                    for window in attention_windows
                )
            )
        lines.extend(
            f"- {window.window_id} [{window.window_kind}] visible={window.visible} "
            f"dirty={window.dirty} diff={window.signature_diff} "
            f"title={cls.quoted(window.title)}"
            for window in payload.windows
        )
        return "\n".join(lines)

    @staticmethod
    def _needs_attention(window: UiWindowSummary) -> bool:
        """A visible stray Qt top-level window other than the main window."""
        return (
            window.visible
            and window.window_kind == QT_TOP_LEVEL_WINDOW_KIND
            and window.title != MainWindowWidgetIdentity.require_title()
        )


class UiSmokeRenderer:
    """Compact presentation of the multi-tool ``ui-smoke`` command."""

    @classmethod
    def render(cls, response) -> str:

        decoded = McpDevToolBatchResponse.for_rendering(response)
        if decoded.errors:
            return "\n".join(
                ("UI smoke: unavailable", *diagnostic_lines(decoded.errors))
            )
        mcp_errors = sum(1 for result in decoded.results if result.mcp_error)
        health: McpServerHealthResult | None = decoded.payload_for(
            agent_capabilities.health_check
        )
        status: UiBridgeStatus | None = decoded.payload_for(
            agent_capabilities.ui_bridge_status
        )
        bridges: UiBridgeCatalog | None = decoded.payload_for(
            agent_capabilities.ui_list_bridges
        )
        windows: UiWindowCatalog | None = decoded.payload_for(
            agent_capabilities.ui_list_windows
        )
        options = McpDevOutputRenderOptions()
        return "\n".join(
            (
                f"UI smoke: results={len(decoded.results)} mcp_errors={mcp_errors}",
                "Health: missing"
                if health is None
                else f"Health: status={health.status} "
                f"restart_required={health.restart_required} "
                f"stale_paths={len(health.stale_source_paths)}",
                UiBridgeStatusRenderer.unavailable_summary
                if status is None
                else McpDevOutputRenderer.render_payload_value(status, options),
                "Bridges: missing"
                if bridges is None
                else f"Bridges: live={len(bridges.bridges)} errors={len(bridges.errors)}",
                UiWindowCatalogRenderer.unavailable_summary
                if windows is None
                else McpDevOutputRenderer.render_payload_value(windows, options),
                *McpDevOutputRenderer.diagnostic_lines(decoded.diagnostic_errors()),
            )
        )


class UiMutationRenderer(McpDevOutputRenderer):
    """Shared presentation of a bridge mutation's request acknowledgement."""

    @classmethod
    def acknowledgement_line(cls, acknowledgement) -> str:
        return (
            f"Receipt: accepted={acknowledgement.accepted} "
            f"request_token={cls.text(acknowledgement.request_token.value)} "
            f"bridge_operation={cls.text(acknowledgement.bridge_operation_id)}"
        )


class UiActionCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for semantic UI action catalogs."""

    output_contract = UiActionCatalog
    render_options_type = UiActionCatalogRenderOptions

    @classmethod
    def render_payload(
        cls, payload: UiActionCatalog, options: UiActionCatalogRenderOptions
    ) -> str:
        actions = cls._selected_actions(payload, options)
        lines = [options.header_line(len(actions))]
        if actions:
            lines.append("Actions:")
            lines.extend(cls._action_line(action) for action in actions)
            hint_lines = cls._disabled_hint_lines(actions)
            if hint_lines:
                lines.append("Disabled hints:")
                lines.extend(hint_lines)
        else:
            options.append_empty_action_notice(lines)
        return "\n".join(lines)

    @staticmethod
    def _selected_actions(
        payload: UiActionCatalog, options: UiActionCatalogRenderOptions
    ) -> tuple[UiActionSummary, ...]:
        return options.for_options_selected_actions(payload)

    @classmethod
    def presented_warnings(
        cls, payload: UiActionCatalog, options: UiActionCatalogRenderOptions
    ) -> tuple[AgentWarning, ...]:
        """For one widget, only the warnings that mention it or its actions."""
        warnings = super().presented_warnings(payload, options)
        return options.for_options_presented_warnings(warnings, payload, cls)

    @classmethod
    def _disabled_hint_lines(cls, actions: tuple[UiActionSummary, ...]) -> list[str]:
        action_keys_by_hint: dict[str, list[str]] = {}
        for action in actions:
            if action.disabled_error is not None and action.disabled_error.hint:
                action_keys_by_hint.setdefault(action.disabled_error.hint, []).append(
                    f"{action.identity.widget_id}/{action.identity.action_id}"
                )
        return [
            f"- {','.join(action_keys)}: {cls.quoted(hint)}"
            for hint, action_keys in action_keys_by_hint.items()
        ]

    @classmethod
    def _action_line(cls, action: UiActionSummary) -> str:
        disabled = action.disabled_error
        disabled_text = (
            "" if disabled is None else f" disabled={disabled.code}:{disabled.message}"
        )
        return (
            f"- {action.identity.widget_id}/{action.identity.action_id}: "
            f"title={cls.quoted(action.title)} enabled={action.enabled} "
            f"confirm={action.confirmation_required} mode={action.invocation_mode} "
            f"selection={action.current_selection_count} "
            f"targets={cls.sequence_text(action.target_scope_ids)} "
            f"selection_rev={cls.text(action.selection_revision_token)} "
            f"effects={cls.sequence_text(action.side_effects)} "
            f"selection_mode={cls.text(action.selection_mode)} "
            f"surfaces={cls.sequence_text(action.related_state_surface_ids)}"
            f"{disabled_text}"
        )


class UiActionResultRenderer(UiMutationRenderer, ABC):
    """Shared presentation of the action owned by each declared result."""

    unavailable_summary = "UI action: <unavailable>"

    @classmethod
    @abstractmethod
    def action_result(cls, payload) -> UiActionInvokeResult:
        raise NotImplementedError

    @classmethod
    def introduction_lines(cls, payload) -> tuple[str, ...]:
        return ()

    @classmethod
    def render_payload(cls, payload, options: McpDevOutputRenderOptions) -> str:
        action = cls.action_result(payload)
        return "\n".join(
            (
                *cls.introduction_lines(payload),
                f"UI action invoke: "
                f"action={action.identity.widget_id}/{action.identity.action_id} "
                f"status={action.status.name}",
                cls.acknowledgement_line(action.receipt),
                (
                    f"Selection: targets={cls.sequence_text(action.target_scope_ids)} "
                    f"selection_rev={cls.text(action.selection_revision_token)}"
                ),
                (
                    f"Follow: surfaces={cls.sequence_text(action.workflow_status_surface_ids)} "
                    f"events_after={cls.text(action.event_sequence)}"
                ),
            )
        )


class UiActionInvokeRenderer(UiActionResultRenderer):
    """The direct action is already the declared invocation result."""

    output_contract = UiActionInvokeResult

    @classmethod
    def action_result(cls, payload: UiActionInvokeResult) -> UiActionInvokeResult:
        return payload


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


class UiWidgetActionInvokeRenderer(UiMutationRenderer):
    """Compact renderer for generic widget action invocation results."""

    output_contract = UiWidgetActionInvokeResult

    @classmethod
    def render_payload(
        cls, payload: UiWidgetActionInvokeResult, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Widget action invoke: window={payload.window_id} path={payload.path_id} "
            f"kind={payload.action_kind} invoked={payload.invoked}",
            cls.acknowledgement_line(payload.receipt),
        ]
        lines.extend(
            cls.optional_lines(
                payload.summary,
                lambda summary: (
                    f"Widget: label={cls.quoted(summary.label)} "
                    f"enabled={summary.enabled} clickable={summary.clickable} "
                    f"actions={cls.sequence_text(summary.action_kinds)}",
                ),
            )
        )
        return "\n".join(lines)
