"""UI bridge renderers for the MCP dev client."""

from __future__ import annotations

from abc import ABC, abstractmethod



from openhcs.agent.capability_declarations import agent_capabilities
from formbridge.contracts import AgentWarning
from openhcs.agent.dto.mcp import McpServerHealthResult
from formbridge.bridge.dto import (
    QT_TOP_LEVEL_WINDOW_KIND,
    UiActionCatalog,
    UiActionInvokeResult,
    UiActionSummary,
    UiBridgeCatalog,
    UiBridgeStatus,
    UiCodeDocument,
    UiCodeDocumentApplyResult,
    UiCodeDocumentCatalog,
    UiCodeDocumentSummary,
    UiCodeDocumentValidationResult,
    UiSnapshotRef,
    UiWidgetActionInvokeResult,
    UiWidgetActionSummary,
    UiWidgetTreeNode,
    UiWidgetTreeResult,
    UiWindowCatalog,
    UiWindowSummary,
)
from openhcs.agent.dto.ui_bridge import UiSelectedPlateWorkflowResult
from openhcs.agent.ui_bridge_identities import MainWindowWidgetIdentity
from openhcs.mcp.dev_client_models import McpDevToolBatchResponse
from openhcs.mcp.dev_client_render_options import (
    CatalogRenderOptions,
    CodeDocumentRenderOptions,
    McpDevOutputRenderOptions,
    UiActionCatalogRenderOptions,
    WidgetTreeRenderOptions,
)
from openhcs.mcp.dev_client_rendering import (
    McpDevOutputRenderer,
    diagnostic_lines,
)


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


class WidgetTreeOutlineRenderer(McpDevOutputRenderer):
    """Human-readable outline of a widget tree."""

    output_contract = UiWidgetTreeResult
    render_options_type = WidgetTreeRenderOptions
    MAX_LABEL_CHARS = 96
    TECHNICAL_WIDGET_CLASSES = frozenset({"QHeaderView", "QScrollBar", "QSplitterHandle"})
    TECHNICAL_OBJECT_NAME_PREFIX = "qt_scrollarea_"

    @classmethod
    def render_payload(
        cls, payload: UiWidgetTreeResult, options: WidgetTreeRenderOptions
    ) -> str:
        lines: list[str] = []
        lines.extend(cls.optional_lines(payload.summary, cls._summary_lines))
        root = payload.root
        if root is None:
            lines.append("Tree: <not returned; use --include-tree or outline mode>")
        else:
            root, missing_notice = options.resolve_outline_root(root, cls)
            if missing_notice is not None:
                lines.append(missing_notice)
                return "\n".join(lines)
            if lines:
                lines.append("")
            lines.append("Tree:")
            actions = {action.path_id: action for action in payload.actionable_widgets}
            lines.extend(cls._node_lines(root, "  ", options, actions))
        if payload.tree_truncated:
            lines.extend(("", "Tree truncated by max depth/node limits."))
        if payload.actionable_widgets_truncated:
            lines.append("Actionable widget list truncated by max node limits.")
        return "\n".join(lines)

    @classmethod
    def _first_node_with_class(
        cls, node: UiWidgetTreeNode, class_name: str
    ) -> UiWidgetTreeNode | None:
        if node.class_name == class_name:
            return node
        return next(
            (
                match
                for child in node.children
                if (match := cls._first_node_with_class(child, class_name)) is not None
            ),
            None,
        )

    @classmethod
    def _summary_lines(cls, summary: UiWindowSummary) -> list[str]:
        status_parts = [
            f"dirty={summary.dirty}",
            f"dirty_fields={summary.dirty_field_count}",
            f"default_diff={summary.signature_diff}",
            f"default_diff_fields={summary.signature_diff_field_count}",
        ]
        if summary.semantic_markers:
            status_parts.append("markers=" + ",".join(summary.semantic_markers))
        if summary.error_dialog:
            status_parts.append("error_dialog")
        return [f"Window: {summary.title}", "Status: " + " ".join(status_parts)]

    @classmethod
    def _node_lines(
        cls,
        node: UiWidgetTreeNode,
        prefix: str,
        options: WidgetTreeRenderOptions,
        actions: dict[str, UiWidgetActionSummary],
    ) -> list[str]:
        lines = [f"{prefix}{cls._node_label(node, actions)}"]
        for child in node.children:
            if not cls._is_hidden_technical_node(child, options):
                lines.extend(cls._node_lines(child, f"{prefix}  ", options, actions))
        return lines

    @classmethod
    def _is_hidden_technical_node(
        cls, node: UiWidgetTreeNode, options: WidgetTreeRenderOptions
    ) -> bool:
        if options.include_technical_widgets:
            return False
        return (
            node.class_name in cls.TECHNICAL_WIDGET_CLASSES
            or not node.visible
            or node.object_name.startswith(cls.TECHNICAL_OBJECT_NAME_PREFIX)
        )

    @classmethod
    def _node_label(
        cls, node: UiWidgetTreeNode, actions: dict[str, UiWidgetActionSummary]
    ) -> str:
        parts = [part for part in (node.class_name,) if part]
        if node.object_name:
            parts.append(f"#{node.object_name}")
        addressable = node.actionable or (
            node.visible and any(node.action_kinds)
        )
        path_id = node.path_id if addressable else ""
        action = actions[path_id] if path_id in actions else None
        semantic_parts = [] if action is None else cls._semantic_parts(action)
        if not semantic_parts:
            label = next((text for text in (node.text, node.title) if text), None)
            if label:
                parts.append(f'"{cls._compact_text(label)}"')
            if node.current_text:
                parts.append(f'current="{cls._compact_text(node.current_text)}"')
        if path_id:
            parts.append(f"path={path_id}")
            parts.extend(semantic_parts)
            parts.extend(cls._interaction_state_parts(node))
        return " ".join(parts)

    @staticmethod
    def _interaction_state_parts(node: UiWidgetTreeNode) -> list[str]:
        if node.actionable:
            return []
        parts: list[str] = []
        if not node.visible:
            parts.append("hidden")
        if not node.enabled:
            parts.append("disabled")
        elif not node.clickable:
            parts.append("not-clickable")
        return parts

    @classmethod
    def _semantic_parts(cls, action: UiWidgetActionSummary) -> list[str]:
        scope_id = action.object_state_scope_id
        markers = "".join(action.semantic_markers) or (
            ("*" if action.dirty else "") + ("_" if action.signature_diff else "")
        )
        if not scope_id and not markers:
            return []
        parts = [f"[{markers or '-'}]"]
        if scope_id:
            parts.append(f"scope={cls._compact_text(scope_id)}")
        if action.field_path:
            parts.append(f"field={cls._compact_text(action.field_path)}")
        return parts

    @classmethod
    def _compact_text(cls, text: str) -> str:
        compact = " ".join(text.split())
        if len(compact) <= cls.MAX_LABEL_CHARS:
            return compact
        return f"{compact[: cls.MAX_LABEL_CHARS - 3]}..."


class CodeDocumentCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for UI code-document catalogs."""

    output_contract = UiCodeDocumentCatalog
    render_options_type = CatalogRenderOptions

    @classmethod
    def render_payload(
        cls, payload: UiCodeDocumentCatalog, options: CatalogRenderOptions
    ) -> str:
        documents, visible = options.select(payload.documents, cls._document_line)
        lines = [
            f"Code documents: count={len(payload.documents)} "
            f"matched={len(documents)} shown={len(visible)}",
            *options.filter_lines(),
        ]
        if visible:
            lines.append("Documents:")
            lines.extend(cls._document_line(document) for document in visible)
        if len(visible) < len(documents):
            lines.append(f"...<truncated {len(documents) - len(visible)} documents>")
        return "\n".join(lines)

    @classmethod
    def _document_line(cls, document: UiCodeDocumentSummary) -> str:
        return (
            f"- {document.document_id}: widget={document.widget_id} "
            f"readable={document.readable} writable={document.writable} "
            f"selection={document.current_selection_count}/{document.total_scope_count} "
            f"modes={cls.sequence_text(document.supported_selection_modes)} "
            f"title={cls.quoted(document.title)}"
        )


class CodeDocumentRenderer(McpDevOutputRenderer):
    """Compact renderer for one UI code document."""

    output_contract = UiCodeDocument
    render_options_type = CodeDocumentRenderOptions

    @classmethod
    def render_payload(
        cls, payload: UiCodeDocument, options: CodeDocumentRenderOptions
    ) -> str:
        summary = payload.summary
        snapshot = payload.current_snapshot
        snapshot_text = (
            "<none>@<none> head=<none>"
            if snapshot is None
            else f"{snapshot.branch}@{snapshot.index} head={snapshot.is_head}"
        )
        lines = [
            f"Code document: id={summary.document_id} title={cls.quoted(summary.title)} "
            f"widget={summary.widget_id} writable={summary.writable} "
            f"mode={cls.text(payload.selection_mode)} "
            f"scopes={cls.sequence_text(payload.selected_scope_ids)}",
            f"Revision: token={cls.text(payload.current_revision_token)} "
            f"sha256={payload.sha256} bytes={payload.size_bytes} "
            f"snapshot={snapshot_text}",
        ]
        if options.include_source:
            lines.extend(("Source:", options.source_text(payload.source)))
        return "\n".join(lines)


class CodeDocumentValidationRenderer(McpDevOutputRenderer):
    """Compact renderer for UI code-document validation results."""

    output_contract = UiCodeDocumentValidationResult

    @classmethod
    def render_payload(
        cls, payload: UiCodeDocumentValidationResult, options: McpDevOutputRenderOptions
    ) -> str:
        return (
            f"Code document validation: id={payload.document_id} valid={payload.valid} "
            f"normalized_scopes={cls.sequence_text(payload.normalized_scope_ids)}"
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


class CodeDocumentApplyRenderer(UiMutationRenderer):
    """Compact renderer for UI code-document apply results."""

    output_contract = UiCodeDocumentApplyResult

    @classmethod
    def render_payload(
        cls, payload: UiCodeDocumentApplyResult, options: McpDevOutputRenderOptions
    ) -> str:
        return "\n".join(
            (
                f"Code document apply: id={payload.document_id} "
                f"applied={payload.applied} outcome={payload.outcome} "
                f"operation={cls.text(payload.operation_id)}",
                f"Revision: base={payload.base_revision_token} "
                f"current={cls.text(payload.current_revision_token)} "
                f"new={cls.text(payload.new_revision_token)}",
                cls.acknowledgement_line(payload.receipt),
                (
                    "Snapshots: current="
                    f"{'<none>' if payload.current_snapshot is None else cls._snapshot_text(payload.current_snapshot)} "
                    "undo="
                    f"{'<none>' if payload.undo_snapshot is None else cls._snapshot_text(payload.undo_snapshot)}"
                ),
            )
        )

    @staticmethod
    def _snapshot_text(snapshot: UiSnapshotRef) -> str:
        return f"{snapshot.branch}@{snapshot.index}:{snapshot.snapshot_id}"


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
