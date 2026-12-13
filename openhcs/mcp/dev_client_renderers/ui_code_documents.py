from __future__ import annotations

from arraypipe.mcp.dev_client_render_options import (
    CatalogRenderOptions,
    CodeDocumentRenderOptions,
    McpDevOutputRenderOptions,
    WidgetTreeRenderOptions,
)
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from formbridge.bridge.dto import (
    UiCodeDocument,
    UiCodeDocumentApplyResult,
    UiCodeDocumentCatalog,
    UiCodeDocumentSummary,
    UiCodeDocumentValidationResult,
    UiSnapshotRef,
    UiWidgetActionSummary,
    UiWidgetTreeNode,
    UiWidgetTreeResult,
    UiWindowSummary,
)
from openhcs.mcp.dev_client_renderers.ui_bridge import UiMutationRenderer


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
