from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass

from arraypipe.agent.dto.execution import RuntimeDebugInspectionResult
from arraypipe.agent.dto.runtime_bootstrap_dto import (
    RuntimeServerInfo,
    RuntimeServerScanResult,
)
from arraypipe.agent.dto.runtime_execution_status_dto import RuntimeExecutionStatus
from arraypipe.debug.debug_view_models import (
    DebugViewSection,
    DebugViewSectionRenderer,
    TableDebugViewSection,
    TextDebugViewSection,
)
from zmqruntime.messages import ExecutionStatusSnapshot

from formbridge.bridge.dto import UiWindowSnapshotResult
from openhcs.mcp.dev_client_render_options import CatalogRenderOptions
from openhcs.mcp.dev_client_rendering import McpDevOutputRenderer


class RuntimeServerInfoRenderer(McpDevOutputRenderer):
    """Compact renderer for one runtime server's ping state."""

    output_contract = RuntimeServerInfo
    unavailable_summary = "Runtime server: unavailable"

    @classmethod
    def render_payload(cls, payload: RuntimeServerInfo, options) -> str:
        return "\n".join(("Runtime server:", cls.server_line(payload)))

    @classmethod
    def server_line(cls, server: RuntimeServerInfo) -> str:
        return (
            "- "
            f"port={cls.text(server.connection.port)} "
            f"server={cls.text(server.server)} "
            f"reachable={server.reachable} "
            f"ready={cls.text(server.ready)} "
            f"control={cls.text(server.control_port)} "
            f"active={cls.text(server.active_executions)} "
            f"running={len(server.running_executions)} "
            f"queued={len(server.queued_executions)} "
            f"workers={len(server.workers)} "
            f"uptime={cls.seconds_text(server.uptime)} "
            f"log={cls.text(server.log_file_path)}"
        )

    @classmethod
    def seconds_text(cls, value: float | None) -> str:
        return "<none>" if value is None else f"{float(value):.1f}s"


class RuntimeServerScanRenderer(RuntimeServerInfoRenderer):
    """Compact renderer for a runtime server port scan."""

    output_contract = RuntimeServerScanResult
    unavailable_summary = "Runtime scan: unavailable"

    @classmethod
    def render_payload(cls, payload: RuntimeServerScanResult, options) -> str:
        lines = [
            "Runtime scan: "
            f"ports={cls.sequence_text(payload.ports)} "
            f"timeout_ms={payload.timeout_ms} "
            f"servers={len(payload.servers)}"
        ]
        if payload.servers:
            lines.append("Servers:")
            lines.extend(cls.server_line(server) for server in payload.servers)
        return "\n".join(lines)


class RuntimeExecutionStatusRenderer(McpDevOutputRenderer):
    """Compact renderer for one runtime execution status request."""

    output_contract = RuntimeExecutionStatus
    unavailable_summary = "Runtime execution status: unavailable"

    @classmethod
    def render_payload(cls, payload: RuntimeExecutionStatus, options) -> str:
        lines = [
            "Runtime execution status: "
            f"status={payload.status} "
            f"execution_id={cls.text(payload.execution_id)} "
            f"port={cls.text(payload.connection.port)}"
        ]
        if payload.response:
            # The execution server's status reply, decoded by its own codec.
            snapshot = ExecutionStatusSnapshot.from_dict(payload.response)
            lines.append(
                "Executions: "
                f"known={len(snapshot.executions or ())} "
                f"active={cls.text(snapshot.active_executions)} "
                f"running={len(snapshot.running_executions or ())} "
                f"queued={len(snapshot.queued_executions or ())} "
                f"uptime={RuntimeServerInfoRenderer.seconds_text(snapshot.uptime)}"
            )
        return "\n".join(lines)


@dataclass(frozen=True, slots=True)
class _DebugSectionRenderPlan(ABC):
    """Pre-filtered render plan for one debug view section."""

    section: DebugViewSection
    matches: bool
    matched_items: int

    @abstractmethod
    def render_lines(self, remaining: int) -> tuple[list[str], int]:
        """Render bounded lines for this section given ``remaining`` item budget."""


@dataclass(frozen=True, slots=True)
class _TableDebugSectionRenderPlan(_DebugSectionRenderPlan):
    columns: tuple[str, ...]
    total_rows: int
    matching_rows: tuple[tuple[str, ...], ...]
    empty_message: str | None

    def render_lines(self, remaining: int) -> tuple[list[str], int]:
        renderer = RuntimeDebugInspectionRenderer
        visible_rows = self.matching_rows[:remaining]
        shown_items = len(visible_rows)
        if self.matched_items > 0 and shown_items == 0:
            return [], 0
        lines = [
            renderer._section_header(
                self.section,
                matching_items=self.matched_items,
                shown_items=shown_items,
            ),
            f"Columns ({len(self.columns)}): "
            + (" | ".join(self.columns) if self.columns else "<none>"),
            (
                f"Rows: total={self.total_rows} matched={self.matched_items} "
                f"shown={shown_items} "
                f"truncated={max(self.matched_items - shown_items, 0)}"
            ),
            *("- " + " | ".join(row) for row in visible_rows),
        ]
        if self.total_rows == 0 and self.empty_message:
            lines.append(f"Empty: {renderer.quoted(self.empty_message)}")
        return lines, shown_items


@dataclass(frozen=True, slots=True)
class _TextDebugSectionRenderPlan(_DebugSectionRenderPlan):
    text: str
    text_matches: bool

    def render_lines(self, remaining: int) -> tuple[list[str], int]:
        renderer = RuntimeDebugInspectionRenderer
        show_text = self.text_matches and remaining > 0
        shown_items = int(show_text)
        if self.matched_items > 0 and shown_items == 0:
            return [], 0
        lines = [
            renderer._section_header(
                self.section,
                matching_items=self.matched_items,
                shown_items=shown_items,
            )
        ]
        if self.text_matches:
            compact_text = " ".join(self.text.split())
            visible_text = renderer._bounded_text(compact_text) if show_text else ""
            lines.append(
                "Text: "
                f"chars={len(compact_text)} shown={len(visible_text)} "
                f"truncated={max(len(compact_text) - len(visible_text), 0)}"
            )
            if visible_text:
                lines.append(f"- {visible_text}")
        return lines, shown_items


class _DebugSectionRenderPlanner(DebugViewSectionRenderer[_DebugSectionRenderPlan]):
    """Plan filtering, item counts, and line rendering in one pass per section."""

    def __init__(self, contains: str | None) -> None:
        self._contains = contains

    def render_table_section(
        self, section: TableDebugViewSection
    ) -> _TableDebugSectionRenderPlan:
        renderer = RuntimeDebugInspectionRenderer
        columns = tuple(renderer._bounded_cell(col) for col in section.table.columns)
        rows = tuple(
            tuple(renderer._bounded_cell(cell) for cell in row)
            for row in section.table.rows
        )
        metadata = " ".join(
            (
                renderer.text(section.kind),
                section.title,
                " ".join(columns),
                renderer.text(section.table.empty_message),
            )
        )
        meta_matches = not self._contains or (
            self._contains.casefold() in metadata.casefold()
        )
        if meta_matches:
            matching_rows = rows
        else:
            needle = self._contains.casefold()
            matching_rows = tuple(
                row for row in rows if needle in " | ".join(row).casefold()
            )
        return _TableDebugSectionRenderPlan(
            section=section,
            matches=meta_matches or bool(matching_rows),
            matched_items=len(matching_rows),
            columns=columns,
            total_rows=len(rows),
            matching_rows=matching_rows,
            empty_message=section.table.empty_message,
        )

    def render_text_section(
        self, section: TextDebugViewSection
    ) -> _TextDebugSectionRenderPlan:
        renderer = RuntimeDebugInspectionRenderer
        metadata = f"{renderer.text(section.kind)} {section.title}"
        meta_matches = not self._contains or (
            self._contains.casefold() in metadata.casefold()
        )
        text_matches = bool(
            section.text
            and (meta_matches or self._contains.casefold() in section.text.casefold())
        )
        return _TextDebugSectionRenderPlan(
            section=section,
            matches=meta_matches or text_matches,
            matched_items=int(text_matches),
            text=section.text,
            text_matches=text_matches,
        )


class RuntimeDebugInspectionRenderer(McpDevOutputRenderer):
    """Compact renderer for one renderer-independent paused-worker view."""

    output_contract = RuntimeDebugInspectionResult
    render_options_type = CatalogRenderOptions
    unavailable_summary = "Runtime debug: unavailable"
    MAX_CELL_CHARS = 160
    MAX_TEXT_CHARS = 500

    @classmethod
    def render_payload(
        cls, payload: RuntimeDebugInspectionResult, options: CatalogRenderOptions
    ) -> str:
        view_model = payload.view_model
        if view_model is None:
            return cls.unavailable_summary
        planner = _DebugSectionRenderPlanner(options.contains)
        sections = view_model.sections
        plans = tuple(section.accept_renderer(planner) for section in sections)
        matching_plans = tuple(plan for plan in plans if plan.matches)
        total_items = sum(section.item_count() for section in sections)
        matched_items = sum(plan.matched_items for plan in matching_plans)
        remaining = max(options.limit, 0)
        shown_items = 0
        shown_sections = 0
        body_lines: list[str] = []
        for plan in matching_plans:
            section_lines, section_shown_items = plan.render_lines(remaining)
            if not section_lines:
                continue
            shown_sections += 1
            shown_items += section_shown_items
            remaining -= section_shown_items
            body_lines.extend(section_lines)

        connection = payload.connection
        return "\n".join(
            (
                "Runtime debug: "
                f"session={payload.debug_session_id} "
                f"endpoint={connection.host}:{cls.text(connection.port)} "
                f"transport={cls.text(connection.transport_mode)} "
                f"persistent={connection.persistent} "
                f"title={cls.quoted(view_model.title)}",
                "Sections: "
                f"total={len(sections)} matched={len(matching_plans)} "
                f"shown={shown_sections}",
                "Items: "
                f"total={total_items} matched={matched_items} shown={shown_items} "
                f"truncated={max(matched_items - shown_items, 0)} "
                f"limit={max(options.limit, 0)}",
                *options.filter_lines(),
                *body_lines,
            )
        )

    @classmethod
    def _section_header(
        cls,
        section: DebugViewSection,
        *,
        matching_items: int,
        shown_items: int,
    ) -> str:
        return (
            "Section: "
            f"kind={cls._bounded_cell(section.kind)} "
            f"title={cls.quoted(section.title)} "
            f"items={section.item_count()} "
            f"matched={matching_items} shown={shown_items} "
            f"truncated={max(matching_items - shown_items, 0)}"
        )

    @classmethod
    def _bounded_cell(cls, value) -> str:
        text = cls.text(value)
        if len(text) <= cls.MAX_CELL_CHARS:
            return text
        return f"{text[: cls.MAX_CELL_CHARS - 3]}..."

    @classmethod
    def _bounded_text(cls, value: str) -> str:
        if len(value) <= cls.MAX_TEXT_CHARS:
            return value
        return f"{value[: cls.MAX_TEXT_CHARS - 3]}..."


class SnapshotResourceRenderer(McpDevOutputRenderer):
    """Image and resource lines shared by viewer and UI window snapshots."""

    @classmethod
    def resource_lines(cls, payload) -> tuple[str, str]:
        resource = payload.resource
        return (
            "Image: "
            f"size={cls.text(payload.width)}x{cls.text(payload.height)} "
            f"bytes={cls.text(None if resource is None else resource.size_bytes)} "
            f"mime={cls.text(None if resource is None else resource.mime_type)}",
            "Resource: "
            f"path={cls.text(None if resource is None else resource.path)} "
            f"uri={cls.text(None if resource is None else resource.uri)} "
            f"sha256={cls.text(None if resource is None else resource.sha256)}",
        )


class WindowSnapshotRenderer(SnapshotResourceRenderer):
    """Compact renderer for UI bridge window snapshot resources."""

    output_contract = UiWindowSnapshotResult
    unavailable_summary = "Window snapshot: unavailable"

    @classmethod
    def render_payload(cls, payload: UiWindowSnapshotResult, options) -> str:
        summary = payload.summary
        lines = [
            "Window snapshot: "
            f"captured={payload.captured} "
            f"window={payload.window_id} "
            f"title={cls.quoted(None if summary is None else summary.title)} "
            f"kind={cls.text(None if summary is None else summary.window_kind)} "
            f"scope={cls.text(payload.capture_scope)}",
        ]
        if summary is not None:
            lines.append(
                "Status: "
                f"visible={summary.visible} "
                f"dirty={summary.dirty} "
                f"dirty_fields={summary.dirty_field_count} "
                f"default_diff={summary.signature_diff} "
                f"default_diff_fields={summary.signature_diff_field_count} "
                f"markers={''.join(summary.semantic_markers) or '-'}"
            )
        lines.extend(cls.resource_lines(payload))
        if payload.operation_id:
            lines.append(
                f"Observation operation: {payload.operation_id} (use operation-wait)"
            )
        if summary is not None and summary.object_state_scope_id:
            lines.append(f"ObjectState: scope={summary.object_state_scope_id}")
        if summary is not None and summary.managed_action_ids:
            lines.append("Actions: " + ",".join(summary.managed_action_ids))
        return "\n".join(lines)
