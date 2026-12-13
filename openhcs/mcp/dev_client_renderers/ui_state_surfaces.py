from __future__ import annotations

from typing import ClassVar

from arraypipe.mcp.dev_client_render_options import (
    CatalogRenderOptions,
    McpDevOutputRenderOptions,
)
from arraypipe.mcp.dev_client_rendering import McpDevOutputRenderer
from python_introspect import dataclass_from_mapping

from formbridge.bridge.dto import (
    UiLiveOverviewSection,
    UiLiveOverviewState,
    UiStateSurfaceCatalog,
    UiStateSurfaceDocument,
    UiStateSurfaceEnvelope,
    UiStateSurfaceSummary,
)
from formbridge.bridge.identities import (
    UiLiveOverviewStateSurfaceIdentityDeclaration,
    UiStateSurfaceIdentityDeclarationBase,
)
from arraypipe.agent.dto.session import DatasetRowState, PipelineStepState
from openhcs.agent.dto.ui_bridge import (
    UiDebugActionState,
    UiDebugRuntimeFrameState,
    UiPipelineDebugSessionState,
    UiPipelineEditorState,
    UiPlateManagerState,
)
from openhcs.agent.ui_bridge_identities import (
    DatasetListStateSurfaceIdentity,
    PipelineDebugSessionStateSurfaceIdentityDeclaration,
    PipelineEditorStateSurfaceIdentityDeclaration,
)


class UiStateSurfaceCatalogRenderer(McpDevOutputRenderer):
    """Compact renderer for UI state-surface catalogs."""

    output_contract = UiStateSurfaceCatalog
    render_options_type = CatalogRenderOptions

    @classmethod
    def render_payload(
        cls, payload: UiStateSurfaceCatalog, options: CatalogRenderOptions
    ) -> str:
        surfaces, visible = options.select(payload.surfaces, cls._surface_line)
        lines = [
            f"State surfaces: count={len(payload.surfaces)} matched={len(surfaces)} "
            f"shown={len(visible)}",
            *options.filter_lines(),
        ]
        if visible:
            lines.append("Surfaces:")
            lines.extend(cls._surface_line(surface) for surface in visible)
        if len(visible) < len(surfaces):
            lines.append(f"...<truncated {len(surfaces) - len(visible)} surfaces>")
        return "\n".join(lines)

    @classmethod
    def _surface_line(cls, surface: UiStateSurfaceSummary) -> str:
        return (
            f"- {surface.surface_id}: widget={surface.widget_id} "
            f"readable={surface.readable} "
            f"selection={surface.current_selection_count}/{surface.total_scope_count} "
            f"modes={cls.sequence_text(surface.supported_selection_modes)} "
            f"title={cls.quoted(surface.title)}"
        )


class UiStateSurfaceStateRenderer(McpDevOutputRenderer):
    """Presentation of one state surface's declared state record.

    A member declares the surface identity it presents and, as its
    ``output_contract``, the state DTO that surface's document carries.
    """

    surface_identity: ClassVar[type[UiStateSurfaceIdentityDeclarationBase]]

    @classmethod
    def for_surface_id(cls, surface_id: str) -> type[UiStateSurfaceStateRenderer] | None:
        return next(
            (
                renderer
                for renderer in McpDevOutputRenderer.__registry__.values()
                if issubclass(renderer, cls)
                and renderer.surface_identity.value == surface_id
            ),
            None,
        )

    @classmethod
    def state_from_document(cls, document: UiStateSurfaceDocument):
        return dataclass_from_mapping(cls.output_contract, document.payload)

    @classmethod
    def revision_lines(cls, state: UiStateSurfaceEnvelope) -> tuple[str, ...]:
        lines = [f"Revision: {cls.text(state.current_revision_token)}"]
        lines.extend(
            cls.optional_lines(
                state.current_snapshot,
                lambda snapshot: (
                    f"Snapshot: {snapshot.index} {cls.quoted(snapshot.label)}",
                ),
            )
        )
        return tuple(lines)


class UiStateSurfaceRenderer(McpDevOutputRenderer):
    """State-surface documents, presented by the surface's state renderer."""

    output_contract = UiStateSurfaceDocument

    @classmethod
    def render_payload(
        cls, payload: UiStateSurfaceDocument, options: McpDevOutputRenderOptions
    ) -> str:
        summary = payload.summary
        state_renderer = UiStateSurfaceStateRenderer.for_surface_id(summary.surface_id)
        if state_renderer is not None:
            return state_renderer.render_payload(
                state_renderer.state_from_document(payload), options
            )
        lines = [
            f"Surface: {summary.surface_id}",
            f"Title: {summary.title}",
            f"Readable: {summary.readable}",
            f"Selection: {cls.text(payload.selection_mode)}",
            f"Revision: {cls.text(payload.current_revision_token)}",
        ]
        if not summary.readable:
            lines.append("Next: state-surfaces")
        return "\n".join(lines)


class UiLiveOverviewStateSurfaceRenderer(UiStateSurfaceStateRenderer):
    """Compact renderer for the live UI overview surface."""

    surface_identity = UiLiveOverviewStateSurfaceIdentityDeclaration
    output_contract = UiLiveOverviewState

    @classmethod
    def render_payload(
        cls, payload: UiLiveOverviewState, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"UI live overview: sections={len(payload.sections)}",
            f"Revision: {cls.text(payload.current_revision_token)}",
        ]
        for section in payload.sections:
            lines.extend(cls._section_lines(section))
        return "\n".join(lines)

    @classmethod
    def _section_lines(cls, section: UiLiveOverviewSection) -> list[str]:
        metric_text = " ".join(
            f"{metric.label}={metric.value}" for metric in section.metrics
        )
        lines = [f"{section.title}: {section.summary} {metric_text}".rstrip()]
        for item in section.items:
            parts = [f"severity={item.severity}"]
            for label, value in (
                ("status", item.status),
                ("detail", item.detail),
                ("surface", item.source_surface_id),
                ("window", item.source_window_id),
            ):
                parts.extend(cls.optional_lines(value, lambda text: (f"{label}={text}",)))
            lines.append(f"- {item.label}: " + " ".join(parts))
        return lines


class PlateManagerStateSurfaceRenderer(UiStateSurfaceStateRenderer):
    """Compact renderer for PlateManager state-surface rows."""

    surface_identity = DatasetListStateSurfaceIdentity
    output_contract = UiPlateManagerState

    @classmethod
    def render_payload(
        cls, payload: UiPlateManagerState, options: McpDevOutputRenderOptions
    ) -> str:
        lines = [
            f"Plate manager: rows={len(payload.rows)} "
            f"selected={payload.summary.current_selection_count} "
            f"manager={payload.manager_execution_state}",
            *cls.revision_lines(payload),
        ]
        if payload.rows:
            lines.append("Rows:")
            lines.extend(cls.row_lines(payload.rows))
        return "\n".join(lines)

    @classmethod
    def row_lines(cls, rows: tuple[DatasetRowState, ...]) -> list[str]:
        """The one presentation of a plate-manager row, shared by workflow waits."""
        lines: list[str] = []
        for row in rows:
            parts = [
                f"state={cls.text(row.orchestrator_state)}",
                f"status={cls.text(row.status_prefix or None)}",
                f"init={row.initialized}",
                f"compiled={row.compiled}",
                f"active={row.execution_active}",
                f"terminal={cls.text(row.terminal_status)}",
                f"selected={row.selected}",
            ]
            for label, value in (
                ("root", row.root),
                ("output", row.output_root),
                ("source", row.source_root),
            ):
                parts.extend(cls.optional_lines(value, lambda text: (f"{label}={text}",)))
            lines.append(f"- {row.name}: " + ", ".join(parts))
        return lines


class PipelineEditorStateSurfaceRenderer(UiStateSurfaceStateRenderer):
    """Compact renderer for PipelineEditor state-surface step rows."""

    surface_identity = PipelineEditorStateSurfaceIdentityDeclaration
    output_contract = UiPipelineEditorState

    @classmethod
    def render_payload(
        cls, payload: UiPipelineEditorState, options: McpDevOutputRenderOptions
    ) -> str:
        summary = payload.summary
        lines = [
            f"Pipeline editor: steps={len(payload.steps)} "
            f"selected={summary.current_selection_count}/{summary.total_scope_count} "
            f"plate={cls.text(payload.current_plate_scope_id)} "
            f"pipeline={cls.text(payload.pipeline_scope_id)}",
            *cls.revision_lines(payload),
        ]
        if payload.selected_scope_ids:
            lines.append(
                f"Selected scopes: {cls.sequence_text(payload.selected_scope_ids)}"
            )
        if payload.steps:
            lines.append("Steps:")
            lines.extend(cls._step_line(step) for step in payload.steps)
        return "\n".join(lines)

    @classmethod
    def _step_line(cls, step: PipelineStepState) -> str:
        parts = [
            f"enabled={step.enabled}",
            f"selected={step.selected}",
            f"funcs={cls.sequence_text(step.function_names)}",
        ]
        if step.function_ids:
            parts.append(f"ids={','.join(step.function_ids)}")
        if step.debug_pause:
            parts.append("debug_pause=True")
        parts.extend(
            cls.optional_lines(step.step_scope_id, lambda scope: (f"scope={scope}",))
        )
        markers = ("*" if step.dirty else "") + ("_" if step.default_diff else "")
        marker_text = f"[{markers}] " if markers else ""
        return f"- {step.index}. {marker_text}{step.name}: " + ", ".join(parts)


class PipelineDebugSessionStateSurfaceRenderer(UiStateSurfaceStateRenderer):
    """Compact renderer for PipelineEditor debug-session state."""

    surface_identity = PipelineDebugSessionStateSurfaceIdentityDeclaration
    output_contract = UiPipelineDebugSessionState

    @classmethod
    def render_payload(
        cls, payload: UiPipelineDebugSessionState, options: McpDevOutputRenderOptions
    ) -> str:
        text = cls.text
        lines = [
            f"Pipeline debug: phase={payload.phase} "
            f"plate={text(payload.current_plate_scope_id)} "
            f"pipeline={text(payload.pipeline_scope_id)} "
            f"manager={payload.manager_execution_state}",
            f"Target: initialized={payload.initialized} compiled={payload.compiled} "
            f"terminal={text(payload.terminal_status)}",
            f"Session: id={text(payload.active_session_id)} "
            f"execution={text(payload.execution_id)} axis={text(payload.axis_id)} "
            f"source_group={text(payload.selected_source_group)}",
            f"Revision: {text(payload.current_revision_token)}",
        ]
        lines.extend(
            cls.optional_lines(
                payload.cursor,
                lambda cursor: (
                    f"Cursor: step={cursor.step_index} "
                    f"scope={text(cursor.step_scope_id)} group={text(cursor.group_key)} "
                    f"invocation={text(cursor.invocation_key)} dirty={cursor.dirty}",
                ),
            )
        )
        lines.extend(
            cls.optional_lines(
                payload.current_frame,
                lambda frame: (cls._frame_line("Current frame", frame),),
            )
        )
        if payload.last_frame != payload.current_frame:
            lines.extend(
                cls.optional_lines(
                    payload.last_frame,
                    lambda frame: (cls._frame_line("Last frame", frame),),
                )
            )
        if payload.actions:
            lines.append("Actions:")
            lines.extend(cls._action_line(action) for action in payload.actions)
        return "\n".join(lines)

    @classmethod
    def _frame_line(cls, label: str, frame: UiDebugRuntimeFrameState) -> str:
        return (
            f"{label}: event={frame.event_type} step={frame.step_name} "
            f"callable={cls.text(frame.callable_name)} "
            f"axis={frame.progress_identity.axis_id} "
            f"snapshot={cls.text(frame.snapshot_id)} "
            f"invocation={cls.text(frame.cursor.invocation_key)}"
        )

    @classmethod
    def _action_line(cls, action: UiDebugActionState) -> str:
        disabled = (
            action.for_action_action_line()
        )
        return (
            f"- {action.action_id}: enabled={action.enabled} "
            f"placement={action.placement} title={cls.quoted(action.label)}{disabled}"
        )
