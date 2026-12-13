from __future__ import annotations


from arraypipe.authoring.ui_identities import PipelineDebugSessionStateSurfaceIdentityDeclaration
from arraypipe.mcp.dev_client_render_options import McpDevOutputRenderOptions
from arraypipe.mcp.dev_client_renderers.ui_state_surfaces import UiStateSurfaceStateRenderer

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
    PipelineEditorStateSurfaceIdentityDeclaration,
)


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
