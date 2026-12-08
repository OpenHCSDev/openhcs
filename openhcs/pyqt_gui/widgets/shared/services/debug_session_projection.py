"""PyQt adapters for core debugger session projections."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from openhcs.agent.dto.ui_bridge import ActionIdLabelMixin
from openhcs.core.debug.debug_session_projection import (
    DebugSessionPhase,
    DebugSessionProjectionContext,
)
from openhcs.pyqt_gui.widgets.shared.services.pipeline_debug_actions import (
    DebugActionDisabledReason,
    DebugToolbarPlacement,
    PipelineDebugActionDeclarationBase,
)


@dataclass(frozen=True, slots=True, kw_only=True)
class DebugActionRenderModel(ActionIdLabelMixin):
    """Projected render and invocation model for one declared debug action."""

    declaration: type[PipelineDebugActionDeclarationBase]
    tooltip: str
    placement: type[DebugToolbarPlacement]
    disabled_reason: DebugActionDisabledReason | None
    phase: type[DebugSessionPhase]
    target_scope_ids: tuple[str, ...]

    def for_model_action_state(self):
        """Handle model presence for PipelineDebugSessionStateSurfaceProvider._action_state."""
        return None if self.disabled_reason is None else self.disabled_reason.as_agent_error()

    def action_availability(self) -> tuple[bool, Any]:
        """Return ``(enabled, disabled_error)`` from the declared disabled reason."""
        if self.disabled_reason is None:
            return (True, None)
        return (False, self.disabled_reason.as_agent_error())

    def for_model_selection_revision_token(self):
        """Handle model presence for PipelineDebugToolbarActionProvider._selection_revision_token."""
        return None if self.disabled_reason is None else self.disabled_reason.code


class DebugToolbarActionProjector:
    """Project declared debug actions for the current PipelineEditor context."""

    @classmethod
    def declarations(cls) -> tuple[type[PipelineDebugActionDeclarationBase], ...]:
        return PipelineDebugActionDeclarationBase.toolbar_actions()

    @classmethod
    def render_models(
        cls,
        context: DebugSessionProjectionContext,
    ) -> tuple[DebugActionRenderModel, ...]:
        return tuple(
            cls.render_model(declaration, context) for declaration in cls.declarations()
        )

    @classmethod
    def render_model(
        cls,
        declaration: type[PipelineDebugActionDeclarationBase],
        context: DebugSessionProjectionContext,
    ) -> DebugActionRenderModel:
        phase = context.phase
        disabled_reason = cls.disabled_reason(declaration, context)
        return DebugActionRenderModel(
            declaration=declaration,
            action_id=declaration.action_id(),
            label=declaration.label_for(context),
            tooltip=declaration.tooltip_for(context),
            placement=declaration.toolbar_placement,
            enabled=disabled_reason is None,
            disabled_reason=disabled_reason,
            phase=phase,
            side_effects=declaration.side_effects,
            confirmation_required=declaration.confirmation_required,
            requires_active_debug_session=declaration.requires_active_debug_session,
            target_scope_ids=cls.target_scope_ids(context),
        )

    @classmethod
    def target_scope_ids(
        cls, context: DebugSessionProjectionContext
    ) -> tuple[str, ...]:
        scope_id = context.target_scope_id()
        return () if scope_id is None else (scope_id,)

    @classmethod
    def disabled_reason(
        cls,
        declaration: type[PipelineDebugActionDeclarationBase],
        context: DebugSessionProjectionContext,
    ) -> DebugActionDisabledReason | None:
        target_reason = context.target_disabled_reason(
            missing_target=lambda: DebugActionDisabledReason(
                code="debug_target_required",
                message="Debug controls require a selected plate.",
                hint=(
                    "Use datasets.state to select a plate, initialize it, compile it, "
                    "then read pipeline_debug_toolbar.session."
                ),
            ),
            uninitialized=lambda: DebugActionDisabledReason(
                code="debug_initialization_required",
                message="Debug controls require an initialized selected plate.",
                hint=(
                    "Run the selected-plate init workflow before invoking debug controls."
                ),
            ),
            uncompiled=lambda: DebugActionDisabledReason(
                code="debug_compile_required",
                message="Debug controls require a compiled selected plate.",
                hint=(
                    "Run the selected-plate compile workflow before invoking debug controls."
                ),
            ),
        )
        if target_reason is not None:
            return target_reason
        if cls.execution_pending_without_session(context):
            return declaration.answer_enabled_during_pending_execution()
        override = declaration.availability_override(context)
        if override is not None:
            return override
        return declaration.answer_requires_active_or_pending_execution(context)

    @classmethod
    def execution_pending_without_session(
        cls,
        context: DebugSessionProjectionContext,
    ) -> bool:
        return context.phase.handle_execution_pending_without_session()


@dataclass(frozen=True, slots=True)
class DebugSessionPanelText:
    """Human-readable debugger session header derived from typed context."""

    title: str
    detail: str

    @classmethod
    def from_context(
        cls, context: DebugSessionProjectionContext
    ) -> DebugSessionPanelText:
        phase_declaration = context.phase
        cursor = None
        command_type = None
        active_session = context.active_session
        if active_session is not None:
            cursor = active_session.cursor
            command_type = active_session.command_type
        else:
            command_type, cursor = context.for_context_from_context_3(command_type, cursor)

        command_text = "" if command_type is None else f" / {command_type.name}"
        if cursor is None:
            return cls(
                title=phase_declaration.title,
                detail=f"{phase_declaration.detail}{command_text}",
            )
        step_text = (
            cursor.for_cursor_from_context()
        )
        detail = " / ".join(
            part
            for part in (
                step_text,
                cursor.group_key,
                cursor.invocation_key,
            )
            if part
        )
        return cls(title=phase_declaration.title, detail=f"{detail}{command_text}")


__all__ = (
    "DebugActionDisabledReason",
    "DebugActionRenderModel",
    "DebugSessionPanelText",
    "DebugToolbarActionProjector",
)
