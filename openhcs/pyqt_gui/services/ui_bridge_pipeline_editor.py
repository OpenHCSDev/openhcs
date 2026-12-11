"""PipelineEditor provider set for the PyQt UI bridge."""

from __future__ import annotations

import hashlib

from arraypipe.agent.dto.common import SCHEMA_VERSION
from formbridge.selection import AllItems, SelectionScope
from formbridge.contracts import AgentError
from formbridge.bridge.dto import (
    UiStateSurfaceDocument,
    UiStateSurfaceRequest,
    UiStateSurfaceSummary,
)
from openhcs.agent.dto.ui_bridge import UiPipelineEditorState
from arraypipe.authoring.ui_identities import PipelineEditorWidgetIdentity
from openhcs.agent.ui_bridge_identities import PipelineEditorStateSurfaceIdentityDeclaration
from python_introspect import to_jsonable
from objectstate.object_state import ObjectStateRegistry
from formbridge.bridge.contracts import (
    UiActionProviderIdentity,
    UiBridgeSnapshotProviderABC,
    UiStateSurfaceProviderABC,
    UiStateSurfaceProviderIdentity,
    state_surface_declaration_for_identity,
    state_surface_ids_for_action,
)
from formbridge.bridge.registry import UiBridgeProviderSetABC, UiBridgeRegistrationContext
from arraypipe.authoring.session.views import PipelineStepsView
from openhcs.pyqt_gui.services.ui_bridge_pipeline_debug import PipelineDebugSessionStateSurfaceProvider
from openhcs.pyqt_gui.services.ui_bridge_pipeline_debug_toolbar import PipelineDebugToolbarActionProvider
from openhcs.pyqt_gui.services.ui_bridge_session_actions import (
    SessionOperationActionProvider,
)
from openhcs.pyqt_gui.widgets.pipeline_editor import PipelineEditorWidget

PIPELINE_EDITOR_ACTIONS_TITLE = "Pipeline editor actions"
PIPELINE_EDITOR_WIDGET_ID = PipelineEditorWidgetIdentity.require_value()
PIPELINE_EDITOR_STATE_DECLARATION = state_surface_declaration_for_identity(
    PipelineEditorWidget.UI_STATE_SURFACE_DECLARATIONS,
    PipelineEditorStateSurfaceIdentityDeclaration,
)
PIPELINE_EDITOR_STATE_IDENTITY = UiStateSurfaceProviderIdentity.from_owner(
    PIPELINE_EDITOR_STATE_DECLARATION,
    widget_declaration=PipelineEditorWidget.UI_BRIDGE_WIDGET_IDENTITY,
)


class PipelineEditorStateSurfaceProvider(UiStateSurfaceProviderABC):
    """Pollable PipelineEditor state backed by shared manager widget hooks."""

    identity = PIPELINE_EDITOR_STATE_IDENTITY

    def __init__(
        self,
        manager,
        *,
        snapshot_provider: UiBridgeSnapshotProviderABC,
    ) -> None:
        self._manager = manager
        self._snapshot_provider = snapshot_provider

    def summary(self) -> UiStateSurfaceSummary:
        return UiStateSurfaceSummary(
            schema_version=SCHEMA_VERSION,
            identity=self.identity.as_surface_identity(),
            title=self.identity.title,
            widget_id=self.identity.widget_id,
            readable=True,
            supported_selection_modes=("selected", "all"),
            current_selection_count=len(self._manager.get_selected_items()),
            total_scope_count=len(self._manager.STATE_BINDING.items(self._manager)),
        )

    def read(self, request: UiStateSurfaceRequest) -> UiStateSurfaceDocument:
        selection_mode = request.resolved_selection_mode(
            AllItems
        )
        try:
            state = self._state(selection_mode=selection_mode)
        except (OSError, LookupError, RuntimeError, TypeError, ValueError) as exc:
            return self._state_error(
                request,
                (AgentError.from_exception("ui_state_surface_read_failed", exc),),
            )

        revision_token = self._revision_token(state, selection_mode=selection_mode)
        state = UiPipelineEditorState(
            schema_version=state.schema_version,
            summary=state.summary,
            object_state_token=state.object_state_token,
            current_plate_scope_id=state.current_plate_scope_id,
            pipeline_scope_id=state.pipeline_scope_id,
            steps=state.steps,
            selected_scope_ids=state.selected_scope_ids,
            current_revision_token=revision_token,
            current_snapshot=self._snapshot_provider.current_snapshot(),
            unchanged=request.base_revision_token == revision_token,
            errors=state.errors,
            warnings=state.warnings,
        )
        return self._document_from_state(state, selection_mode=selection_mode)

    def _state(self, *, selection_mode: str) -> UiPipelineEditorState:
        selected = self._manager.selected_step_scope_ids()
        view = PipelineStepsView.state_of(
            self._manager.session, self._manager.current_plate, selected
        )
        scope = SelectionScope.named(selection_mode)
        steps = tuple(step for step in view.steps if scope.keeps(step.selected))
        return UiPipelineEditorState(
            schema_version=SCHEMA_VERSION,
            summary=self.summary(),
            object_state_token=ObjectStateRegistry.get_token(),
            current_plate_scope_id=view.scope_id,
            pipeline_scope_id=view.pipeline_scope_id,
            steps=steps,
            selected_scope_ids=selected,
            current_revision_token=self._snapshot_provider.revision_token(
                self.identity.revision_key
            ),
            current_snapshot=self._snapshot_provider.current_snapshot(),
        )

    def _revision_token(
        self,
        state: UiPipelineEditorState,
        *,
        selection_mode: str,
    ) -> str:
        step_parts = tuple(
            (
                step.step_scope_id,
                step.index,
                step.name,
                step.enabled,
                step.selected,
                step.dirty,
                step.default_diff,
                step.debug_pause,
                step.function_names,
                step.function_ids,
            )
            for step in state.steps
        )
        parts = (
            self.identity.revision_key,
            str(state.object_state_token),
            self._snapshot_provider.current_branch_head_snapshot_id(),
            str(ObjectStateRegistry.get_current_snapshot_index()),
            selection_mode,
            state.current_plate_scope_id,
            state.pipeline_scope_id,
            state.selected_scope_ids,
            step_parts,
        )
        return hashlib.sha256(repr(parts).encode("utf-8")).hexdigest()

    def _state_error(
        self,
        request: UiStateSurfaceRequest,
        errors: tuple[AgentError, ...],
    ) -> UiStateSurfaceDocument:
        selection_mode = request.resolved_selection_mode(
            AllItems
        )
        state = UiPipelineEditorState(
            schema_version=SCHEMA_VERSION,
            summary=self.summary(),
            object_state_token=ObjectStateRegistry.get_token(),
            current_plate_scope_id=None,
            pipeline_scope_id=None,
            steps=(),
            selected_scope_ids=(),
            current_revision_token=self._snapshot_provider.revision_token(
                self.identity.revision_key
            ),
            current_snapshot=self._snapshot_provider.current_snapshot(),
            errors=errors,
        )
        return self._document_from_state(state, selection_mode=selection_mode)

    @staticmethod
    def _document_from_state(
        state: UiPipelineEditorState,
        *,
        selection_mode: str,
    ) -> UiStateSurfaceDocument:
        payload = to_jsonable(state)
        if not isinstance(payload, dict):
            raise TypeError(
                "PipelineEditor state payload did not serialize to an object."
            )
        return UiStateSurfaceDocument(
            schema_version=state.schema_version,
            summary=state.summary,
            payload_schema=PIPELINE_EDITOR_STATE_DECLARATION.payload_schema,
            payload=payload,
            current_revision_token=state.current_revision_token,
            current_snapshot=state.current_snapshot,
            selection_mode=selection_mode,
            selected_scope_ids=state.selected_scope_ids,
            unchanged=state.unchanged,
            warnings=state.warnings,
            errors=state.errors,
        )


class PipelineEditorBridgeProviderSet(UiBridgeProviderSetABC):
    """Register PipelineEditor surfaces with a UI bridge registry."""

    registry_key = PIPELINE_EDITOR_WIDGET_ID

    def __init__(self, manager) -> None:
        self._manager = manager

    @classmethod
    def for_main_window(cls, main_window) -> PipelineEditorBridgeProviderSet:
        return cls(main_window.pipeline_editor_widget)

    def register(self, context: UiBridgeRegistrationContext) -> None:
        context.registry.register_state_surface_provider(
            PipelineEditorStateSurfaceProvider(
                self._manager,
                snapshot_provider=context.snapshot_provider,
            )
        )
        context.registry.register_state_surface_provider(
            PipelineDebugSessionStateSurfaceProvider(
                self._manager,
                snapshot_provider=context.snapshot_provider,
            )
        )
        context.registry.register_action_provider(
            SessionOperationActionProvider(
                identity=UiActionProviderIdentity.from_widget_declaration(
                    PipelineEditorWidgetIdentity,
                    title=PIPELINE_EDITOR_ACTIONS_TITLE,
                ),
                session=self._manager.session,
                operations=PipelineStepsView.operations,
                selection=self._manager.selected_step_scope_ids,
                related_state_surface_ids=lambda action_id: state_surface_ids_for_action(
                    PipelineEditorWidget.UI_STATE_SURFACE_DECLARATIONS, action_id
                ),
            )
        )
        context.registry.register_action_provider(
            PipelineDebugToolbarActionProvider(self._manager)
        )
