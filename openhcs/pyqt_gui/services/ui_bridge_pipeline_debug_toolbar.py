from __future__ import annotations

import hashlib

from arraypipe.agent.dto.common import SCHEMA_VERSION
from arraypipe.authoring.ui_identities import PipelineDebugToolbarWidgetIdentity
from arraypipe.qt.widgets.debug_toolbar import DebugToolbarWidget
from arraypipe.qt.widgets.shared.services.debug_session_projection import (
    DebugActionRenderModel,
    DebugToolbarActionProjector,
)
from objectstate.object_state import ObjectStateRegistry

from formbridge.bridge.contracts import (
    UiActionDispatch,
    UiActionProviderABC,
    UiActionProviderIdentity,
    state_surface_ids_for_action,
)
from formbridge.bridge.dto import (
    UiActionIdentity,
    UiActionInvokeRequest,
    UiActionSummary,
)
from openhcs.agent.ui_bridge_identities import DatasetListStateSurfaceIdentity
from openhcs.pyqt_gui.widgets.pipeline_editor import PipelineEditorWidget

PIPELINE_DEBUG_TOOLBAR_ACTIONS_TITLE = "Pipeline debug toolbar actions"


PLATE_MANAGER_STATE_SURFACE_ID = (
    DatasetListStateSurfaceIdentity.require_value()
)


PIPELINE_DEBUG_TOOLBAR_WIDGET_ID = PipelineDebugToolbarWidgetIdentity.require_value()


class PipelineDebugToolbarActionProvider(UiActionProviderABC):
    """Expose declared debug-toolbar controls through the UI bridge."""

    identity = UiActionProviderIdentity.from_widget_declaration(
        PipelineDebugToolbarWidgetIdentity,
        title=PIPELINE_DEBUG_TOOLBAR_ACTIONS_TITLE,
    )

    def __init__(self, manager) -> None:
        self._manager = manager

    def action_ids(self) -> tuple[str, ...]:
        return tuple(
            declaration.action_id()
            for declaration in DebugToolbarActionProjector.declarations()
        )

    def summary(self, action_id: str) -> UiActionSummary:
        model = self._model(action_id)
        enabled, disabled_error = model.action_availability()
        return UiActionSummary(
            schema_version=SCHEMA_VERSION,
            identity=UiActionIdentity(
                widget_id=self.identity.widget_id,
                action_id=action_id,
            ),
            title=model.label,
            enabled=enabled,
            disabled_error=disabled_error,
            invocation_mode="sync",
            side_effects=model.side_effects,
            confirmation_required=model.confirmation_required,
            selection_mode="current_pipeline",
            current_selection_count=len(model.target_scope_ids),
            target_scope_ids=model.target_scope_ids,
            selection_revision_token=self._selection_revision_token(),
            related_state_surface_ids=self._related_state_surface_ids(action_id),
        )

    def dispatch(self, request: UiActionInvokeRequest) -> UiActionDispatch:
        event_sequence = self._manager.session.event_log.last_sequence
        self._model(request.action_id).declaration.invoke(self._manager.debug_workflow)
        return UiActionDispatch(event_sequence=event_sequence)

    def workflow_status_surface_ids(self) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                (
                    PLATE_MANAGER_STATE_SURFACE_ID,
                    *(
                        declaration.surface_id
                        for declaration in self._owner_surface_declarations()
                    ),
                )
            )
        )

    @staticmethod
    def _owner_surface_declarations():
        return (
            *PipelineEditorWidget.UI_STATE_SURFACE_DECLARATIONS,
            *DebugToolbarWidget.UI_STATE_SURFACE_DECLARATIONS,
        )

    @classmethod
    def _related_state_surface_ids(cls, action_id: str) -> tuple[str, ...]:
        owner_surface_ids = state_surface_ids_for_action(
            cls._owner_surface_declarations(),
            action_id,
        )
        return tuple(
            dict.fromkeys((PLATE_MANAGER_STATE_SURFACE_ID, *owner_surface_ids))
        )

    def _models(self) -> tuple[DebugActionRenderModel, ...]:
        return DebugToolbarActionProjector.render_models(
            self._manager.debug_session_context()
        )

    def _model(self, action_id: str) -> DebugActionRenderModel:
        for model in self._models():
            if model.action_id == action_id:
                return model
        raise ValueError(f"Debug toolbar action is not declared: {action_id!r}")

    def _selection_revision_token(self) -> str:
        models = self._models()
        parts = (
            self.identity.widget_id,
            tuple(
                (
                    model.action_id,
                    model.enabled,
                    (
                        model.for_model_selection_revision_token()
                    ),
                    model.target_scope_ids,
                )
                for model in models
            ),
            ObjectStateRegistry.get_token(),
        )
        return hashlib.sha256(repr(parts).encode("utf-8")).hexdigest()
