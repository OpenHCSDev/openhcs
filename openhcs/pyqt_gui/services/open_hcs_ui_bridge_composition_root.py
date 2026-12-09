"""Composition root for the OpenHCS GUI's UI bridge."""

from __future__ import annotations

from dataclasses import dataclass

from formbridge.bridge.in_process import (
    UiBridgeOperationTracker,
    UiObjectStateSnapshotProvider,
)
from formbridge.bridge.registry import (
    CompositeUiBridgeProviderSet,
    UiBridgeProviderSetABC,
    UiBridgeRegistrationContext,
    UiBridgeSurfaceRegistry,
)
from openhcs.authoring.session.session import Session
from openhcs.pyqt_gui.services.ui_agent_bridge import OpenHCSUiAgentBridgeService
import openhcs.pyqt_gui.services.ui_bridge_live_overview  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_pipeline_editor
import openhcs.pyqt_gui.services.ui_bridge_pipeline_debug
import openhcs.pyqt_gui.services.ui_bridge_pipeline_debug_toolbar  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_plate_manager
import openhcs.pyqt_gui.services.ui_bridge_plate_orchestrator_document
import openhcs.pyqt_gui.services.ui_bridge_live_measurements  # noqa: F401  (provider set)
import openhcs.pyqt_gui.services.ui_bridge_windows  # noqa: F401  (provider set)
import pyqt_reactive.bridge.object_state_documents  # noqa: F401  (provider set)


@dataclass(frozen=True, slots=True)
class OpenHCSUiBridgeCompositionRoot:
    """Build a UI bridge service from registered provider sets."""

    provider_set: UiBridgeProviderSetABC
    session: Session

    @classmethod
    def for_main_window(cls, main_window) -> OpenHCSUiBridgeCompositionRoot:
        return cls(
            CompositeUiBridgeProviderSet(
                tuple(
                    provider_set_type.for_main_window(main_window)
                    for provider_set_type in UiBridgeProviderSetABC.__registry__.values()
                    if provider_set_type.compose_for_main_window
                )
            ),
            main_window.session,
        )

    def build_service(self) -> OpenHCSUiAgentBridgeService:
        snapshot_provider = UiObjectStateSnapshotProvider(
            before_restore=self.session.require_definition_mutation_allowed,
        )
        operation_tracker = UiBridgeOperationTracker()
        registry = UiBridgeSurfaceRegistry()
        registry.register_live_overview_contributor(operation_tracker)
        self.provider_set.register(
            UiBridgeRegistrationContext(
                registry=registry,
                snapshot_provider=snapshot_provider,
            )
        )
        return OpenHCSUiAgentBridgeService(
            registry=registry,
            snapshot_provider=snapshot_provider,
            operation_tracker=operation_tracker,
            object_state_mutation_authorizer=(
                self.session.require_definition_mutation_allowed_for_object_scope
            ),
            session=self.session,
        )
