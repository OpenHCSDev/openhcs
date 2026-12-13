"""OpenHCS dataset manager widget specializing ArrayPipeDatasetManagerWidget."""

from __future__ import annotations

from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget
from arraypipe.authoring.session.operations.datasets import (
    ShowDatasetImages,
    ShowLiveResults,
)
from arraypipe.authoring.session.views import DatasetListView
from arraypipe.authoring.ui_identities import (
    DatasetListStateSurfaceIdentity,
    DatasetLiveMeasurementsStateSurfaceIdentity,
)
from arraypipe.execution.session_events import LiveMeasurementAvailable, LogsCleared
from arraypipe.qt.session_rendering import GuiRenderer, OperationPresenter
from arraypipe.qt.widgets.dataset_manager import ArrayPipeDatasetManagerWidget
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration
from objectstate.object_state import ObjectStateRegistry

from openhcs.pyqt_gui.windows.live_measurements_window import LiveMeasurementsWindow
from openhcs.pyqt_gui.windows.plate_viewer_window import PlateViewerWindow


class PlateManagerWidget(ArrayPipeDatasetManagerWidget):
    """OpenHCS Plate Manager adding live measurements and plate image viewing."""

    UI_STATE_SURFACE_DECLARATIONS = (
        UiOwnedStateSurfaceDeclaration(
            identity=DatasetListStateSurfaceIdentity,
            title="Plate manager state",
            payload_schema="openhcs.ui.plate_manager_state.v1",
            related_action_ids=tuple(
                operation.operation_id for operation in DatasetListView.operations
            ),
        ),
        UiOwnedStateSurfaceDeclaration(
            identity=DatasetLiveMeasurementsStateSurfaceIdentity,
            title="Live measurement results",
            payload_schema="openhcs.ui.live_measurements_state.v1",
            related_action_ids=(ShowLiveResults.operation_id,),
        ),
    )
    HELP_KNOWLEDGE_TARGET = KnowledgeBaseDocumentTarget(
        document_id="openhcs_basic_interface",
        section_id="plate-manager",
    )
    HELP_BUTTON_OBJECT_NAME = "plate_manager_help_button"

    def __init__(self, *args, **kwargs) -> None:
        self.live_measurements_window: LiveMeasurementsWindow | None = None
        super().__init__(*args, **kwargs)

    def on_live_measurement_available(self, event: LiveMeasurementAvailable) -> None:
        if self.live_measurements_window is not None:
            self.live_measurements_window.set_orchestrator(
                self.results_orchestrator(event.notification.event.subject_id)
            )
            self.live_measurements_window.refresh(select_latest=True)

    def on_logs_cleared(self, event: LogsCleared) -> None:
        super().on_logs_cleared(event)
        if self.live_measurements_window is not None:
            self.live_measurements_window.refresh()

    def show_live_results_window(self) -> None:
        """Open or refresh the live measurements window for the active orchestrator."""
        orchestrator = self.selected_results_orchestrator()
        if self.live_measurements_window is None:
            self.live_measurements_window = LiveMeasurementsWindow(
                self.session.live_measurements,
                orchestrator=orchestrator,
                color_scheme=self.color_scheme,
                zmq_config=self._ui_config.zmq,
                progress_config=self._ui_config.progress,
                parent=self,
            )
        else:
            self.live_measurements_window.set_orchestrator(orchestrator)
        window = self.live_measurements_window
        window.refresh(select_latest=True)
        window.show()
        window.raise_()
        window.activateWindow()


class ShowLiveResultsPresenter(OperationPresenter):
    operation = ShowLiveResults

    def present(self, renderer: GuiRenderer, request) -> None:
        del request
        renderer.main_window.dataset_manager_widget.show_live_results_window()


class ShowDatasetImagesPresenter(OperationPresenter):
    operation = ShowDatasetImages

    def present(self, renderer: GuiRenderer, request) -> None:
        manager = renderer.main_window.dataset_manager_widget
        for scope_id in request.scope_ids:
            PlateViewerWindow(
                orchestrator=ObjectStateRegistry.get_object(scope_id),
                zmq_config=manager._ui_config.zmq,
                progress_config=manager._ui_config.progress,
                parent=manager,
            ).show()
