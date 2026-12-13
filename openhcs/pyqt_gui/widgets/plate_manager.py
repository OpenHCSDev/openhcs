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
from arraypipe.qt.session_rendering import GuiRenderer, OperationPresenter
from arraypipe.qt.widgets.dataset_manager import ArrayPipeDatasetManagerWidget
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration
from objectstate.object_state import ObjectStateRegistry

from openhcs.pyqt_gui.windows.live_measurements_window import LiveMeasurementsWindow
from openhcs.pyqt_gui.windows.plate_viewer_window import PlateViewerWindow


class PlateManagerWidget(ArrayPipeDatasetManagerWidget):
    """OpenHCS Plate Manager adding embedded image/results viewing."""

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
    live_measurements_window_class = LiveMeasurementsWindow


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
