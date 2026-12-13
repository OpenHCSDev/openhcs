"""OpenHCS dataset manager widget specializing ArrayPipeDatasetManagerWidget."""

from __future__ import annotations

from arraypipe.agent.dto.knowledge import KnowledgeBaseDocumentTarget
from arraypipe.authoring.session.operations.datasets import ShowLiveResults
from arraypipe.authoring.session.views import DatasetListView
from arraypipe.authoring.ui_identities import (
    DatasetListStateSurfaceIdentity,
    DatasetLiveMeasurementsStateSurfaceIdentity,
)
from arraypipe.qt.widgets.dataset_manager import ArrayPipeDatasetManagerWidget
from formbridge.bridge.contracts import UiOwnedStateSurfaceDeclaration

from openhcs.pyqt_gui.windows.plate_viewer_window import PlateViewerWindow


class PlateManagerWidget(ArrayPipeDatasetManagerWidget):
    """OpenHCS Plate Manager specializing DatasetManagerWidget with PlateViewerWindow."""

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
    dataset_viewer_window_class = PlateViewerWindow
