"""OpenHCS-specific managed windows extending ArrayPipe's generic window base."""

from __future__ import annotations

from arraypipe.authoring.ui_identities import DatasetListWidgetIdentity
from arraypipe.qt.windows.managed_windows import (
    DatasetManagerWindow,
    ManagedChildCleanupWindow,
    ZMQServerManagerWindow,
)
from PySide6.QtWidgets import QVBoxLayout
from pyqt_reactive.services.window_manager import WindowManager

from openhcs.agent.ui_bridge_identities import ImageBrowserWindowIdentity
from openhcs.pyqt_gui.widgets.image_browser import ImageBrowserWidget
from openhcs.pyqt_gui.widgets.image_browser_datasets import (
    NoDataset,
    OrchestratorDataset,
)
from openhcs.pyqt_gui.widgets.plate_manager import PlateManagerWidget


class PlateManagerWindow(DatasetManagerWindow):
    """Floating OpenHCS plate list rendering the main window's session."""

    manager_widget_class = PlateManagerWidget


class OpenHCSZMQServerManagerWindow(ZMQServerManagerWindow):
    """Floating ZMQ server manager with OpenHCS Napari/Fiji title."""

    window_widget_title = "ZMQ Servers (Execution + UI Bridge + Napari + Fiji)"


class ImageBrowserWindow(ManagedChildCleanupWindow):
    """Floating microscopy image browser synchronized with the plate manager."""

    def __init__(self, main_window, service_adapter):
        super().__init__(main_window)
        self.main_window = main_window
        self.service_adapter = service_adapter
        self.setWindowTitle(ImageBrowserWindowIdentity.require_title())
        self.setModal(False)
        self.resize(900, 600)

        layout = QVBoxLayout(self)
        self.widget = ImageBrowserWidget(
            NoDataset(),
            color_scheme=self.service_adapter.get_current_color_scheme(),
            zmq_config=self.main_window.runtime_context.ui_config.zmq,
            progress_config=self.main_window.runtime_context.ui_config.progress,
        )
        self.main_window.ui_config_changed.connect(
            lambda config: self.widget.set_ui_config(
                zmq_config=config.zmq,
                progress_config=config.progress,
            )
        )
        layout.addWidget(self.widget)
        self._setup_connections()

    def _setup_connections(self):
        plate_widgets = [self.main_window.embedded_widgets.require_dataset_manager()]

        plate_window = WindowManager._scoped_windows.get(
            DatasetListWidgetIdentity.require_value()
        )
        if plate_window is not None and plate_window.widget not in plate_widgets:
            plate_widgets.append(plate_window.widget)

        for plate_widget in plate_widgets:
            plate_widget.dataset_selected.connect(
                lambda _plate_path=None, plate_widget=plate_widget: (
                    self._update_orchestrator(plate_widget)
                )
            )
            self._update_orchestrator(plate_widget)

    def _update_orchestrator(self, plate_widget):
        orchestrator = plate_widget._get_current_orchestrator()
        if orchestrator:
            self.widget.set_dataset(OrchestratorDataset.scoped_to_dataset(orchestrator))
