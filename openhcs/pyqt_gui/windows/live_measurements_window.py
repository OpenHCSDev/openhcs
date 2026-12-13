"""OpenHCS live measurements window adding the embedded image/results browser tab."""

from __future__ import annotations

from arraypipe.qt.windows.live_measurements_window import (
    ArrayPipeLiveMeasurementsWindow,
)
from objectstate import ScopeKey
from PySide6.QtWidgets import QWidget

from openhcs.pyqt_gui.widgets.image_browser import ImageBrowserWidget
from openhcs.pyqt_gui.widgets.image_browser_datasets import OrchestratorDataset


class LiveMeasurementsWindow(ArrayPipeLiveMeasurementsWindow):
    """Live measurement table window with OpenHCS Images / Viewers tab."""

    def _init_artifact_viewer_state(self) -> None:
        self._image_browser: ImageBrowserWidget | None = None
        self._image_browser_placeholder: QWidget | None = None
        self._image_browser_tab_index: int | None = None

    def _supports_artifact_viewer(self) -> bool:
        return True

    def _show_selected_artifact(self) -> None:
        entry = self._selected_entry()
        if entry is None:
            return
        self._ensure_image_browser()
        if self._image_browser is None:
            return
        self.tabs.setCurrentWidget(self._image_browser)
        self._image_browser.focus_file_by_path(entry.preview.address.location.path)

    def _activate_tab(self, index: int) -> None:
        if index == self._image_browser_tab_index:
            self._ensure_image_browser()

    def _reset_artifact_viewer_tab(self) -> None:
        self._dispose_artifact_viewer_tab()
        if self._orchestrator is None:
            return
        self._image_browser_placeholder = QWidget(self)
        self._image_browser_placeholder.setObjectName("LiveResultsImageBrowserPending")
        self._image_browser_tab_index = self.tabs.addTab(
            self._image_browser_placeholder,
            "Images / Viewers",
        )

    def _dispose_artifact_viewer_tab(self) -> None:
        if self._image_browser_tab_index is not None:
            tab_widget = self.tabs.widget(self._image_browser_tab_index)
            image_browser = self._image_browser
            self.tabs.removeTab(self._image_browser_tab_index)
            self._image_browser_tab_index = None
            self._image_browser = None
            self._image_browser_placeholder = None
            if image_browser is not None:
                image_browser.cleanup()
            if tab_widget is not None:
                tab_widget.deleteLater()

    def _ensure_image_browser(self) -> None:
        if self._image_browser is not None:
            return
        if self._orchestrator is None or self._image_browser_tab_index is None:
            return

        image_browser = ImageBrowserWidget(
            OrchestratorDataset(
                self._orchestrator,
                scope_parent=ScopeKey(str(self._orchestrator.dataset_root)).child(
                    self.STATE_SCOPE_SEGMENT
                ),
            ),
            color_scheme=self.color_scheme,
            zmq_config=self._zmq_config,
            progress_config=self._progress_config,
            parent=self,
        )
        tab_index = self._image_browser_tab_index
        self.tabs.removeTab(tab_index)
        self.tabs.insertTab(
            tab_index,
            image_browser,
            "Images / Viewers",
        )
        self._image_browser = image_browser
        self._image_browser_placeholder = None
        self.tabs.setCurrentIndex(tab_index)
        self._render_selected_entry()
