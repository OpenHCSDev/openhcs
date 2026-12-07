"""Live measurement table window for running OpenHCS executions."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass

from objectstate import ScopeKey
from typing import Any

from PySide6.QtCore import Qt
from PySide6.QtWidgets import (
    QDialog,
    QFrame,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QListWidget,
    QListWidgetItem,
    QPushButton,
    QSplitter,
    QTableWidget,
    QTableWidgetItem,
    QTabWidget,
    QVBoxLayout,
    QWidget,
)
from pyqt_reactive.theming import ColorScheme

from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.authoring.session.live_measurements import (
    LiveMeasurementTable,
    LiveMeasurementTableEntry,
    SequenceIdPresence,
)
from openhcs.pyqt_gui.config import ProgressUIConfig
from openhcs.pyqt_gui.widgets.image_browser import (
    ImageBrowserWidget,
    OrchestratorDataset,
)
from openhcs.runtime.zmq.zmq_config import OpenHCSZMQConfig


class LiveMeasurementsWindow(QDialog):
    """Read-only window showing live measurement previews."""

    STATE_SCOPE_SEGMENT = "live_measurements"

    def __init__(
        self,
        model: LiveMeasurementTable,
        *,
        orchestrator: object | None = None,
        color_scheme: ColorScheme | None = None,
        zmq_config: OpenHCSZMQConfig,
        progress_config: ProgressUIConfig | None = None,
        parent: QWidget | None = None,
    ) -> None:
        super().__init__(parent)
        self._model = model
        self._orchestrator = orchestrator
        self._zmq_config = zmq_config
        self._progress_config = (
            ProgressUIConfig() if progress_config is None else progress_config
        )
        self.color_scheme = color_scheme or ColorScheme()
        self._image_browser = None
        self._image_browser_placeholder: QWidget | None = None
        self._image_browser_tab_index: int | None = None
        self.setWindowTitle("Live Results")
        self.setModal(False)
        self.resize(1200, 700)
        self._apply_theme()

        layout = QVBoxLayout(self)
        layout.setContentsMargins(6, 6, 6, 6)
        layout.setSpacing(0)
        self.tabs = QTabWidget(self)
        self.tabs.setObjectName("LiveResultsTabs")
        self.tabs.tabBar().setObjectName("LiveResultsTabBar")
        self.tabs.setDocumentMode(True)
        self.tabs.currentChanged.connect(self._activate_tab)
        layout.addWidget(self.tabs, 1)

        measurements_tab = QWidget(self)
        measurements_tab.setObjectName("LiveResultsMeasurementsTab")
        measurements_layout = QVBoxLayout(measurements_tab)
        measurements_layout.setContentsMargins(0, 0, 0, 0)
        measurements_layout.setSpacing(6)
        header = QHBoxLayout()
        header.setContentsMargins(0, 4, 0, 0)
        header.setSpacing(6)

        self.view_artifact_button = QPushButton("Show Artifact", self)
        self.view_artifact_button.clicked.connect(self._show_selected_artifact)
        self.view_artifact_button.setStyleSheet(
            self.color_scheme.styles.generate_button_style()
        )
        header.addStretch(1)
        header.addWidget(self.view_artifact_button)

        self.clear_button = QPushButton("Clear", self)
        self.clear_button.clicked.connect(self._clear)
        self.clear_button.setStyleSheet(
            self.color_scheme.styles.generate_button_style()
        )
        header.addWidget(self.clear_button)

        close_button = QPushButton("Close", self)
        close_button.clicked.connect(self.close)
        close_button.setStyleSheet(self.color_scheme.styles.generate_button_style())
        header.addWidget(close_button)
        measurements_layout.addLayout(header)

        measurement_splitter = QSplitter(Qt.Orientation.Horizontal, self)
        measurement_splitter.setObjectName("LiveResultsSplitter")
        measurement_splitter.setChildrenCollapsible(False)

        nav_panel = QWidget(self)
        nav_panel.setObjectName("LiveResultsNavPanel")
        nav_layout = QVBoxLayout(nav_panel)
        nav_layout.setContentsMargins(8, 8, 8, 8)
        nav_layout.setSpacing(6)
        nav_label = QLabel("Measurement snapshots", self)
        nav_label.setStyleSheet(
            f"color: {self.color_scheme.to_hex(self.color_scheme.text_secondary)};"
        )
        nav_layout.addWidget(nav_label)

        self.entry_list = QListWidget(self)
        self.entry_list.setObjectName("LiveResultsEntryList")
        self.entry_list.setFrameShape(QFrame.Shape.NoFrame)
        self.entry_list.setAlternatingRowColors(True)
        self.entry_list.currentRowChanged.connect(self._render_selected_entry)
        nav_layout.addWidget(self.entry_list, 1)
        measurement_splitter.addWidget(nav_panel)

        table_panel = QWidget(self)
        table_panel.setObjectName("LiveResultsTablePanel")
        table_layout = QVBoxLayout(table_panel)
        table_layout.setContentsMargins(8, 8, 8, 8)
        table_layout.setSpacing(6)

        self.status_label = QLabel("No live measurements yet", self)
        self.status_label.setTextInteractionFlags(
            Qt.TextInteractionFlag.TextSelectableByMouse
        )
        self.status_label.setStyleSheet(
            f"color: {self.color_scheme.to_hex(self.color_scheme.text_secondary)};"
        )
        table_layout.addWidget(self.status_label)

        self.table = QTableWidget(0, 0, self)
        self.table.setObjectName("LiveResultsTable")
        self.table.setFrameShape(QFrame.Shape.NoFrame)
        self.table.setEditTriggers(QTableWidget.EditTrigger.NoEditTriggers)
        self.table.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
        self.table.horizontalHeader().setSectionResizeMode(
            QHeaderView.ResizeMode.ResizeToContents
        )
        self.table.horizontalHeader().setStretchLastSection(True)
        table_layout.addWidget(self.table, 1)
        measurement_splitter.addWidget(table_panel)
        measurement_splitter.setSizes([320, 880])

        measurements_layout.addWidget(measurement_splitter, 1)
        self.tabs.addTab(measurements_tab, "Measurements")

        self._reset_image_browser_tab()

        self.refresh(select_latest=True)

    def set_orchestrator(self, orchestrator: object | None) -> None:
        """Set the plate context used by the embedded image/results viewer."""
        if orchestrator is self._orchestrator:
            return
        self._orchestrator = orchestrator
        self._reset_image_browser_tab()

    def refresh(self, *, select_latest: bool = False) -> None:
        entries = self._model.semantic_entries()
        selected_sequence_id = (
            self._model.latest_sequence_id()
            if select_latest
            else self._selected_sequence_id()
        )
        self.entry_list.blockSignals(True)
        self.entry_list.clear()
        for entry in entries:
            item = QListWidgetItem(_navigation_label(entry))
            item.setToolTip(entry.label)
            item.setData(Qt.ItemDataRole.UserRole, entry.sequence_id)
            self.entry_list.addItem(item)
        selected_row = _row_for_sequence_id(self.entry_list, SequenceIdPresence2.from_optional(selected_sequence_id))
        if selected_row is None and entries:
            selected_row = _row_for_sequence_id(
                self.entry_list,
                SequenceIdPresence2.from_optional(self._model.latest_sequence_id()),
            )
        if selected_row is not None:
            self.entry_list.setCurrentRow(selected_row)
        self.entry_list.blockSignals(False)
        self._render_selected_entry()

    def _clear(self) -> None:
        self._model.clear()
        self.refresh()

    def _render_selected_entry(self, *_args: object) -> None:
        entry = self._selected_entry()
        if entry is None:
            self.status_label.setText("No live measurements yet")
            self.table.setRowCount(0)
            self.table.setColumnCount(0)
            self.view_artifact_button.setEnabled(False)
            return

        preview = entry.preview
        self.view_artifact_button.setEnabled(
            self._orchestrator is not None and bool(preview.address.location.path)
        )
        status_parts = [
            f"{preview.row_count} row(s)",
            f"{len(preview.columns)} column(s)",
            f"axis {preview.address.key.scope.axis_id}",
            f"backend {preview.address.location.backend}",
        ]
        if preview.truncated_rows:
            status_parts.append("rows truncated")
        if preview.truncated_columns:
            status_parts.append("columns truncated")
        if entry.truncated_preview_group:
            status_parts.append("additional tables omitted from event")
        self.status_label.setText(" | ".join(status_parts))

        self.table.setColumnCount(len(preview.columns))
        self.table.setRowCount(len(preview.rows))
        self.table.setHorizontalHeaderLabels(preview.columns)
        for row_index, row in enumerate(preview.rows):
            for column_index, column in enumerate(preview.columns):
                item = QTableWidgetItem(_cell_text(row.get(column)))
                item.setFlags(item.flags() & ~Qt.ItemFlag.ItemIsEditable)
                self.table.setItem(row_index, column_index, item)
        self.table.resizeRowsToContents()
        self.table.resizeColumnsToContents()

    def _selected_sequence_id(self) -> int | None:
        item = self.entry_list.currentItem()
        if item is None:
            return None
        value = item.data(Qt.ItemDataRole.UserRole)
        return value if isinstance(value, int) else None

    def _selected_entry(self) -> LiveMeasurementTableEntry | None:
        return self._model.entry_by_sequence_id(SequenceIdPresence.from_optional(self._selected_sequence_id()))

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

    def _reset_image_browser_tab(self) -> None:
        self._dispose_image_browser_tab()

        if self._orchestrator is None:
            return

        self._image_browser_placeholder = QWidget(self)
        self._image_browser_placeholder.setObjectName("LiveResultsImageBrowserPending")
        self._image_browser_tab_index = self.tabs.addTab(
            self._image_browser_placeholder,
            "Images / Viewers",
        )

    def _dispose_image_browser_tab(self) -> None:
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

    def closeEvent(self, event) -> None:
        self._dispose_image_browser_tab()
        super().closeEvent(event)

    def _apply_theme(self) -> None:
        cs = self.color_scheme
        self.setStyleSheet(
            self.color_scheme.styles.generate_dialog_style()
            + self.color_scheme.styles.generate_list_widget_style()
            + self.color_scheme.styles.generate_table_widget_style()
            + self.color_scheme.styles.generate_button_style()
            + f"""
            QTabWidget#LiveResultsTabs::pane {{
                border: none;
                background-color: {cs.to_hex(cs.window_bg)};
                margin: 0;
                padding: 0;
            }}
            QTabBar#LiveResultsTabBar::tab {{
                background-color: {cs.to_hex(cs.button_normal_bg)};
                color: {cs.to_hex(cs.text_secondary)};
                border: none;
                border-top-left-radius: 3px;
                border-top-right-radius: 3px;
                padding: 8px 16px;
                margin-right: 2px;
            }}
            QTabBar#LiveResultsTabBar::tab:selected {{
                background-color: {cs.to_hex(cs.panel_bg)};
                color: {cs.to_hex(cs.text_primary)};
                font-weight: bold;
                border-bottom: 2px solid {cs.to_hex(cs.text_accent)};
            }}
            QTabBar#LiveResultsTabBar::tab:hover {{
                background-color: {cs.to_hex(cs.button_hover_bg)};
            }}
            QWidget#LiveResultsMeasurementsTab {{
                background-color: {cs.to_hex(cs.window_bg)};
            }}
            QWidget#LiveResultsNavPanel,
            QWidget#LiveResultsTablePanel {{
                background-color: {cs.to_hex(cs.panel_bg)};
                border: none;
                border-radius: 3px;
            }}
            QSplitter#LiveResultsSplitter::handle {{
                background-color: {cs.to_hex(cs.border_color)};
            }}
            QSplitter#LiveResultsSplitter::handle:horizontal {{
                width: 1px;
                margin: 8px 4px;
            }}
            QListWidget#LiveResultsEntryList,
            QTableWidget#LiveResultsTable {{
                background-color: {cs.to_hex(cs.window_bg)};
                border: none;
                border-radius: 3px;
            }}
            QListWidget#LiveResultsEntryList::item {{
                padding: 6px;
                border: none;
            }}
            QListWidget#LiveResultsEntryList::item:selected {{
                background-color: {cs.to_hex(cs.selection_bg)};
                color: {cs.to_hex(cs.selection_text)};
            }}
            QListWidget#LiveResultsEntryList::item:hover {{
                background-color: {cs.to_hex(cs.hover_bg)};
            }}
            """
        )


def _cell_text(value: Any) -> str:
    if value is None:
        return ""
    return str(value)


class SequenceIdPresence2(ABC):
    """Presence family for sequence_id in _row_for_sequence_id."""

    def for_sequence_id_row_for_sequence_id(self, list_widget: QListWidget) -> int | None:
        """Apply sequence_id presence in _row_for_sequence_id."""
        pass

    @classmethod
    def from_optional(cls, value: object) -> SequenceIdPresence2:
        return AbsentSequenceIdPresence2() if value is None else HeldSequenceIdPresence2(value)


@dataclass(frozen=True)
class AbsentSequenceIdPresence2(SequenceIdPresence2):
    """Absent `SequenceIdPresence2` carrying no value."""


@dataclass(frozen=True)
class HeldSequenceIdPresence2(SequenceIdPresence2):
    """Held `SequenceIdPresence2` carrying its present value."""

    value: int

    def for_sequence_id_row_for_sequence_id(self, list_widget: QListWidget) -> int | None:
        for row in range(list_widget.count()):
            item = list_widget.item(row)
            if item.data(Qt.ItemDataRole.UserRole) == self.value:
                return row
        return None


def _row_for_sequence_id(
    list_widget: QListWidget,
    sequence_id: SequenceIdPresence2,
) -> int | None:
    return sequence_id.for_sequence_id_row_for_sequence_id(list_widget)


def _navigation_label(entry: LiveMeasurementTableEntry) -> str:
    address = entry.preview.address
    scope_text = _scope_text(address.key.scope)
    object_text = f" [{entry.preview.object_name}]" if entry.preview.object_name else ""
    return (
        f"{entry.step_name}\n"
        f"{address.key.name}{object_text}\n"
        f"{scope_text or entry.subject_id}"
    )


def _scope_text(scope: RuntimeExecutionAxisScope) -> str:
    return scope.coordinate_label
