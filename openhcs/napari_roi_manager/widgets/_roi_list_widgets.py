from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
from napari.layers import Shapes
from qtpy import QtCore, QtWidgets as QtW


class QRoiManagerButtons(QtW.QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)

        layout = QtW.QVBoxLayout(self)
        layout.setAlignment(QtCore.Qt.AlignmentFlag.AlignTop)

        self._add_roi_btn = QtW.QPushButton("Add", self)
        self._add_roi_btn.setToolTip("Register the selected native shape as an ROI.")
        self._remove_roi_btn = QtW.QPushButton("Remove", self)
        self._remove_roi_btn.setToolTip("Remove selected ROIs from the native layer.")
        self._specify_btn = QtW.QPushButton("Specify", self)
        self._specify_btn.setToolTip("Specify a rectangle ROI.")
        self._load_roiset_btn = QtW.QPushButton("Load", self)
        self._load_roiset_btn.setToolTip("Load ROIs into the native layer.")
        self._save_roiset_btn = QtW.QPushButton("Save", self)
        self._save_roiset_btn.setToolTip("Save ROIs from the native layer.")
        self._new_set_btn = QtW.QPushButton("New Set", self)
        self._new_set_btn.setToolTip("Create and bind a new native Shapes layer.")

        self._text_group = QtW.QGroupBox("ROI Text")
        text_layout = QtW.QVBoxLayout(self._text_group)
        text_layout.setContentsMargins(2, 8, 2, 4)
        self._text_feature_name = QtW.QComboBox()
        self._text_feature_name.setToolTip("Native feature used for ROI text.")
        self._text_font_size = QtW.QSpinBox()
        self._text_font_size.setRange(4, 64)
        self._text_font_size.setValue(9)
        self._text_font_size.setToolTip("Font size for the ROI text.")
        self._text_font_size.setSuffix(" pt")
        text_layout.addWidget(self._text_feature_name)
        text_layout.addWidget(self._text_font_size)

        self._show_all_checkbox = QtW.QCheckBox("Show All", self)
        self._show_all_checkbox.setChecked(True)

        layout.addWidget(self._add_roi_btn)
        layout.addWidget(self._remove_roi_btn)
        layout.addWidget(self._specify_btn)
        layout.addWidget(self._load_roiset_btn)
        layout.addWidget(self._save_roiset_btn)
        layout.addWidget(self._new_set_btn)
        layout.addWidget(self._text_group)
        layout.addWidget(self._show_all_checkbox)

        self.setFixedWidth(115)

    def set_layer_available(self, available: bool) -> None:
        for widget in (
            self._add_roi_btn,
            self._remove_roi_btn,
            self._specify_btn,
            self._save_roiset_btn,
            self._text_group,
            self._show_all_checkbox,
        ):
            widget.setEnabled(available)


class RoiTableColumn(ABC, metaclass=AutoRegisterMeta):
    """One column of the ROI table, projected from a native Napari Shapes layer.

    ``index`` is the column's Qt section; each column reads its own cells.
    """

    __registry__: ClassVar[dict[int, type[RoiTableColumn]]]
    __registry_key__ = "index"
    __skip_if_no_key__ = True

    index: ClassVar[int | None] = None
    header: ClassVar[str]

    @classmethod
    def at(cls, section: int) -> type[RoiTableColumn]:
        return cls.__registry__[section]

    @staticmethod
    @abstractmethod
    def values(layer: Shapes) -> list[str]:
        """Every cell of this column for ``layer``."""

    @classmethod
    def cell(cls, layer: Shapes, row: int) -> str:
        return cls.values(layer)[row]

    @classmethod
    def handle_flags(cls, flags):
        """Dispatch behavior for flags."""
        return flags

    @classmethod
    def handle_set_data(cls, layer: Shapes, value, index) -> bool:
        """Dispatch behavior for setData."""
        return False


class RoiNameColumn(RoiTableColumn):
    index = 0
    header = "name"

    @staticmethod
    def values(layer: Shapes) -> list[str]:
        features = layer.features
        if RoiNameColumn.header in features.columns:
            return [str(value) for value in features[RoiNameColumn.header].tolist()]
        return [f"ROI-{index:>04}" for index in range(len(layer.data))]

    @classmethod
    def cell(cls, layer: Shapes, row: int) -> str:
        features = layer.features
        if cls.header in features.columns:
            return str(features[cls.header].iat[row])
        return f"ROI-{row:>04}"

    @classmethod
    def handle_flags(cls, flags):
        flags |= QtCore.Qt.ItemFlag.ItemIsEditable
        return flags

    @classmethod
    def handle_set_data(cls, layer: Shapes, value, index) -> bool:
        names = RoiNameColumn.values(layer)
        names[index.row()] = str(value)
        features = layer.features.copy()
        features[RoiNameColumn.header] = names
        layer.features = features
        return True


class RoiShapeTypeColumn(RoiTableColumn):
    index = 1
    header = "type"

    @staticmethod
    def values(layer: Shapes) -> list[str]:
        return [str(value) for value in layer.shape_type]

    @classmethod
    def cell(cls, layer: Shapes, row: int) -> str:
        return str(layer.shape_type[row])


class QRoiTableModel(QtCore.QAbstractTableModel):
    """Virtual table projection over the authoritative native Shapes layer."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self._layer: Shapes | None = None

    def bind_layer(self, layer: Shapes | None) -> None:
        """Bind a native layer without copying its geometry or feature state."""

        if layer is self._layer:
            self.refresh()
            return
        self.beginResetModel()
        self._layer = layer
        self.endResetModel()

    def refresh(self) -> None:
        """Invalidate the projection after the native owner emits a change."""

        self.beginResetModel()
        self.endResetModel()

    def rowCount(self, parent=QtCore.QModelIndex()) -> int:
        if parent.isValid() or self._layer is None:
            return 0
        return len(self._layer.data)

    def columnCount(self, parent=QtCore.QModelIndex()) -> int:
        return 0 if parent.isValid() else len(RoiTableColumn.__registry__)

    def data(self, index, role=QtCore.Qt.ItemDataRole.DisplayRole):
        if (
            not index.isValid()
            or self._layer is None
            or role
            not in (
                QtCore.Qt.ItemDataRole.DisplayRole,
                QtCore.Qt.ItemDataRole.EditRole,
            )
        ):
            return None
        return RoiTableColumn.at(index.column()).cell(self._layer, index.row())

    def headerData(
        self,
        section: int,
        orientation,
        role=QtCore.Qt.ItemDataRole.DisplayRole,
    ):
        if (
            orientation == QtCore.Qt.Orientation.Horizontal
            and role == QtCore.Qt.ItemDataRole.DisplayRole
        ):
            return RoiTableColumn.at(section).header
        return super().headerData(section, orientation, role)

    def flags(self, index):
        flags = super().flags(index)
        if index.isValid():
            flags = RoiTableColumn.at(index.column()).handle_flags(flags)
        return flags

    def setData(self, index, value, role=QtCore.Qt.ItemDataRole.EditRole) -> bool:
        if role != QtCore.Qt.ItemDataRole.EditRole or not index.isValid() or self._layer is None:
            return False
        return RoiTableColumn.at(index.column()).handle_set_data(
            self._layer, value, index
        )

    def column_values(self, column: type[RoiTableColumn]) -> list[str]:
        """Project one complete column only for explicit bulk callers."""

        if self._layer is None:
            return []
        return column.values(self._layer)


class QRoiListWidget(QtW.QTableView):
    selected = QtCore.Signal(set)

    def __init__(self, parent=None):
        super().__init__(parent)
        self._roi_model = QRoiTableModel(self)
        self.setModel(self._roi_model)
        horizontal_header = self.horizontalHeader()
        horizontal_header.setFixedHeight(18)
        horizontal_header.setSectionResizeMode(
            RoiNameColumn.index,
            QtW.QHeaderView.ResizeMode.Stretch,
        )
        horizontal_header.setSectionResizeMode(
            RoiShapeTypeColumn.index,
            QtW.QHeaderView.ResizeMode.Interactive,
        )
        horizontal_header.resizeSection(RoiShapeTypeColumn.index, 96)
        self.verticalHeader().setSectionResizeMode(QtW.QHeaderView.ResizeMode.Fixed)
        self.verticalHeader().setDefaultSectionSize(18)
        self.setSelectionBehavior(QtW.QAbstractItemView.SelectionBehavior.SelectRows)
        self.setSelectionMode(QtW.QAbstractItemView.SelectionMode.ExtendedSelection)
        self.selectionModel().selectionChanged.connect(self._selection_changed)

    def bind_layer(self, layer: Shapes | None) -> None:
        self._roi_model.bind_layer(layer)

    def refresh(self) -> None:
        self._roi_model.refresh()

    def select_rows(self, rows: Iterable[int]) -> None:
        selection_model = self.selectionModel()
        blocker = QtCore.QSignalBlocker(selection_model)
        try:
            selection_model.clearSelection()
            flags = (
                QtCore.QItemSelectionModel.SelectionFlag.Select
                | QtCore.QItemSelectionModel.SelectionFlag.Rows
            )
            valid_rows = [
                row for row in sorted(set(rows)) if 0 <= row < self._roi_model.rowCount()
            ]
            selection = QtCore.QItemSelection()
            if valid_rows:
                span_start = valid_rows[0]
                span_stop = span_start
                for row in (*valid_rows[1:], None):
                    if row is not None and row == span_stop + 1:
                        span_stop = row
                        continue
                    selection.select(
                        self.model().index(span_start, RoiNameColumn.index),
                        self.model().index(
                            span_stop,
                            RoiShapeTypeColumn.index,
                        ),
                    )
                    if row is not None:
                        span_start = span_stop = row
                selection_model.select(selection, flags)
            if valid_rows:
                self.scrollTo(
                    self.model().index(valid_rows[0], RoiNameColumn.index),
                    QtW.QAbstractItemView.ScrollHint.EnsureVisible,
                )
        finally:
            del blocker

    def _selection_changed(self, _selected, _deselected):
        self.selected.emit(
            {index.row() for index in self.selectionModel().selectedRows()}
        )
