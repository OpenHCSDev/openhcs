from __future__ import annotations

import re
from types import MappingProxyType
from typing import cast

from PySide6.QtCore import Signal
from PySide6.QtWidgets import (
    QAbstractItemView,
    QDialog,
    QDialogButtonBox,
    QHBoxLayout,
    QPushButton,
    QTableWidgetItem,
    QVBoxLayout,
    QWidget,
)
from pyqt_reactive.widgets.editable_table import (
    INVALID_CELL_VALUE_ERRORS,
    CellEditContext,
    ChoiceCellEditor,
    DataclassFieldColumns,
    EditableTableLayout,
    RowSuggestion,
    RowSuggestionMap,
)
from pyqt_reactive.widgets.shared.scoped_table_widget import ScopedTableWidget

from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.source.source_binding_plans import SourceBindingMatchField
from openhcs.core.source.source_binding_workspace import SourceCandidate
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_metadata_filters import SourceFilterClause
from openhcs.core.source.source_selectors import ComponentSelector, MetadataSelector


def source_binding_suggestions(
    *,
    source_bindings: SourceBindingsConfig,
    candidates: tuple[SourceCandidate, ...],
) -> RowSuggestionMap:
    """Picker suggestions per record type, from field choices, config and inventory."""

    metadata_fields: set[str] = set(source_bindings.grouping_metadata_fields)
    for rule in source_bindings.metadata_rule_declarations:
        metadata_fields.update(re.compile(rule.pattern).groupindex)
    inventory_metadata: set[tuple[str, str]] = set()
    for candidate in candidates:
        metadata_fields.update(candidate.metadata)
        inventory_metadata.update(
            (name, str(value)) for name, value in candidate.metadata.items()
        )
    sorted_fields = tuple(sorted(metadata_fields))
    component_choices = DataclassFieldColumns.of(ComponentSelector).named("component")
    filter_columns = DataclassFieldColumns.of(SourceFilterClause)
    return MappingProxyType(
        {
            ComponentSelector: tuple(
                RowSuggestion.of(ComponentSelector, component=component)
                for component in cast(
                    ChoiceCellEditor, component_choices.editor
                ).choices
            ),
            MetadataSelector: tuple(
                RowSuggestion.of(MetadataSelector, field=name) for name in sorted_fields
            )
            + tuple(
                RowSuggestion.of(MetadataSelector, field=name, value=value)
                for name, value in sorted(inventory_metadata)
            ),
            SourceFilterClause: tuple(
                RowSuggestion.of(
                    SourceFilterClause,
                    subject=subject,
                    match_type=match_type,
                )
                for subject in cast(
                    ChoiceCellEditor, filter_columns.named("subject").editor
                ).choices
                for match_type in cast(
                    ChoiceCellEditor, filter_columns.named("match_type").editor
                ).choices
            ),
            SourceBindingMatchField: tuple(
                RowSuggestion.of(
                    SourceBindingMatchField,
                    alias=alias,
                    metadata_field=name,
                )
                for alias in sorted(
                    binding.alias for binding in source_bindings.binding_declarations
                )
                for name in sorted_fields
            ),
        }
    )


class StepBindingsTableEditor(QWidget):
    """Transposed table over typed ``NamedSourceBinding`` values.

    Each binding is one table column and each derived binding field one table
    row. An edit replaces exactly the edited field of the stored binding, so
    fields without a row (``explicit_source``, ``source_channel_counts``) are kept.
    """

    changed = Signal()

    def __init__(
        self,
        *,
        bindings: tuple[NamedSourceBinding, ...],
        suggestions: RowSuggestionMap,
        scope_color_scheme: object | None = None,
        parent: QWidget | None = None,
    ) -> None:
        super().__init__(parent)
        self._updating_ui = False
        self.columns = DataclassFieldColumns.of(NamedSourceBinding)
        self.cell_context = CellEditContext(
            on_change=self._request_apply_changes,
            suggestions=suggestions,
        )
        self._bindings: list[NamedSourceBinding] = []
        self.table = ScopedTableWidget(len(self.columns), 0, self)
        self.table.set_scope_color_scheme(scope_color_scheme)
        self.table.setVerticalHeaderLabels(self.columns.labels)
        self.columns.apply_header_items(self.table.verticalHeaderItem)
        self._updating_ui = True
        try:
            for binding in bindings:
                self._append_column(binding)
        finally:
            self._updating_ui = False
        self.table.itemChanged.connect(lambda _: self._request_apply_changes())
        self._configure_table()
        self._sync_header_labels()
        self._fit_table()

        buttons = QHBoxLayout()
        add_button = QPushButton("Add binding", self)
        add_button.clicked.connect(lambda: self.add_binding_row())
        remove_button = QPushButton("Remove selected", self)
        remove_button.clicked.connect(self.remove_selected_binding_rows)
        buttons.addWidget(add_button)
        buttons.addWidget(remove_button)
        buttons.addStretch(1)

        layout = QVBoxLayout(self)
        layout.addWidget(self.table)
        layout.addLayout(buttons)

    def add_binding_row(self, binding: NamedSourceBinding | None = None) -> None:
        self._updating_ui = True
        try:
            self._append_column(binding or NamedSourceBinding(alias="NewSource"))
        finally:
            self._updating_ui = False
        self._sync_header_labels()
        self._fit_table()
        self.changed.emit()

    def remove_selected_binding_rows(self) -> None:
        selected_columns = {index.column() for index in self.table.selectedIndexes()}
        if not selected_columns:
            return
        table_signals_blocked = self.table.blockSignals(True)
        try:
            for binding_index in sorted(selected_columns, reverse=True):
                self.table.removeColumn(binding_index)
                del self._bindings[binding_index]
        finally:
            self.table.blockSignals(table_signals_blocked)
        self._sync_header_labels()
        self._fit_table()
        self.changed.emit()

    def bindings(self) -> tuple[NamedSourceBinding, ...]:
        return tuple(self._bindings)

    def cell_position(
        self,
        binding_index: int,
        *path: str,
    ) -> tuple[int, int]:
        """Table (row, column) of one binding field."""

        return self.columns.named(*path).index, binding_index

    def _append_column(self, binding: NamedSourceBinding) -> None:
        binding_index = self.table.columnCount()
        self.table.insertColumn(binding_index)
        self._bindings.append(binding)
        for column in self.columns:
            column.editor.create(
                self.table,
                column.index,
                binding_index,
                column.editor.raw_for(column.value_of(binding)),
                self.cell_context,
            )

    def _request_apply_changes(self) -> None:
        if self._updating_ui:
            return
        self._apply_cell_edits()
        self._sync_header_labels()
        self.changed.emit()

    def _apply_cell_edits(self) -> None:
        """Replace each binding field whose cell holds a new, valid value.

        Passes repeat until nothing applies, so an edit that is only valid
        together with another pending edit (e.g. a non-image kind and a
        source-artifact projection) lands once both cells are set.
        """

        for binding_index, binding in enumerate(self._bindings):
            applied = True
            while applied:
                applied = False
                for column in self.columns:
                    try:
                        value = column.editor.value_from_raw(
                            column.editor.raw(self.table, column.index, binding_index)
                        )
                        if value == column.value_of(binding):
                            continue
                        binding = cast(
                            NamedSourceBinding, column.replaced(binding, value)
                        )
                        applied = True
                    except INVALID_CELL_VALUE_ERRORS:
                        continue
            self._bindings[binding_index] = binding

    def _sync_header_labels(self) -> None:
        for binding_index, binding in enumerate(self._bindings):
            item = QTableWidgetItem(binding.alias)
            item.setToolTip(binding.alias)
            self.table.setHorizontalHeaderItem(binding_index, item)

    def _configure_table(self) -> None:
        EditableTableLayout.configure(self.table)
        self.table.setSelectionBehavior(
            QAbstractItemView.SelectionBehavior.SelectColumns
        )
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.table.verticalHeader().setVisible(True)

    def _fit_table(self) -> None:
        EditableTableLayout.fit_to_rows(self.table)


class StepBindingsDialog(QDialog):
    """Modal editor for the large step-bindings table."""

    def __init__(
        self,
        *,
        bindings: tuple[NamedSourceBinding, ...],
        suggestions: RowSuggestionMap,
        scope_color_scheme: object | None = None,
        parent: QWidget | None = None,
    ) -> None:
        super().__init__(parent)
        self.setWindowTitle("Edit step source bindings")
        self.editor = StepBindingsTableEditor(
            bindings=bindings,
            suggestions=suggestions,
            scope_color_scheme=scope_color_scheme,
            parent=self,
        )
        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel,
            self,
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)

        layout = QVBoxLayout(self)
        layout.addWidget(self.editor)
        layout.addWidget(buttons)
        self.resize(820, 560)

    def bindings(self) -> tuple[NamedSourceBinding, ...]:
        return self.editor.bindings()
