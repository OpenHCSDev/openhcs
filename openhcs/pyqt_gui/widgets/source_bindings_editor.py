"""PyQt source-bindings editor whose tables derive from the binding dataclasses."""

from __future__ import annotations

from dataclasses import dataclass, fields
from operator import itemgetter
from typing import (
    Annotated,
    cast,
)

from objectstate.lazy_factory import (
    LazyDataclass,
    resolve_lazy_configurations_for_serialization,
)
from PySide6.QtWidgets import (
    QDialog,
    QWidget,
)
from pyqt_reactive.forms.inline_dataclass_context import (
    InlineDataclassFormContext,
)
from pyqt_reactive.widgets.editable_table import (
    DataclassFieldColumns,
    RowSuggestionMap,
)
from pyqt_reactive.widgets.sectioned_dataclass_editor import (
    EditorSection,
    ReadOnlyTableSection,
    RowTableSection,
    SectionedDataclassEditor,
    TupleFieldSection,
    TupleSummarySection,
)
from formbridge.forms.parameter_info_types import register_inline_dataclass_widget
from formbridge.forms.raw_display_value import RawDisplayValue
from pyqt_reactive.widgets.shared.abstract_table_browser import ColumnDef
from python_introspect import (
    FieldLabel,
    RegisteredClassChoices,
)

from openhcs.core.source.source_binding_plans import (
    PairByMetadata,
    PairByOrder,
    SourceBindingMatchDimension,
    SourceBindingMatchField,
    SourceSetPairing,
)
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.config.pipeline_config import (
    EMPTY_SOURCE_BINDINGS,
    SourceBindingsConfig,
    StepSourceBindingsConfig,
)
from openhcs.core.source.source_bindings_preview import (
    SourceBindingsPreview,
    SourceInventory,
)
from openhcs.core.source.source_matchers import (
    FromFileName,
    PathIsImage,
    SourceFileName,
)
from openhcs.core.source.source_metadata_filters import (
    MetadataExtractionRule,
    SourceFilterClause,
)
from openhcs.pyqt_gui.widgets.step_bindings_dialog import (
    StepBindingsDialog,
    source_binding_suggestions,
)

SourceBindingsEditorRawValue = SourceBindingsConfig | LazyDataclass


# --- Source-binding tables ---------------------------------------------------


@dataclass(frozen=True, slots=True)
class SourceSetPairingRow:
    """One row of the source-set pairing table: a pairing and one shared key."""

    method: Annotated[
        type[SourceSetPairing],
        RegisteredClassChoices(SourceSetPairing),
        FieldLabel("Pairing Method"),
    ]
    """How selected aliases are grouped into one source set: by source order, or by declared metadata keys."""

    fields: Annotated[
        tuple[SourceBindingMatchField, ...], FieldLabel("Pairing Keys")
    ] = ()
    """Alias-to-metadata-field pairs forming one shared source-set key when the method is metadata."""

    @classmethod
    def from_plan(
        cls,
        plan: SourceSetPairing,
    ) -> tuple[SourceSetPairingRow, ...]:
        """Rows for one pairing; the default order pairing shows none."""
        if plan == PairByOrder():
            return ()
        if not plan.dimensions:
            return (cls(method=type(plan)),)
        return tuple(
            cls(method=type(plan), fields=dimension.fields)
            for dimension in plan.dimensions
        )

    @staticmethod
    def to_plan(
        rows: tuple[SourceSetPairingRow, ...],
        owner: SourceBindingsEditorRawValue,
    ) -> SourceSetPairing | None:
        """The pairing the rows declare; ``owner``'s field default without rows."""
        if not rows:
            return next(
                item.default for item in fields(owner) if item.name == "match_plan"
            )
        return rows[0].method.keyed_by(
            tuple(
                SourceBindingMatchDimension(fields=row.fields)
                for row in rows
                if row.fields
            )
        )



def shown_pipeline_and_step_configs(
    display: SourceBindingsEditorRawValue,
    pipeline_source_bindings: SourceBindingsConfig,
) -> tuple[SourceBindingsConfig, StepSourceBindingsConfig]:
    """The pipeline and step configs an editor showing ``display`` renders.

    A step config is shown against the given pipeline config; a pipeline
    config is shown as itself with no step bindings.
    """

    concrete = (
        display
        if isinstance(display, SourceBindingsConfig)
        else resolve_lazy_configurations_for_serialization(display)
    )
    if not isinstance(concrete, SourceBindingsConfig):
        raise TypeError(
            "Lazy source-binding resolution returned "
            f"{type(concrete).__name__}, expected SourceBindingsConfig."
        )
    return concrete.as_shown_pipeline_and_step_pair(
        pipeline_source_bindings, EMPTY_SOURCE_BINDINGS
    )


@dataclass(frozen=True, kw_only=True)
class PairingRowsSection(RowTableSection):
    """The pairing field shown as one row per shared key."""

    def rows_of(self, field_value: object) -> tuple[SourceSetPairingRow, ...]:
        if field_value is None:
            return ()
        return SourceSetPairingRow.from_plan(cast(SourceSetPairing, field_value))

    def value_of(
        self,
        rows: tuple[SourceSetPairingRow, ...],
        value: RawDisplayValue,
    ) -> SourceSetPairing | None:
        return SourceSetPairingRow.to_plan(rows, value.raw)

    def rows_complete(self, rows: tuple[SourceSetPairingRow, ...]) -> bool:
        """Keyed rows and unkeyed rows are not mixed while the user is typing."""

        return all(row.fields for row in rows) or not any(row.fields for row in rows)


SOURCE_FILTERS = TupleFieldSection(
    title="Source Filters",
    field_name="source_filters",
    row_type=SourceFilterClause,
    new_row=lambda: SourceFilterClause(SourceFileName, PathIsImage),
    add_label="Add source filter",
    refreshes_alone=True,
)
METADATA_RULES = TupleFieldSection(
    title="Metadata Rules",
    field_name="metadata_rules",
    row_type=MetadataExtractionRule,
    new_row=lambda: MetadataExtractionRule(source=FromFileName, pattern=r"(?P<field>.+)"),
    add_label="Add metadata rule",
)
PAIRING = PairingRowsSection(
    title="Source Set Pairing",
    field_name="match_plan",
    row_type=SourceSetPairingRow,
    new_row=lambda: SourceSetPairingRow(method=PairByMetadata),
    add_label="Add pairing key",
)

PIPELINE_SOURCE_COLUMNS = (
    ColumnDef("Field", "field", value=itemgetter(0)),
    ColumnDef("Value", "count", value=lambda row: len(row[1])),
)
DIAGNOSTIC_COLUMNS = (
    ColumnDef("Severity", "severity", value=lambda found: found.severity.value),
    ColumnDef("Code", "code"),
    ColumnDef("Alias", "alias", value=lambda found: found.alias or ""),
    ColumnDef("Message", "message"),
)
PREVIEW_MATCH_COLUMNS = (
    ColumnDef("Alias", "alias"),
    ColumnDef("Scope", "declaration_scope"),
    ColumnDef("Matched", "matched_source_count"),
    ColumnDef("Samples", "sample_paths", value=lambda row: ", ".join(row.sample_paths)),
)
SOURCE_SET_COLUMNS = (
    ColumnDef("Index", "index"),
    ColumnDef(
        "Aliases",
        "paths_by_alias",
        value=lambda row: ", ".join(f"{alias}:{path}" for alias, path in row.paths_by_alias),
    ),
    ColumnDef(
        "Metadata",
        "metadata",
        value=lambda row: ", ".join(f"{field}={value}" for field, value in row.metadata),
    ),
)


class SourceBindingsEditorWidget(SectionedDataclassEditor):
    """Inline form widget for source bindings: it declares the sections.

    The pipeline config and the file inventory are the inputs the read-only
    sections and the picker suggestions are computed from.
    """

    value_type = SourceBindingsConfig
    enable_tooltip = "Enable step source bindings"

    def __init__(
        self,
        value: RawDisplayValue,
        *,
        source_bindings: SourceBindingsConfig = SourceBindingsConfig(),
        inventory: SourceInventory | None = None,
        form_context: InlineDataclassFormContext | None = None,
        parent: QWidget | None = None,
    ) -> None:
        self._source_bindings = source_bindings
        self._inventory = inventory
        super().__init__(value, form_context=form_context, parent=parent)

    def set_preview_context(
        self,
        *,
        source_bindings: SourceBindingsConfig,
        inventory: SourceInventory | None = None,
    ) -> None:
        """Set pipeline source config and optional inventory for preview."""

        self._source_bindings = source_bindings
        self._inventory = inventory
        self.refresh()

    def resolved_view_inputs(
        self,
        source_bindings: SourceBindingsConfig,
    ) -> tuple[SourceBindingsConfig, StepSourceBindingsConfig]:
        """The pipeline and step configs shown against ``source_bindings``."""

        return shown_pipeline_and_step_configs(self.shown.display, source_bindings)

    def suggestions(self) -> RowSuggestionMap:
        return source_binding_suggestions(
            source_bindings=self._source_bindings,
            candidates=() if self._inventory is None else self._inventory.candidates,
        )

    def step_bindings_dialog(self) -> StepBindingsDialog:
        return StepBindingsDialog(
            bindings=cast(tuple, self.rendered("bindings").section.shown(self.shown)),
            suggestions=self.suggestions(),
            scope_color_scheme=self._scope_color_scheme,
            parent=self,
        )

    def edit_step_bindings(self) -> None:
        dialog = self.step_bindings_dialog()
        if dialog.exec() == QDialog.DialogCode.Accepted:
            self.replace_field("bindings", dialog.bindings())

    def sections(self) -> tuple[EditorSection, ...]:
        pipeline, step = self.resolved_view_inputs(self._source_bindings)
        binding_fields = DataclassFieldColumns.of(NamedSourceBinding)
        origin = binding_fields.named("origin").editor
        pairing_method = DataclassFieldColumns.of(SourceSetPairingRow).named("method").editor
        step_bindings = step.binding_declarations
        return (
            ReadOnlyTableSection(
                title="Pipeline Sources",
                columns=PIPELINE_SOURCE_COLUMNS,
                rows=(
                    ("image-plane sources", pipeline.image_plane_sources),
                    ("imported metadata tables", pipeline.imported_metadata_tables),
                ),
            ),
            ReadOnlyTableSection(
                title="Pipeline Bindings",
                columns=tuple(
                    binding_fields.named(name).read_only()
                    for name in ("alias", "artifact_kind", "origin")
                ),
                rows=pipeline.binding_declarations,
            ),
            TupleSummarySection(
                title="Bindings",
                field_name="bindings",
                columns=(
                    ColumnDef("Bindings", "count", value=len),
                    ColumnDef(
                        "Aliases",
                        "aliases",
                        value=lambda bindings: ", ".join(binding.alias for binding in bindings),
                    ),
                    ColumnDef(
                        "Origins",
                        "origins",
                        value=lambda bindings: ", ".join(
                            sorted({origin.display(binding.origin) for binding in bindings})
                        ),
                    ),
                ),
                rows=(step_bindings,) if step_bindings else (),
                actions=(
                    ("Edit bindings...", self.edit_step_bindings),
                    (
                        "Add binding",
                        lambda: self.append_to_field(
                            "bindings", NamedSourceBinding(alias="NewSource")
                        ),
                    ),
                ),
            ),
            SOURCE_FILTERS,
            METADATA_RULES,
            PAIRING,
            ReadOnlyTableSection(
                title="Resolved Source Set Pairing",
                columns=(
                    ColumnDef("Scope", "scope", value=itemgetter(0)),
                    ColumnDef(
                        "Method",
                        "method",
                        value=lambda row: pairing_method.display(type(row[1])),
                    ),
                    ColumnDef(
                        "Dimensions",
                        "dimensions",
                        value=lambda row: len(row[1].dimensions),
                    ),
                ),
                rows=tuple(
                    (scope, plan)
                    for scope, plan in (
                        ("pipeline", pipeline.match_plan),
                        ("step", step.match_plan),
                    )
                    if plan is not None
                ),
            ),
            *self._preview_sections(pipeline, step),
        )

    def _preview_sections(
        self,
        pipeline: SourceBindingsConfig,
        step: StepSourceBindingsConfig,
    ) -> tuple[EditorSection, ...]:
        """What the bindings match in the file inventory, when one is known."""

        if self._inventory is None:
            return ()
        preview = SourceBindingsPreview.from_config_and_step_bindings(
            source_bindings=pipeline,
            step_bindings=step,
            inventory=self._inventory,
        )
        diagnostics = ReadOnlyTableSection(
            title="Diagnostics",
            columns=DIAGNOSTIC_COLUMNS,
            rows=tuple(preview.diagnostics),
        )
        return (
            *((diagnostics,) if preview.diagnostics else ()),
            ReadOnlyTableSection(
                title="Preview Matches",
                columns=PREVIEW_MATCH_COLUMNS,
                rows=tuple(preview.binding_rows),
            ),
            ReadOnlyTableSection(
                title="Source Sets",
                columns=SOURCE_SET_COLUMNS,
                rows=tuple(preview.source_set_rows),
            ),
        )


register_inline_dataclass_widget(SourceBindingsConfig, SourceBindingsEditorWidget.in_form)


__all__ = (
    "SourceBindingsEditorWidget",
    "shown_pipeline_and_step_configs",
)
