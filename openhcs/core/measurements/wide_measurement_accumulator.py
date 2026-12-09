from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, is_dataclass
from itertools import chain
from types import MappingProxyType

import numpy as np

from openhcs.core.measurements.measurement_feature_relations import RuntimeMeasurementRowIdentityContract
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    MeasurementRowObjectName,
    is_structural_missing_measurement_cell,
    measurement_object_label_value,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
    _measurement_sparse_cell_values_equal,
)
from openhcs.core.measurements.qualified_measurement_rows import (
    MeasurementFeatureNameProjection,
    MeasurementRowOwnership,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScalarLiteral,
    MeasurementScope,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import ColumnarRows


def measurement_column_carries_scalar_values(values: Sequence[object]) -> bool:
    """Return whether a column carries scalar measurement values."""

    saw_none = False
    for value in values:
        if is_structural_missing_measurement_cell(value):
            continue
        if value is None:
            saw_none = True
            continue
        return MeasurementScalarLiteral.is_non_absent(value)
    return saw_none


def wide_measurement_feature_columns(
    columns: Mapping[str, Sequence[object]],
    *,
    object_id_field: str | None = None,
    qualifier_field_names: Iterable[str] = (),
) -> tuple[tuple[str, Sequence[object]], ...]:
    """Return scalar feature columns after excluding declared row structure."""

    object_id_fields = tuple(
        dict.fromkeys(
            (
                *((object_id_field,) if object_id_field is not None else ()),
                *MeasurementRowAxisField.object_id_field_names(),
            )
        )
    )
    folded_axis_fields = frozenset(
        (
            MeasurementRowAxisField.OBJECT_NAME.value,
            MeasurementRowAxisField.SOURCE_IMAGE_NAME.value,
            MeasurementRowAxisField.OBJECT_ROW_IDENTITY.value,
            *object_id_fields,
            *qualifier_field_names,
        )
    )
    return tuple(
        (field_name, values)
        for field_name, values in columns.items()
        if field_name not in MeasurementRowAxisField.field_names()
        and field_name not in MeasurementRowValueField.field_names()
        and field_name not in folded_axis_fields
        and measurement_column_carries_scalar_values(values)
    )


@dataclass(slots=True)
class WideMeasurementRowAccumulator:
    """Admit projected batches and derive each completed subject once on consumption."""

    row_identity_contract: RuntimeMeasurementRowIdentityContract
    required_subjects: frozenset[str] | None = None
    _batches_by_subject: dict[str, list[ColumnarRows]] = field(
        default_factory=dict, init=False, repr=False
    )
    _object_subjects: list[str] = field(default_factory=list, init=False, repr=False)

    def _admit_subject(self, subject: str, scope: MeasurementScope) -> bool:
        if scope.is_object and subject not in self._object_subjects:
            self._object_subjects.append(subject)
        return self.required_subjects is None or subject in self.required_subjects

    @staticmethod
    def _long_form_fields(
        column_names: Iterable[str],
    ) -> tuple[tuple[str, ...], tuple[str, ...]]:
        names = frozenset(column_names)
        features = tuple(
            name
            for name in MeasurementRowAxisField.feature_name_field_names_ordered()
            if name in names
        )
        values = tuple(
            name
            for name in MeasurementRowValueField.field_names_ordered()
            if name in names
        )
        if features and not values:
            raise ValueError("Long-form measurement columns have no value column.")
        return features, values

    def admits_declared_rows(
        self,
        rows: ColumnarRows,
        *,
        default_subject: str,
        default_scope: MeasurementScope,
    ) -> bool:
        """Admit subject demand before projecting or copying measurement cells.

        Object ownership can override the table declaration. Keep its complete
        ordered subject roster even when none of those subjects is requested;
        image-reference means may demand their values later.
        """
        if self.required_subjects is None:
            return True
        if not rows.row_count():
            return False
        self._long_form_fields(rows.columns)
        field_name = MeasurementRowAxisField.OBJECT_NAME.value
        object_names = MeasurementRowObjectName.domain_from_column(rows, field_name)
        admitted = False
        for name in object_names:
            subject = name or default_subject
            scope = MeasurementRowOwnership(object_name=name).scope(default_scope)
            if self._admit_subject(subject, scope):
                admitted = True
        return admitted

    def add(
        self,
        rows: Sequence[object] | ColumnarRows,
        project_feature_name: MeasurementFeatureNameProjection,
        *,
        default_subject: str,
        default_scope: MeasurementScope = MeasurementScope.ARTIFACT,
        object_id_field: str | None = None,
        qualifier_field_names: Iterable[str] = (),
        missing_cell: object = MEASUREMENT_SPARSE_CELL,
    ) -> None:
        """Add one measurement payload without materializing input row mappings."""
        if not isinstance(rows, ColumnarRows):
            rows = self._columnar_rows(rows, missing_cell)
        row_count = rows.row_count()
        if row_count == 0:
            return
        columns = {
            str(column): rows.column_values(str(column)) for column in rows.columns
        }
        feature_columns = wide_measurement_feature_columns(
            columns,
            object_id_field=object_id_field,
            qualifier_field_names=qualifier_field_names,
        )
        self._add_columns(
            columns,
            row_count,
            feature_columns,
            project_feature_name,
            default_subject=default_subject,
            default_scope=default_scope,
            object_id_field=object_id_field,
            qualifier_field_names=qualifier_field_names,
            missing_cell=missing_cell,
        )

    def add_declared_rows(
        self,
        rows: ColumnarRows,
        dialect: MeasurementDialect,
        *,
        default_subject: str,
        default_scope: MeasurementScope = MeasurementScope.ARTIFACT,
        object_id_field: str | None = None,
        qualifier_field_names: Iterable[str] = (),
        missing_cell: object = MEASUREMENT_SPARSE_CELL,
    ) -> None:
        """Admit correlated physical batches using a declared export grammar.

        Opaque callbacks retain add()'s complete, writable column admission.
        Here snapshots are call-local and no sparse union arrays are retained.
        """
        names = tuple(str(column) for column in rows.columns)
        batches = tuple(
            (
                count,
                {
                    name: np.array(
                        values,
                        copy=True,
                        dtype=None if isinstance(values, np.ndarray) else object,
                    )
                    for name, values in columns.items()
                },
            )
            for count, columns in rows.columnar_row_batches()
        )
        eligible = frozenset(
            name
            for name, _values in wide_measurement_feature_columns(
                {
                    name: chain.from_iterable(
                        tuple(
                            columns[name]
                            for _count, columns in batches
                            if name in columns
                        )
                    )
                    for name in names
                },
                object_id_field=object_id_field,
                qualifier_field_names=qualifier_field_names,
            )
        )
        structural_names = tuple(name for name in names if name not in eligible)
        for count, source_columns in batches:
            if not count:
                continue
            columns = {
                name: source_columns[name]
                for name in names
                if name in source_columns
                and (
                    name not in eligible
                    or (
                        source_columns[name].size
                        and not source_columns[name].dtype.hasobject
                    )
                    or any(
                        not is_structural_missing_measurement_cell(value)
                        for value in source_columns[name]
                    )
                )
            }
            for name in structural_names:
                if name not in columns:
                    values = np.empty(count, dtype=object)
                    values.fill(MEASUREMENT_SPARSE_CELL)
                    columns[name] = values
            columns = {name: columns[name] for name in names if name in columns}
            self._add_columns(
                columns,
                count,
                tuple(
                    (name, values)
                    for name, values in columns.items()
                    if name in eligible
                ),
                dialect.projected_feature_name,
                default_subject=default_subject,
                default_scope=default_scope,
                object_id_field=object_id_field,
                qualifier_field_names=qualifier_field_names,
                missing_cell=missing_cell,
            )

    def _add_columns(
        self,
        columns: Mapping[str, Sequence[object]],
        row_count: int,
        feature_columns: tuple[tuple[str, Sequence[object]], ...],
        project_feature_name: MeasurementFeatureNameProjection,
        *,
        default_subject: str,
        default_scope: MeasurementScope,
        object_id_field: str | None,
        qualifier_field_names: Iterable[str],
        missing_cell: object,
    ) -> None:
        if not row_count:
            return
        image_fields = self.row_identity_contract.selected_sample_identity_fields(
            frozenset(normalize_runtime_identifier(name) for name in columns)
        )
        identity_columns = tuple(
            (name, values)
            for name, values in columns.items()
            if normalize_runtime_identifier(name) in image_fields
        )
        object_fields = tuple(
            dict.fromkeys(
                (
                    *((object_id_field,) if object_id_field else ()),
                    *MeasurementRowAxisField.object_id_field_names(),
                )
            )
        )
        object_columns = tuple(
            columns[name] for name in object_fields if name in columns
        )
        qualifiers = tuple(
            (name, columns[name])
            for name in dict.fromkeys(qualifier_field_names)
            if name in columns
        )
        object_names = columns.get(MeasurementRowAxisField.OBJECT_NAME.value)
        feature_names, value_names = self._long_form_fields(columns)
        feature_fields = tuple(columns[name] for name in feature_names)
        value_fields = tuple(columns[name] for name in value_names)
        normalized_features = None
        if feature_fields:
            if self.required_subjects is None:
                normalized_features = np.fromiter(
                    (
                        (
                            MEASUREMENT_SPARSE_CELL
                            if is_structural_missing_measurement_cell(value)
                            else str(value)
                        )
                        for value in feature_fields[0]
                    ),
                    dtype=object,
                    count=row_count,
                )
            else:
                normalized_features = np.empty(row_count, dtype=object)
        cohorts: dict[tuple[str, tuple[tuple[str, object], ...]], list[int]] = {}
        labels = np.full(row_count, missing_cell, dtype=object)
        for index in range(row_count):
            name = (
                None
                if object_names is None
                else MeasurementRowObjectName.normalize_value(object_names[index])
            )
            subject = name or default_subject
            scope = MeasurementRowOwnership(object_name=name).scope(default_scope)
            if not self._admit_subject(subject, scope):
                continue
            if self.required_subjects is not None:
                if normalized_features is not None:
                    value = feature_fields[0][index]
                    normalized_features[index] = (
                        MEASUREMENT_SPARSE_CELL
                        if is_structural_missing_measurement_cell(value)
                        else str(value)
                    )
            for values in object_columns:
                label = measurement_object_label_value(values[index])
                if label is not None:
                    labels[index] = label
                    break
            qualification = tuple(
                (name, values[index])
                for name, values in qualifiers
                if not is_structural_missing_measurement_cell(values[index])
            )
            cohorts.setdefault((subject, qualification), []).append(index)
        for (subject, qualification), selected in cohorts.items():
            indexes = np.asarray(selected, dtype=np.intp)
            output = {
                name: ColumnarRows.column_array(values)[indexes]
                for name, values in identity_columns
            }
            if object_columns:
                output[self.row_identity_contract.object_identity_output_field] = (
                    labels[indexes]
                )
            identity_names = tuple(output)
            first_present: dict[str, tuple[int, int]] = {}

            def admit(
                name: str, values: Sequence[object], mask: np.ndarray | None = None
            ) -> None:
                projected = project_feature_name(name, qualification)
                incoming = ColumnarRows.column_array(values)[indexes]
                if mask is not None:
                    incoming = incoming.astype(object, copy=True)
                    incoming[~mask[indexes]] = missing_cell
                first = next(
                    (
                        position
                        for position, value in enumerate(incoming)
                        if not is_structural_missing_measurement_cell(value)
                    ),
                    None,
                )
                if first is None:
                    return
                first_present.setdefault(projected, (first, len(first_present)))
                if projected in output:
                    previous = output[projected]
                    for position, value in enumerate(incoming):
                        if is_structural_missing_measurement_cell(value):
                            continue
                        if not is_structural_missing_measurement_cell(
                            previous[position]
                        ) and not _measurement_sparse_cell_values_equal(
                            previous[position], value
                        ):
                            raise ValueError(
                                f"Conflicting measurement values for field {projected!r}."
                            )
                        previous[position] = value
                else:
                    output[projected] = incoming

            for name, values in feature_columns:
                admit(name, values)
            if feature_fields:
                names = normalized_features
                values = value_fields[0]
                feature_names = tuple(
                    dict.fromkeys(
                        value
                        for value in names[indexes]
                        if not is_structural_missing_measurement_cell(value)
                    )
                )
                for name in feature_names:
                    if not name:
                        raise ValueError(
                            "Long-form measurement row has an empty feature name."
                        )
                    mask = names == name
                    for index in indexes[mask[indexes]]:
                        if is_structural_missing_measurement_cell(values[index]):
                            raise ValueError(
                                f"Long-form measurement feature {name!r} has no value."
                            )
                    admit(name, values, mask)
            output = {
                name: output[name]
                for name in (
                    *identity_names,
                    *sorted(
                        (name for name in output if name not in identity_names),
                        key=lambda name: first_present.get(
                            name, (len(indexes), len(first_present))
                        ),
                    ),
                )
            }
            batch = MeasurementSparseColumnarRows(
                MappingProxyType(output),
                fields=tuple(FieldSpec(name, required=False) for name in output),
                missing_cell=missing_cell,
            )
            self._batches_by_subject.setdefault(subject, []).append(batch)

    def columnar_rows_by_subject(
        self, *, subjects: frozenset[str] | None = None
    ) -> dict[str, ColumnarRows]:
        """Coalesce admitted batches in first-seen subject and identity order.

        Cross-batch duplicate values are validated by the columnar join when the
        completed table is consumed, before any exporter can render or persist it.
        """
        result: dict[str, ColumnarRows] = {}
        for subject, batches in self._batches_by_subject.items():
            if subjects is not None and subject not in subjects:
                continue
            names = frozenset(name for value in batches for name in value.columns)
            image_names = self.row_identity_contract.selected_sample_identity_fields(
                frozenset(normalize_runtime_identifier(name) for name in names)
            )
            identities = tuple(
                dict.fromkeys(
                    (
                        *(
                            name
                            for value in batches
                            for name in value.columns
                            if normalize_runtime_identifier(name) in image_names
                        ),
                        *(
                            (self.row_identity_contract.object_identity_output_field,)
                            if self.row_identity_contract.object_identity_output_field
                            in names
                            else ()
                        ),
                    )
                )
            )
            result[subject] = MeasurementSparseColumnarRows.from_columnar_batches(
                batches, identity_fields=identities
            )
        return result

    def row_mappings_by_subject(self) -> dict[str, tuple[Mapping[str, object], ...]]:
        """Materialize mappings only for consumers requesting the row boundary."""
        return {
            subject: tuple(rows.iter_row_mappings())
            for subject, rows in self.columnar_rows_by_subject().items()
        }

    def object_subjects(self) -> tuple[str, ...]:
        """Return subjects carrying object-scoped measurement rows."""
        return tuple(self._object_subjects)

    @staticmethod
    def _columnar_rows(
        rows: Sequence[object],
        missing_cell: object,
    ) -> ColumnarRows:
        del missing_cell
        if not rows:
            return MeasurementSparseColumnarRows(
                MappingProxyType({}),
                fields=(),
            )
        row_type = type(rows[0])
        if is_dataclass(row_type):
            return DataclassMeasurementColumnarRows(rows, row_type=row_type)
        raise TypeError(
            "Measurement row mappings require an explicit schema-bearing "
            "ColumnarRows carrier."
        )
