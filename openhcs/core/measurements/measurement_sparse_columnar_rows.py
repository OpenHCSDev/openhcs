from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any

import numpy as np

from openhcs.core.measurements.measurement_row_materialization import DeclaredObjectMeasurementDomainFlagColumnarRows
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
    measurement_row_mapping,
)


def _batch_aligns_with_segment(
    first_segment: tuple[np.ndarray, Mapping[str, Sequence[object]]],
    count: int,
    identity_columns: tuple[tuple[str, Sequence[object]], ...],
    identities: tuple[str, ...],
) -> bool:
    if not identity_columns:
        return False
    if len(first_segment[0]) != count:
        return False
    seg_columns = first_segment[1]
    if not all(
        name in seg_columns and np.array_equal(values, seg_columns[name])
        for name, values in identity_columns
    ):
        return False
    if tuple(name for name in identities if name in seg_columns) != tuple(
        name for name, _values in identity_columns
    ):
        return False
    return any(
        isinstance(values, np.ndarray) and not values.dtype.hasobject
        for _name, values in identity_columns
    ) or all(
        any(
            not is_structural_missing_measurement_cell(values[index])
            for _name, values in identity_columns
        )
        for index in range(count)
    )


@dataclass(frozen=True, slots=True)
class MeasurementSparseColumnarRows(DeclaredObjectMeasurementDomainFlagColumnarRows):
    """Columnar measurement rows whose missing cells are structural, not values."""

    columns: Mapping[str, Sequence[Any]]
    fields: tuple[FieldSpec, ...] = ()
    missing_cell: object = MEASUREMENT_SPARSE_CELL
    declared_object_measurement_domain_covered: bool = False
    object_row_identity: MeasurementObjectRowIdentity | None = None

    def __post_init__(self) -> None:
        self.validate_fields()

    @staticmethod
    def present_mask(
        values: np.ndarray,
        *,
        missing_cell: object = MEASUREMENT_SPARSE_CELL,
    ) -> np.ndarray:
        """Derive physical presence without boxing dense typed scalar columns."""
        if not values.dtype.hasobject and missing_cell is MEASUREMENT_SPARSE_CELL:
            return np.ones(len(values), dtype=bool)
        return np.fromiter(
            (
                value is not missing_cell
                and not is_structural_missing_measurement_cell(value)
                for value in values
            ),
            dtype=bool,
            count=len(values),
        )

    @classmethod
    def from_rows(
        cls,
        rows: Sequence[object],
        *,
        fields: tuple[FieldSpec, ...],
        declared_object_measurement_domain_covered: bool = False,
        missing_cell: object = MEASUREMENT_SPARSE_CELL,
        object_row_identity: MeasurementObjectRowIdentity | None = None,
    ) -> MeasurementSparseColumnarRows:
        """Return a sparse columnar view over heterogeneous measurement rows."""
        row_mappings = coalesced_sparse_measurement_row_mappings(
            tuple(measurement_row_mapping(row) for row in rows),
            missing_cell=missing_cell,
        )
        field_names = tuple(field_spec.name for field_spec in fields)
        declared_names = frozenset(field_names)
        undeclared_names = tuple(
            dict.fromkeys(
                field_name
                for row_mapping in row_mappings
                for field_name in row_mapping
                if field_name not in declared_names
            )
        )
        if undeclared_names:
            raise ValueError(
                "Sparse measurement rows contain columns absent from their "
                f"declared fields: {undeclared_names!r}."
            )
        return cls(
            MappingProxyType(
                {
                    field_name: tuple(
                        row_mapping.get(field_name, missing_cell)
                        for row_mapping in row_mappings
                    )
                    for field_name in field_names
                }
            ),
            fields=fields,
            missing_cell=missing_cell,
            declared_object_measurement_domain_covered=(
                declared_object_measurement_domain_covered
            ),
            object_row_identity=object_row_identity,
        )

    @classmethod
    def from_columnar_batches(
        cls,
        batches: Sequence[ColumnarRows],
        *,
        declared_object_measurement_domain_covered: bool = False,
        missing_cell: object = MEASUREMENT_SPARSE_CELL,
        identity_fields: Sequence[str] | None = None,
        values_equal: Callable[[object, object], bool] | None = None,
    ) -> MeasurementSparseColumnarRows:
        """Return sparse rows coalesced across columnar batches."""
        fields = FieldSpec.merge_exact(
            (batch.fields for batch in batches),
            context="columnar batch fields",
        )
        names = tuple(field.name for field in fields)
        identities = (
            tuple(
                field.value for field in MeasurementRowAxisField if field.value in names
            )
            if identity_fields is None
            else tuple(identity_fields)
        )
        undeclared = tuple(name for name in identities if name not in names)
        if undeclared:
            raise ValueError(
                f"Columnar join identities are undeclared: {undeclared!r}."
            )
        equal = (
            _measurement_sparse_cell_values_equal
            if values_equal is None
            else values_equal
        )
        row_domain: dict[tuple[tuple[str, object], ...], int] = {}
        segments: list[tuple[np.ndarray, Mapping[str, Sequence[object]]]] = []
        passthrough = 0
        for batch in batches:
            for count, columns in batch.columnar_row_batches():
                identity_columns = tuple(
                    (name, columns[name]) for name in identities if name in columns
                )
                aligned = bool(segments) and _batch_aligns_with_segment(
                    segments[0], count, identity_columns, identities,
                )
                if aligned:
                    destinations = segments[0][0]
                else:
                    destinations = np.empty(count, dtype=np.intp)
                    for index in range(count):
                        identity = tuple(
                            (name, values[index])
                            for name, values in identity_columns
                            if not is_structural_missing_measurement_cell(values[index])
                        )
                        if not identity:
                            identity = (("__row_index__", passthrough),)
                            passthrough += 1
                        destinations[index] = row_domain.setdefault(
                            identity, len(row_domain)
                        )
                segments.append((destinations, columns))
        columns: dict[str, np.ndarray] = {}
        for destinations, source_columns in segments:
            complete_projection = np.unique(
                destinations, return_index=True, return_inverse=True
            )
            for name, values in source_columns.items():
                values = ColumnarRows.column_array(values)
                present = cls.present_mask(values, missing_cell=missing_cell)
                indexes = destinations[present]
                admitted = values[present]
                unique, first, inverse = (
                    complete_projection
                    if bool(np.all(present))
                    else np.unique(indexes, return_index=True, return_inverse=True)
                )
                selected = admitted[first]
                repeated = np.arange(len(admitted)) != first[inverse]
                if values_equal is not None or not equal(admitted, selected[inverse]):
                    for value, previous in zip(
                        admitted[repeated], selected[inverse][repeated], strict=True
                    ):
                        if not equal(previous, value):
                            raise ValueError(
                                f"Conflicting sparse measurement values for field {name!r}: {previous!r} vs {value!r}."
                            )
                target = columns.get(name)
                if target is None:
                    if len(unique) == len(row_domain):
                        columns[name] = selected.copy()
                    else:
                        target = np.full(len(row_domain), missing_cell, dtype=object)
                        target[unique] = selected
                        columns[name] = target
                    continue
                previous = target[unique]
                overlap = (
                    np.ones(len(previous), dtype=bool)
                    if not target.dtype.hasobject
                    and missing_cell is MEASUREMENT_SPARSE_CELL
                    else np.fromiter(
                        (
                            not is_structural_missing_measurement_cell(value)
                            and value is not missing_cell
                            for value in previous
                        ),
                        dtype=bool,
                        count=len(previous),
                    )
                )
                if values_equal is not None or not equal(
                    previous[overlap], selected[overlap]
                ):
                    for left, right in zip(
                        previous[overlap], selected[overlap], strict=True
                    ):
                        if not equal(left, right):
                            raise ValueError(
                                f"Conflicting sparse measurement values for field {name!r}: {left!r} vs {right!r}."
                            )
                if target.dtype != selected.dtype:
                    target = target.astype(object)
                    columns[name] = target
                target[unique] = selected
        columns = {
            name: columns.get(
                name, np.full(len(row_domain), missing_cell, dtype=object)
            )
            for name in names
        }
        return cls(
            MappingProxyType(columns),
            fields=fields,
            declared_object_measurement_domain_covered=(
                declared_object_measurement_domain_covered
            ),
            missing_cell=missing_cell,
            object_row_identity=ColumnarRows.common_object_row_identity(batches),
        )

    def __iter__(self):
        yield from self.iter_row_mappings()

    def __getitem__(
        self, row_index: int | slice
    ) -> Mapping[str, object] | tuple[Mapping[str, object], ...]:
        if not isinstance(row_index, (int, slice)):
            raise TypeError(
                f"{type(self).__name__} indices must be integers or slices, got "
                f"{type(row_index).__name__}."
            )
        return self.row_mappings()[row_index]

    def iter_row_mappings(self):
        columns = self.columns
        for row_index in range(len(self)):
            yield {
                field_name: value
                for field_name, values in columns.items()
                for value in (values[row_index],)
                if not is_structural_missing_measurement_cell(value)
            }

    def row_mappings(self) -> tuple[Mapping[str, object], ...]:
        return tuple(self)


def coalesced_sparse_measurement_row_mappings(
    row_mappings: Sequence[Mapping[str, object]],
    *,
    missing_cell: object = MEASUREMENT_SPARSE_CELL,
) -> tuple[Mapping[str, object], ...]:
    """Merge sparse feature fragments that share the same row-axis identity."""
    if not row_mappings:
        return ()
    identity_fields = tuple(
        field.value
        for field in MeasurementRowAxisField
        if any(field.value in row for row in row_mappings)
    )
    if not identity_fields:
        return tuple(row_mappings)

    coalesced: dict[tuple[tuple[str, object], ...], dict[str, object]] = {}
    order: list[tuple[tuple[str, object], ...]] = []
    passthrough_index = 0
    for row in row_mappings:
        identity = tuple(
            (field_name, row[field_name])
            for field_name in identity_fields
            if field_name in row
            and not is_structural_missing_measurement_cell(row[field_name])
        )
        if not identity:
            identity = (("__row_index__", passthrough_index),)
            passthrough_index += 1
        merged = coalesced.get(identity)
        if merged is None:
            merged = {}
            coalesced[identity] = merged
            order.append(identity)
        for field_name, value in row.items():
            if value is missing_cell or is_structural_missing_measurement_cell(value):
                continue
            existing = merged.get(field_name, missing_cell)
            if (
                existing is not missing_cell
                and not is_structural_missing_measurement_cell(existing)
                and not _measurement_sparse_cell_values_equal(existing, value)
            ):
                raise ValueError(
                    "Conflicting sparse measurement values for row identity "
                    f"{identity!r}, field {field_name!r}: {existing!r} vs {value!r}."
                )
            merged[field_name] = value
    return tuple(MappingProxyType(coalesced[identity]) for identity in order)


def _measurement_sparse_cell_values_equal(left: object, right: object) -> bool:
    """Return scalar truth for equality without treating arrays as ambiguous."""
    if left is right:
        return True
    try:
        if np.array_equal(
            np.asarray(left),
            np.asarray(right),
            equal_nan=True,
        ):
            return True
    except (TypeError, ValueError):
        pass
    try:
        equality = left == right
    except (TypeError, ValueError):
        return False
    if isinstance(equality, bool):
        return equality
    if hasattr(equality, "all"):
        try:
            return bool(equality.all())
        except (TypeError, ValueError):
            return False
    try:
        return bool(equality)
    except (TypeError, ValueError):
        return False
