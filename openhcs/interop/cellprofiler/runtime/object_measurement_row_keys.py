from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass

from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.measurement_row_values import measurement_object_label
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.steps.function_runtime import RuntimeCallableArgument

ObjectMeasurementAxisKey = tuple[RuntimeCallableArgument, ...]


ObjectMeasurementIdSet = tuple[int, ...]


ObjectMeasurementIdsByAxis = dict[ObjectMeasurementAxisKey, ObjectMeasurementIdSet]


ObjectMeasurementConcreteRowKey = tuple[int, ObjectMeasurementAxisKey]


ObjectMeasurementSliceRowKeys = list[tuple[int, ObjectMeasurementAxisKey]]


ObjectMeasurementProjectedRowKey = tuple[
    int | None, tuple[RuntimeCallableArgument, ...]
]


ObjectMeasurementProjectedRowKeysTuple = tuple[ObjectMeasurementProjectedRowKey, ...]


ObjectMeasurementPresentRowKey = tuple[int, tuple[RuntimeCallableArgument, ...]]


ObjectMeasurementPresentRowKeySet = set[ObjectMeasurementPresentRowKey]


@dataclass(frozen=True)
class ObjectMeasurementRowIdentityProjectionResult:
    """Rows plus their nominal object/axis identity after projection."""

    rows: ColumnarRows
    row_keys: ObjectMeasurementProjectedRowKeys
    measured_row_keys: ObjectMeasurementProjectedRowKeys
    axis_keys: tuple[tuple[RuntimeCallableArgument, ...], ...]

    def within_axis_domain(
        self,
        *,
        axis_keys: Sequence[tuple[RuntimeCallableArgument, ...]],
        object_ids_by_axis: ObjectMeasurementIdsByAxis,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        """Return projected rows constrained to the required object/axis domain."""
        required_row_keys = set(
            ObjectMeasurementProjectedRowKeys.required_axis_domain(
                axis_keys,
                object_ids_by_axis,
            )
        )
        if self.rows.row_count() != len(self.row_keys):
            raise ValueError(
                "Projected measurement row count must match its row-key count."
            )
        selected_indices = tuple(
            row_index
            for row_index, row_key in enumerate(self.row_keys)
            if self.row_key_is_within_axis_domain(row_key, required_row_keys)
        )
        measured_row_keys = tuple(
            row_key
            for row_key in self.measured_row_keys
            if self.row_key_is_within_axis_domain(row_key, required_row_keys)
        )
        return ObjectMeasurementRowIdentityProjectionResult(
            rows=MeasurementProjectedColumnarRows.from_columnar_rows(
                self.rows,
                row_indices=selected_indices,
                declared_object_measurement_domain_covered=(
                    self.rows.covers_declared_object_measurement_domain
                ),
                object_row_identity=self.rows.object_row_identity,
            ),
            row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(
                    self.row_keys.entries[row_index] for row_index in selected_indices
                )
            ),
            measured_row_keys=ObjectMeasurementProjectedRowKeys(measured_row_keys),
            axis_keys=self.axis_keys,
        )

    @staticmethod
    def row_key_is_within_axis_domain(
        row_key: ObjectMeasurementProjectedRowKey,
        required_row_keys: set[ObjectMeasurementConcreteRowKey],
    ) -> bool:
        """Return whether a projected row key belongs to the required domain."""
        object_id, axis_key = row_key
        return object_id is None or (object_id, axis_key) in required_row_keys

    def ordered_rows(
        self,
        *,
        object_ids: Sequence[int],
        axis_keys: Sequence[tuple[RuntimeCallableArgument, ...]],
        rows: ColumnarRows | None = None,
        row_keys: ObjectMeasurementProjectedRowKeys | None = None,
    ) -> ColumnarRows:
        """Return exact columnar rows in dense object/axis order."""
        ordered_rows = self.rows if rows is None else rows
        ordered_row_keys = self.row_keys if row_keys is None else row_keys
        object_order = {object_id: index for index, object_id in enumerate(object_ids)}
        axis_order = {axis_key: index for index, axis_key in enumerate(axis_keys)}
        if ordered_rows.row_count() != len(ordered_row_keys):
            raise ValueError(
                "Projected measurement row count must match its row-key count."
            )
        if len(set(ordered_row_keys)) != len(ordered_row_keys):
            raise ValueError(
                "Object measurement rows contain duplicate declared row identities."
            )
        ordered_indices = tuple(
            row_index
            for row_index, _row_key in sorted(
                enumerate(ordered_row_keys),
                key=lambda item: self.row_order_key(
                    item[1],
                    object_order=object_order,
                    axis_order=axis_order,
                ),
            )
        )
        return MeasurementProjectedColumnarRows.from_columnar_rows(
            ordered_rows,
            row_indices=ordered_indices,
            declared_object_measurement_domain_covered=(
                ordered_rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=ordered_rows.object_row_identity,
        )

    @staticmethod
    def row_order_key(
        row_key: tuple[int | None, tuple[RuntimeCallableArgument, ...]],
        *,
        object_order: Mapping[int, int],
        axis_order: Mapping[tuple[RuntimeCallableArgument, ...], int],
    ) -> tuple[int, int]:
        """Return the exact declared ordering key for one measurement row."""
        object_id, axis_key = row_key
        if axis_key not in axis_order:
            raise ValueError(
                f"Object measurement row axis {axis_key!r} is not declared."
            )
        if object_id is None or object_id not in object_order:
            raise ValueError(
                f"Object measurement row identity {object_id!r} is not declared."
            )
        return (axis_order[axis_key], object_order[object_id])


@dataclass(frozen=True)
class ObjectMeasurementProjectedRowKeys:
    """Projected object-row keys with aggregate diagnostics."""

    entries: ObjectMeasurementProjectedRowKeysTuple

    def __iter__(self):
        return iter(self.entries)

    def __len__(self) -> int:
        return len(self.entries)

    def __bool__(self) -> bool:
        return bool(self.entries)

    def max_object_id_or_none(self) -> int | None:
        object_ids = tuple(
            object_id for object_id, _axis_key in self.entries if object_id is not None
        )
        if not object_ids:
            return None
        return max(object_ids)

    def has_object_ids(self) -> bool:
        """Return whether any projected row has object identity."""
        return any(object_id is not None for object_id, _axis_key in self.entries)

    def axis_keys(self) -> tuple[tuple[RuntimeCallableArgument, ...], ...]:
        """Return ordered unique measurement-axis keys represented by entries."""
        return tuple(dict.fromkeys(axis_key for _object_id, axis_key in self.entries))

    def present_in(
        self,
        required_row_keys: ObjectMeasurementPresentRowKeySet,
    ) -> ObjectMeasurementPresentRowKeySet:
        """Return present concrete row keys constrained to a required domain."""
        present_row_keys: ObjectMeasurementPresentRowKeySet = set()
        for object_id, axis_key in self.entries:
            if object_id is None:
                continue
            row_key = (object_id, axis_key)
            if row_key not in required_row_keys:
                continue
            present_row_keys.add(row_key)
            if len(present_row_keys) == len(required_row_keys):
                break
        return present_row_keys

    @staticmethod
    def required_axis_domain(
        axis_keys: Sequence[tuple[RuntimeCallableArgument, ...]],
        object_ids_by_axis: ObjectMeasurementIdsByAxis,
    ) -> ObjectMeasurementSliceRowKeys:
        """Return required row keys for a dense object/axis domain."""
        return [
            (object_id, axis_key)
            for axis_key in axis_keys
            for object_id in object_ids_by_axis[axis_key]
        ]

    @staticmethod
    def object_ids_from_axis_domain(
        object_ids_by_axis: ObjectMeasurementIdsByAxis,
    ) -> tuple[int, ...]:
        """Return all object IDs represented by an axis-keyed object domain."""
        return tuple(
            sorted(
                {
                    object_id
                    for axis_object_ids in object_ids_by_axis.values()
                    for object_id in axis_object_ids
                }
            )
        )

    def missing_from_axis_domain(
        self,
        axis_keys: Sequence[tuple[RuntimeCallableArgument, ...]],
        object_ids_by_axis: ObjectMeasurementIdsByAxis,
    ) -> ObjectMeasurementSliceRowKeys:
        """Return required row keys not already represented by projected keys."""
        required_row_keys = self.required_axis_domain(axis_keys, object_ids_by_axis)
        present_row_keys = self.present_in(set(required_row_keys))
        return [
            row_key for row_key in required_row_keys if row_key not in present_row_keys
        ]

    def appended(
        self,
        entries: Sequence[ObjectMeasurementProjectedRowKey],
    ) -> ObjectMeasurementProjectedRowKeys:
        """Return keys with appended completion entries."""
        return ObjectMeasurementProjectedRowKeys((*self.entries, *tuple(entries)))


@dataclass(frozen=True)
class ObjectMeasurementRowOrdinalProjectionState:
    """Declared source-label to row-ordinal mapping for compact projection."""

    ordinal_by_axis_label: Mapping[
        tuple[RuntimeCallableArgument, ...],
        Mapping[int, int],
    ]

    def ordinal_for_declared_object(
        self,
        row_mapping: Mapping[str, RuntimeCallableArgument],
        *,
        axis_key: tuple[RuntimeCallableArgument, ...],
        object_id_field: str,
    ) -> int:
        """Return the ordinal declared for one source object and measurement axis."""
        source_object_id = measurement_object_label(
            row_mapping,
            object_id_field=object_id_field,
        )
        if source_object_id is None:
            raise ValueError(
                "Declared row-ordinal projection requires a source object ID."
            )
        if axis_key not in self.ordinal_by_axis_label:
            raise ValueError(
                f"Row-ordinal projection axis {axis_key!r} is not declared."
            )
        ordinal_by_label = self.ordinal_by_axis_label[axis_key]
        if source_object_id not in ordinal_by_label:
            raise ValueError(
                f"Source object {source_object_id} is absent from the declared "
                f"row-ordinal domain for axis {axis_key!r}."
            )
        return ordinal_by_label[source_object_id]
