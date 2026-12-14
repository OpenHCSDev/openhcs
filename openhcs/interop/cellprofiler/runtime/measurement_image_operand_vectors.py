from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import cast

import numpy as np
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.measurements.measurement_row_materialization import measurement_rows
from arraypipe.measurements.measurement_row_values import measurement_row_has_object_identity
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
)
from arraypipe.payload.runtime_tabular_values import measurement_row_mapping
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter


@dataclass(frozen=True, slots=True)
class MeasurementImageOperandRow:
    """One image-level measurement row accepted by a CalculateMath operand."""

    row_mapping: Mapping[str, RuntimeCallableArgument]
    value: float
    source: str

    @classmethod
    def from_mapping(
        cls,
        *,
        table_name: str,
        row_mapping: Mapping[str, RuntimeCallableArgument],
        value: float,
    ) -> MeasurementImageOperandRow:
        return cls(
            row_mapping=row_mapping,
            value=value,
            source=cls.source_text(table_name, row_mapping),
        )

    @staticmethod
    def source_text(
        table_name: str,
        row_mapping: Mapping[str, RuntimeCallableArgument],
    ) -> str:
        row_axis = MeasurementRowAxisField.SLICE_INDEX
        return (
            f"{table_name}:"
            f"{MeasurementImageOperandRow.field_text(row_mapping, MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, '<none>')}:"
            f"{MeasurementImageOperandRow.field_text(row_mapping, MeasurementRowAxisField.FEATURE_NAME.value, '<wide>')}:"
            f"{row_axis.value}="
            f"{MeasurementImageOperandRow.field_text(row_mapping, row_axis.value, '<none>')}"
        )

    @staticmethod
    def field_text(
        row_mapping: Mapping[str, RuntimeCallableArgument],
        field_name: str,
        missing_label: str,
    ) -> str:
        if field_name not in row_mapping:
            return missing_label
        value = row_mapping[field_name]
        if not value:
            return missing_label
        return str(value)

    def has_axis(self, axis: MeasurementRowAxisField) -> bool:
        return axis.value in self.row_mapping and self.row_mapping[axis.value] not in (
            None,
            "",
        )

    def axis_value(self, axis: MeasurementRowAxisField) -> int:
        if not self.has_axis(axis):
            raise ValueError(f"Measurement row does not declare axis {axis.value!r}.")
        return int(float(self.row_mapping[axis.value]))


@dataclass(frozen=True, slots=True)
class MeasurementImageOperandAxisResolution:
    """Explicit row-axis authority for image-level CalculateMath operands."""

    measurement_tables: tuple[MeasurementTable, ...]

    def axis_field(self) -> MeasurementRowAxisField | None:
        if not self.measurement_tables:
            return None
        axis = MeasurementRowAxisField.SLICE_INDEX
        declarations = tuple(
            axis.value in {field.name for field in table.rows.fields}
            for table in self.measurement_tables
        )
        if all(declarations):
            return axis
        if not any(declarations):
            return None
        raise ValueError(
            f"Image-level measurement table schemas disagree about the "
            f"{axis.value!r} axis."
        )


MeasurementImageOperandRowsBySlice = Mapping[
    int,
    tuple[MeasurementImageOperandRow, ...],
]


@dataclass(frozen=True, slots=True)
class _RuntimeImageMeasurementTables:
    """Resolve visible image-measurement tables from one runtime adapter."""

    adapter: CellProfilerRuntimeAdapter

    def axis_scope_tables(
        self,
        feature_name: str,
        *,
        group_key: str | None = None,
    ) -> tuple[MeasurementTable, ...]:
        """Return declared image-measurement inputs that carry the feature."""
        query = MeasurementFeatureQuery(
            feature_name,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )
        return self.feature_tables(
            query,
            group_key=group_key,
            match_group=False,
        )

    def feature_tables(
        self,
        query: MeasurementFeatureQuery,
        *,
        group_key: str | None,
        match_group: bool,
    ) -> tuple[MeasurementTable, ...]:
        """Return visible image-measurement tables that may carry one feature."""
        source_records = self.adapter.declared_measurement_input_records(
            group_key=group_key,
            match_group=match_group,
        )
        if not source_records:
            raise ValueError(
                f"Image feature {query.feature_name!r} requires a declared "
                "MeasurementsArtifactType runtime input."
            )
        table_records = []
        for record in source_records:
            table = cast(MeasurementTable, record.data)
            if (
                query.table_may_carry_feature(table)
                or query.optional_value_index((table,)) is not None
            ):
                table_records.append((record, table))

        return tuple(table for _record, table in table_records)


@dataclass(frozen=True, slots=True)
class MeasurementImageOperandVectorResolution:
    """Resolve image-level CalculateMath operands into slice-aligned values."""

    measurement_tables: tuple[MeasurementTable, ...]
    feature_name: str

    @classmethod
    def from_runtime_feature(
        cls,
        adapter: CellProfilerRuntimeAdapter,
        feature_name: str,
        *,
        group_key: str | None = None,
    ) -> MeasurementImageOperandVectorResolution:
        """Build an image-operand resolver from runtime measurement tables."""
        return cls(
            measurement_tables=_RuntimeImageMeasurementTables(
                adapter
            ).axis_scope_tables(
                feature_name,
                group_key=group_key,
            ),
            feature_name=feature_name,
        )

    @property
    def query(self) -> MeasurementFeatureQuery:
        return MeasurementFeatureQuery(
            self.feature_name,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )

    def resolve(self) -> tuple[np.ndarray, ...] | None:
        rows = self.matching_rows()
        if not rows:
            raise ValueError(
                f"Measurement feature {self.feature_name!r} has no declared rows."
            )
        row_axis = MeasurementImageOperandAxisResolution(
            self.measurement_tables
        ).axis_field()
        if row_axis is None:
            return None
        return self.slice_values(
            self.index_rows_by_slice(rows),
        )

    def matching_rows(self) -> tuple[MeasurementImageOperandRow, ...]:
        matched: list[MeasurementImageOperandRow] = []
        query = self.query
        for table in self.measurement_tables:
            declared_fields = {field.name for field in table.rows.fields}
            declares_slice_axis = (
                MeasurementRowAxisField.SLICE_INDEX.value in declared_fields
            )
            for row in measurement_rows((table,)):
                row_mapping = measurement_row_mapping(row)
                if measurement_row_has_object_identity(row_mapping):
                    continue
                value = query.row_value(row)
                if value is None:
                    continue
                row_has_slice_axis = (
                    MeasurementRowAxisField.SLICE_INDEX.value in row_mapping
                )
                if declared_fields and row_has_slice_axis is not declares_slice_axis:
                    raise ValueError(
                        f"Measurement table {table.name!r} rows disagree with its "
                        "declared slice_index schema."
                    )
                matched.append(
                    MeasurementImageOperandRow.from_mapping(
                        table_name=table.name,
                        row_mapping=row_mapping,
                        value=float(value),
                    )
                )
        return tuple(matched)

    def index_rows_by_slice(
        self,
        rows: tuple[MeasurementImageOperandRow, ...],
    ) -> MeasurementImageOperandRowsBySlice:
        row_axis = MeasurementRowAxisField.SLICE_INDEX
        rows_by_slice: dict[int, list[MeasurementImageOperandRow]] = {}
        for row in rows:
            slice_index = row.axis_value(row_axis)
            slice_rows = rows_by_slice.get(slice_index)
            if slice_rows is None:
                slice_rows = []
                rows_by_slice[slice_index] = slice_rows
            slice_rows.append(row)
        return MappingProxyType(
            {
                slice_index: tuple(slice_rows)
                for slice_index, slice_rows in rows_by_slice.items()
            }
        )

    def slice_values(
        self,
        rows_by_slice: MeasurementImageOperandRowsBySlice,
    ) -> tuple[np.ndarray, ...]:
        expected_indices = set(range(len(rows_by_slice)))
        if set(rows_by_slice) != expected_indices:
            raise ValueError(
                f"Measurement feature {self.feature_name!r} has non-contiguous "
                f"slice_index projection values {sorted(rows_by_slice)}; "
                f"expected {sorted(expected_indices)}."
            )

        slice_values: list[np.ndarray] = []
        for slice_index in range(len(expected_indices)):
            rows = rows_by_slice[slice_index]
            if len(rows) != 1:
                raise ValueError(
                    f"Measurement feature {self.feature_name!r} resolved to "
                    f"{len(rows)} values on slice {slice_index}; expected exactly "
                    f"one scalar value. Sources: {[row.source for row in rows]!r}."
                )
            slice_values.append(np.asarray(rows[0].value, dtype=float))
        return tuple(slice_values)
