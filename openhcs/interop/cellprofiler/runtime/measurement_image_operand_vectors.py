from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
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


def _row_field_text(
    row_mapping: Mapping[str, RuntimeCallableArgument],
    field_name: str,
    missing_label: str,
) -> str:
    value = row_mapping.get(field_name)
    return str(value) if value else missing_label


def _operand_row_source_text(
    table_name: str,
    row_mapping: Mapping[str, RuntimeCallableArgument],
) -> str:
    row_axis = MeasurementRowAxisField.SLICE_INDEX
    return (
        f"{table_name}:"
        f"{_row_field_text(row_mapping, MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, '<none>')}:"
        f"{_row_field_text(row_mapping, MeasurementRowAxisField.FEATURE_NAME.value, '<wide>')}:"
        f"{row_axis.value}="
        f"{_row_field_text(row_mapping, row_axis.value, '<none>')}"
    )


def _measurement_image_operand_axis_field(
    measurement_tables: tuple[MeasurementTable, ...],
) -> MeasurementRowAxisField | None:
    """Resolve the row-axis field for image-level CalculateMath operands."""
    if not measurement_tables:
        return None
    axis = MeasurementRowAxisField.SLICE_INDEX
    declarations = tuple(
        axis.value in {field.name for field in table.rows.fields}
        for table in measurement_tables
    )
    if all(declarations):
        return axis
    if not any(declarations):
        return None
    raise ValueError(
        f"Image-level measurement table schemas disagree about the "
        f"{axis.value!r} axis."
    )


def _axis_scope_measurement_tables(
    adapter: CellProfilerRuntimeAdapter,
    feature_name: str,
    *,
    group_key: str | None = None,
) -> tuple[MeasurementTable, ...]:
    """Return declared image-measurement inputs that carry the feature."""
    query = MeasurementFeatureQuery(
        feature_name,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    )
    source_records = adapter.declared_measurement_input_records(
        group_key=group_key,
        match_group=False,
    )
    if not source_records:
        raise ValueError(
            f"Image feature {query.feature_name!r} requires a declared "
            "MeasurementsArtifactType runtime input."
        )
    return tuple(
        table
        for record in source_records
        for table in (cast(MeasurementTable, record.data),)
        if (
            query.table_may_carry_feature(table)
            or query.optional_value_index((table,)) is not None
        )
    )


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
            measurement_tables=_axis_scope_measurement_tables(
                adapter,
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
        matched: list[tuple[Mapping[str, RuntimeCallableArgument], float, str]] = []
        query = self.query
        axis_name = MeasurementRowAxisField.SLICE_INDEX.value
        for table in self.measurement_tables:
            declared_fields = {field.name for field in table.rows.fields}
            declares_slice_axis = axis_name in declared_fields
            for row in measurement_rows((table,)):
                row_mapping = measurement_row_mapping(row)
                if measurement_row_has_object_identity(row_mapping):
                    continue
                value = query.row_value(row)
                if value is None:
                    continue
                row_has_slice_axis = axis_name in row_mapping
                if declared_fields and row_has_slice_axis is not declares_slice_axis:
                    raise ValueError(
                        f"Measurement table {table.name!r} rows disagree with its "
                        "declared slice_index schema."
                    )
                matched.append(
                    (
                        row_mapping,
                        float(value),
                        _operand_row_source_text(table.name, row_mapping),
                    )
                )
        if not matched:
            raise ValueError(
                f"Measurement feature {self.feature_name!r} has no declared rows."
            )
        if _measurement_image_operand_axis_field(self.measurement_tables) is None:
            return None

        rows_by_slice: dict[int, list[tuple[float, str]]] = {}
        for row_mapping, value, source in matched:
            raw_slice = row_mapping.get(axis_name)
            if raw_slice in (None, ""):
                raise ValueError(f"Measurement row does not declare axis {axis_name!r}.")
            rows_by_slice.setdefault(int(float(raw_slice)), []).append((value, source))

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
                    f"one scalar value. Sources: {[source for _, source in rows]!r}."
                )
            slice_values.append(np.asarray(rows[0][0], dtype=float))
        return tuple(slice_values)
