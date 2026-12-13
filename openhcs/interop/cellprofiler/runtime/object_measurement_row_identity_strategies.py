from __future__ import annotations

from collections.abc import Mapping
from types import MappingProxyType

from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.measurement_row_values import is_structural_missing_measurement_cell
from arraypipe.measurements.measurement_rows_axis_projections import ColumnarRowColumnOverlay
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    MeasurementObjectRowIdentityProjectionStrategy,
    ObjectMeasurementRowCompletionSchema,
    ObjectMeasurementRowPolicyContract,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_keys import (
    ObjectMeasurementProjectedRowKey,
    ObjectMeasurementProjectedRowKeys,
    ObjectMeasurementRowIdentityProjectionResult,
    ObjectMeasurementSliceRowKeys,
)


class LabelIdMeasurementObjectRowIdentityProjectionStrategy(
    MeasurementObjectRowIdentityProjectionStrategy
):
    """Preserve label IDs as exported object-row identities."""

    object_identity = MeasurementObjectRowIdentity.LABEL_ID

    def object_ids_for_label_ids(self, label_ids: tuple[int, ...]) -> tuple[int, ...]:
        return label_ids

    def project_rows(
        self,
        rows: ColumnarRows,
        schema: ObjectMeasurementRowCompletionSchema,
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        row_mappings = rows.row_mappings()
        row_keys: list[ObjectMeasurementProjectedRowKey] = []
        measured_row_keys: list[ObjectMeasurementProjectedRowKey] = []
        metadata_fields = schema.metadata_fields
        for row_mapping in row_mappings:
            bound_row = schema.for_row(row_mapping)
            row_key = (
                bound_row.object_label(),
                bound_row.axis_key(),
            )
            row_keys.append(row_key)
            if row_key[0] is None:
                continue
            if row_policy.row_has_measured_object(
                row_mapping,
                metadata_fields=metadata_fields,
            ):
                measured_row_keys.append(row_key)
        projected_row_keys = ObjectMeasurementProjectedRowKeys(tuple(row_keys))
        return ObjectMeasurementRowIdentityProjectionResult(
            rows=rows,
            row_keys=projected_row_keys,
            measured_row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(measured_row_keys)
            ),
            axis_keys=projected_row_keys.axis_keys(),
        )


class CompactMeasurementObjectIdProjectionMixin(
    MeasurementObjectRowIdentityProjectionStrategy
):
    """Map source label IDs onto compact 1-based exported object IDs."""

    def object_ids_for_label_ids(self, label_ids: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(range(1, len(label_ids) + 1))


class RowOrdinalMeasurementObjectRowIdentityProjectionStrategy(
    CompactMeasurementObjectIdProjectionMixin,
):
    """Project measured objects into CP's compact row-ordinal identity."""

    object_identity = MeasurementObjectRowIdentity.ROW_ORDINAL

    def project_rows(
        self,
        rows: ColumnarRows,
        schema: ObjectMeasurementRowCompletionSchema,
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        projected_rows: list[Mapping[str, RuntimeCallableArgument]] = []
        projected_row_keys: ObjectMeasurementSliceRowKeys = []
        measured_projected_row_keys: ObjectMeasurementSliceRowKeys = []
        axis_keys: list[tuple[RuntimeCallableArgument, ...]] = []
        metadata_fields = schema.metadata_fields
        for row_mapping in rows.iter_row_mappings():
            bound_row = schema.for_row(row_mapping)
            object_id = bound_row.object_label()
            if object_id is None or object_id <= 0:
                raise ValueError(
                    "Row-ordinal projection requires every source row to declare a "
                    "positive object ID."
                )
            axis_key = bound_row.axis_key()
            axis_keys.append(axis_key)
            measured = row_policy.row_has_measured_object(
                row_mapping,
                metadata_fields=metadata_fields,
            )
            if not measured and not row_policy.retains_unmeasured_compact_row(
                row_mapping,
                schema=schema,
            ):
                continue
            projected_rows.append(row_mapping)
            projected_row_keys.append((object_id, axis_key))
            if measured:
                measured_projected_row_keys.append((object_id, axis_key))
        projected_axis_keys = tuple(dict.fromkeys(axis_keys))
        return ObjectMeasurementRowIdentityProjectionResult(
            rows=MeasurementSparseColumnarRows.from_rows(
                tuple(projected_rows),
                fields=rows.fields,
                declared_object_measurement_domain_covered=(
                    rows.covers_declared_object_measurement_domain
                    and len(projected_rows) == rows.row_count()
                ),
                object_row_identity=MeasurementObjectRowIdentity.ROW_ORDINAL,
            ),
            row_keys=ObjectMeasurementProjectedRowKeys(tuple(projected_row_keys)),
            measured_row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(measured_projected_row_keys)
            ),
            axis_keys=projected_axis_keys,
        )


class RowSequenceMeasurementObjectRowIdentityProjectionStrategy(
    CompactMeasurementObjectIdProjectionMixin,
):
    """Project each measured source row to its own compact row ordinal."""

    object_identity = MeasurementObjectRowIdentity.ROW_SEQUENCE

    def project_rows(
        self,
        rows: ColumnarRows,
        schema: ObjectMeasurementRowCompletionSchema,
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        ordinal_by_axis: dict[tuple[RuntimeCallableArgument, ...], int] = {}
        selected_indices: list[int] = []
        projected_object_ids: list[int] = []
        projected_row_keys: ObjectMeasurementSliceRowKeys = []
        measured_projected_row_keys: ObjectMeasurementSliceRowKeys = []
        axis_keys: list[tuple[RuntimeCallableArgument, ...]] = []
        row_count = rows.row_count()
        field_columns = {
            field_spec.name: rows.column_values(field_spec.name)
            for field_spec in rows.fields
        }
        metadata_fields = schema.metadata_fields
        measurement_columns = tuple(
            values
            for field_name, values in field_columns.items()
            if field_name not in metadata_fields
        )
        for row_index in range(row_count):
            axis_key = schema.axis_key_from_columns(rows, row_index)
            axis_keys.append(axis_key)
            measured = row_policy.measurement_values_have_result_payload(
                values[row_index] for values in measurement_columns
            )
            if not measured:
                row_mapping = {
                    field_name: value
                    for field_name, values in field_columns.items()
                    for value in (values[row_index],)
                    if not is_structural_missing_measurement_cell(value)
                }
                if not row_policy.retains_unmeasured_compact_row(
                    row_mapping,
                    schema=schema,
                ):
                    continue
            ordinal = (
                ordinal_by_axis[axis_key] if axis_key in ordinal_by_axis else 0
            ) + 1
            ordinal_by_axis[axis_key] = ordinal
            selected_indices.append(row_index)
            projected_object_ids.append(ordinal)
            projected_row_keys.append((ordinal, axis_key))
            if measured:
                measured_projected_row_keys.append((ordinal, axis_key))
        projected_rows = MeasurementProjectedColumnarRows.from_columnar_rows(
            rows,
            row_indices=selected_indices,
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
                and len(selected_indices) == row_count
            ),
            object_row_identity=MeasurementObjectRowIdentity.ROW_SEQUENCE,
        )
        return ObjectMeasurementRowIdentityProjectionResult(
            rows=MeasurementProjectedColumnarRows(
                ColumnarRowColumnOverlay(
                    projected_rows.columns,
                    MappingProxyType(
                        {schema.object_id_field: tuple(projected_object_ids)}
                    ),
                ),
                fields=rows.fields,
                object_row_identity=MeasurementObjectRowIdentity.ROW_SEQUENCE,
            ),
            row_keys=ObjectMeasurementProjectedRowKeys(tuple(projected_row_keys)),
            measured_row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(measured_projected_row_keys)
            ),
            axis_keys=tuple(dict.fromkeys(axis_keys)),
        )
