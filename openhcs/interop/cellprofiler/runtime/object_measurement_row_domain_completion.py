"""Domain-completion and missing-value projection mixin for CellProfiler object rows."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import replace
from typing import ClassVar

from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import (
    MissingObjectMeasurementValuePolicy,
    MissingObjectMeasurementValueStrategy,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_completion import (
    CellProfilerModuleAuthority,
    MeasurementObjectRowIdentityProjectionStrategy,
    ObjectMeasurementRowCompletionSchema,
    ObjectMeasurementRowPolicyContract,
)
from openhcs.interop.cellprofiler.runtime.object_measurement_row_keys import (
    ObjectMeasurementIdsByAxis,
    ObjectMeasurementProjectedRowKeys,
    ObjectMeasurementRowIdentityProjectionResult,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)


class CellProfilerObjectDomainCompletionMixin(
    CellProfilerModuleAuthority,
    ObjectMeasurementRowPolicyContract,
):
    """Object-domain row padding, identity projection, and missing-value policy."""

    row_identity: ClassVar[MeasurementObjectRowIdentity] = (
        MeasurementObjectRowIdentity.LABEL_ID
    )
    missing_value_policy: ClassVar[MissingObjectMeasurementValuePolicy] = (
        MissingObjectMeasurementValuePolicy.NAN
    )

    @abstractmethod
    def object_identity_for_rows(
        self,
        rows: ColumnarRows,
        *,
        label_payload: RuntimeCallableArgument,
    ) -> MeasurementObjectRowIdentity:
        """Return row identity for the concrete rows emitted by a module."""

    @abstractmethod
    def row_identity_axis_fields(
        self,
        axis_fields: Sequence[str],
        *,
        label_payload: RuntimeCallableArgument | None = None,
    ) -> tuple[str, ...]:
        """Return row-axis fields that partition object-row identity."""

    def retains_unmeasured_compact_row_for_schema(
        self,
        schema: ObjectMeasurementRowCompletionSchema,
    ) -> bool:
        """Return whether compact row projection should keep an unmeasured row."""
        del schema
        return True

    def _required_object_ids_for_axis(
        self,
        *,
        label_payload: RuntimeCallableArgument,
        projected_rows: ColumnarRows,
        object_identity: MeasurementObjectRowIdentity,
        object_id_field: str,
        axis_fields: Sequence[str],
        axis_key: tuple[RuntimeCallableArgument, ...],
    ) -> tuple[int, ...]:
        """Return object row IDs required by this policy for one measurement axis."""
        del projected_rows, object_id_field
        schema = ObjectMeasurementRowCompletionSchema.for_completion_fields(
            object_id_field=MeasurementRowAxisField.OBJECT_LABEL.value,
            axis_fields=axis_fields,
        )
        return schema.object_ids_for_axis(
            label_payload=label_payload,
            object_identity=object_identity,
            axis_key=axis_key,
        )

    def _required_object_ids_by_axis(
        self,
        *,
        label_payload: RuntimeCallableArgument,
        projection: ObjectMeasurementRowIdentityProjectionResult,
        object_identity: MeasurementObjectRowIdentity,
        object_id_field: str,
        axis_fields: Sequence[str],
        axis_keys: Sequence[tuple[RuntimeCallableArgument, ...]],
    ) -> ObjectMeasurementIdsByAxis:
        """Return required object row IDs for every measurement axis."""
        schema = ObjectMeasurementRowCompletionSchema.for_completion_fields(
            object_id_field=object_id_field, axis_fields=axis_fields
        )
        object_ids_by_label_axis: dict[object, tuple[int, ...]] = {}
        object_ids_by_axis: ObjectMeasurementIdsByAxis = {}
        for axis_key in axis_keys:
            label_axis_key = schema.label_domain_axis_key(
                label_payload=label_payload, axis_key=axis_key
            )
            object_ids = object_ids_by_label_axis.get(label_axis_key)
            if object_ids is None:
                object_ids = self._required_object_ids_for_axis(
                    label_payload=label_payload,
                    projected_rows=projection.rows,
                    object_identity=object_identity,
                    object_id_field=object_id_field,
                    axis_fields=axis_fields,
                    axis_key=axis_key,
                )
                object_ids_by_label_axis[label_axis_key] = object_ids
            object_ids_by_axis[axis_key] = object_ids
        return object_ids_by_axis

    def complete_rows(
        self,
        rows: ColumnarRows,
        *,
        label_payload: RuntimeCallableArgument,
    ) -> ColumnarRows:
        """Pad per-object measurement rows across this policy's object domain."""
        if rows.covers_declared_object_measurement_domain and (
            self.object_identity_for_rows(rows, label_payload=label_payload).is_label_id
        ):
            return rows
        rows.validate_fields()
        object_identity = self.object_identity_for_rows(
            rows, label_payload=label_payload
        )
        schema = self._completion_schema(
            rows,
            label_payload=label_payload,
        )
        completed_rows = self._already_complete_dense_domain_rows(
            rows,
            schema=schema,
            object_identity=object_identity,
            label_payload=label_payload,
        )
        if completed_rows is not None:
            return self._complete_object_domain_rows(
                completed_rows,
                object_identity=object_identity,
            )
        projection = self.project_completion_rows(
            rows,
            schema,
            object_identity,
            label_payload=label_payload,
        )
        projected_rows = projection.rows
        if self._projected_rows_have_no_object_ids(projection):
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows.row_mappings(),
                fields=projected_rows.fields,
                object_row_identity=object_identity,
            )
        axis_keys = self._completion_axis_keys(
            schema, projection, label_payload=label_payload
        )
        object_ids_by_axis = self._required_object_ids_by_axis(
            label_payload=label_payload,
            projection=projection,
            object_identity=object_identity,
            object_id_field=schema.object_id_field,
            axis_fields=schema.axis_fields,
            axis_keys=axis_keys,
        )
        object_ids = ObjectMeasurementProjectedRowKeys.object_ids_from_axis_domain(
            object_ids_by_axis
        )
        if not object_ids:
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows.row_mappings(),
                fields=projected_rows.fields,
                object_row_identity=object_identity,
            )
        bounded_projection = projection.within_axis_domain(
            axis_keys=axis_keys, object_ids_by_axis=object_ids_by_axis
        )
        missing_row_keys = bounded_projection.row_keys.missing_from_axis_domain(
            axis_keys, object_ids_by_axis
        )
        if not missing_row_keys:
            return self._complete_object_domain_rows(
                bounded_projection.ordered_rows(
                    object_ids=object_ids, axis_keys=axis_keys
                ),
                object_identity=object_identity,
            )
        missing_projection_rows = schema.missing_columnar_rows(
            missing_row_keys=missing_row_keys,
            label_payload=label_payload,
            row_policy=self,
            object_row_identity=object_identity,
        )
        completed_projection_rows = ConcatenatedColumnarRows(
            (bounded_projection.rows, missing_projection_rows)
        )
        return self._complete_object_domain_rows(
            bounded_projection.ordered_rows(
                rows=completed_projection_rows,
                row_keys=bounded_projection.row_keys.appended(missing_row_keys),
                object_ids=object_ids,
                axis_keys=axis_keys,
            ),
            object_identity=object_identity,
        )

    def _complete_object_domain_rows(
        self,
        rows: ColumnarRows,
        *,
        object_identity: MeasurementObjectRowIdentity,
    ) -> ColumnarRows:
        """Return rows marked as covering this policy's declared object domain."""
        if (
            rows.covers_declared_object_measurement_domain
            and rows.object_row_identity is object_identity
        ):
            return rows
        return MeasurementProjectedColumnarRows.from_columnar_rows(
            rows,
            row_indices=None,
            declared_object_measurement_domain_covered=True,
            object_row_identity=object_identity,
        )

    def _already_complete_dense_domain_rows(
        self,
        rows: ColumnarRows,
        *,
        schema: ObjectMeasurementRowCompletionSchema,
        object_identity: MeasurementObjectRowIdentity,
        label_payload: RuntimeCallableArgument,
    ) -> ColumnarRows | None:
        """Return rows unchanged when they already exactly cover the dense domain."""
        if not object_identity.is_label_id or not rows.row_count():
            return None
        row_keys: list[tuple[int, tuple[RuntimeCallableArgument, ...]]] = []
        axis_keys: list[tuple[RuntimeCallableArgument, ...]] = []
        for row_mapping in rows.iter_row_mappings():
            bound_row = schema.for_row(row_mapping)
            object_id = bound_row.object_label()
            if object_id is None:
                return None
            axis_key = bound_row.axis_key()
            row_keys.append((object_id, axis_key))
            if axis_key not in axis_keys:
                axis_keys.append(axis_key)
        object_ids_by_axis = {
            axis_key: schema.object_ids_for_axis(
                label_payload=label_payload,
                object_identity=object_identity,
                axis_key=axis_key,
            )
            for axis_key in axis_keys
        }
        if any(not object_ids for object_ids in object_ids_by_axis.values()):
            return None
        required_row_keys = ObjectMeasurementProjectedRowKeys.required_axis_domain(
            tuple(axis_keys), object_ids_by_axis
        )
        if tuple(row_keys) != tuple(required_row_keys):
            return None
        return rows

    def _completion_schema(
        self,
        rows: ColumnarRows,
        *,
        label_payload: RuntimeCallableArgument,
    ) -> ObjectMeasurementRowCompletionSchema:
        """Return row-completion schema after policy-specific identity projection."""
        schema = ObjectMeasurementRowCompletionSchema.from_fields(rows.fields)
        identity_axis_fields = self.row_identity_axis_fields(
            schema.axis_fields, label_payload=label_payload
        )
        return replace(schema, axis_fields=identity_axis_fields)

    def project_completion_rows(
        self,
        rows: ColumnarRows,
        schema: ObjectMeasurementRowCompletionSchema,
        object_identity: MeasurementObjectRowIdentity,
        *,
        label_payload: RuntimeCallableArgument,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        """Project emitted rows into this policy's object identity domain."""
        del label_payload
        projection = MeasurementObjectRowIdentityProjectionStrategy.for_enum_member(
            object_identity
        ).project_rows(rows, schema, self)
        CellProfilerRuntimeProfileLogger.log_module_profile(
            "object_measurement_row_identity_projection",
            0.0,
            policy=type(self).__name__,
            object_identity=object_identity.value,
            rows=rows.row_count(),
            projected_rows=projection.rows.row_count(),
            axis_count=len(projection.axis_keys),
            max_object_id=projection.row_keys.max_object_id_or_none(),
        )
        return projection

    @staticmethod
    def _projected_rows_have_no_object_ids(
        projection: ObjectMeasurementRowIdentityProjectionResult,
    ) -> bool:
        return bool(projection.rows.row_count()) and (
            not projection.row_keys.has_object_ids()
        )

    def _completion_axis_keys(
        self,
        schema: ObjectMeasurementRowCompletionSchema,
        projection: ObjectMeasurementRowIdentityProjectionResult,
        *,
        label_payload: RuntimeCallableArgument,
    ) -> tuple[tuple[RuntimeCallableArgument, ...], ...]:
        """Return measurement axis keys used to complete missing object rows."""
        axis_keys = schema.axis_keys_for_label_payload(
            projection, label_payload=label_payload
        )
        if axis_keys:
            return axis_keys
        return ((),)

    def missing_measurement_value(
        self,
        *,
        object_id: int,
        label_payload: RuntimeCallableArgument,
        field_name: str,
        positive_label_extent: int | None = None,
    ) -> float:
        """Return the value to use for a missing object measurement field."""
        value_policy = MissingObjectMeasurementValuePolicy(
            type(self).missing_value_policy
        )
        strategy = MissingObjectMeasurementValueStrategy.for_enum_member(value_policy)
        return strategy.missing_value_for(
            object_id=object_id,
            label_payload=label_payload,
            field_name=field_name,
            positive_label_extent=positive_label_extent,
        )

    def missing_measurement_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: RuntimeCallableArgument,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]:
        """Return one missing field through one nominal strategy resolution."""
        if not isinstance(label_payload, ObjectLabelValue):
            raise TypeError(
                "Missing object-measurement values require an ObjectLabelValue, "
                f"got {type(label_payload).__name__}."
            )
        value_policy = MissingObjectMeasurementValuePolicy(
            type(self).missing_value_policy
        )
        return MissingObjectMeasurementValueStrategy.for_enum_member(
            value_policy
        ).missing_values(
            object_ids=object_ids,
            label_payload=label_payload,
            field_name=field_name,
            positive_label_extents=positive_label_extents,
        )
