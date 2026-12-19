"""Object-measurement row identity and completion semantics."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType

from arraypipe.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
    measurement_object_label,
)
from arraypipe.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from arraypipe.measurements.measurement_rows_axis_projections import ColumnarRowColumnOverlay
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.label_measurement_contracts import LabelDomainAxisKeyProvider
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)

from openhcs.core.boundary_coercion import coerce_int
from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import MissingObjectMeasurementValuePolicy
from openhcs.interop.cellprofiler.runtime.object_measurement_row_keys import (
    ObjectMeasurementAxisKey,
    ObjectMeasurementConcreteRowKey,
    ObjectMeasurementIdSet,
    ObjectMeasurementProjectedRowKey,
    ObjectMeasurementProjectedRowKeys,
    ObjectMeasurementRowIdentityProjectionResult,
    ObjectMeasurementSliceRowKeys,
)


class CellProfilerModuleAuthority:
    """Nominal semantic capability inherited by CellProfiler module declarations."""


ObjectMeasurementIdsByAxisView = Mapping[
    ObjectMeasurementAxisKey,
    ObjectMeasurementIdSet,
]
MeasurementAxisKeyTuple = tuple[ObjectMeasurementAxisKey, ...]
ObjectMeasurementRowKey = tuple[int | None, ObjectMeasurementAxisKey]
ObjectMeasurementConcreteRowKeys = list[ObjectMeasurementConcreteRowKey]
ObjectMeasurementAxisOrder = dict[ObjectMeasurementAxisKey, int]
ObjectMeasurementRowsByName = dict[str, list[object]]

MISSING_MEASUREMENT_ROW_VALUE = object()


class LabelDomainAxisKey(ABC):
    """Nominal key identifying the axis subset that determines a label-id domain."""

    @abstractmethod
    def domain_for(self, label_payload: ObjectLabelValue):
        """Return the label-id domain for this axis key."""


@dataclass(frozen=True, slots=True)
class PayloadLabelDomainAxisKey(LabelDomainAxisKey):
    """Single domain shared across the entire label payload."""

    def domain_for(self, label_payload: ObjectLabelValue):
        return label_payload.object_label_domain()


@dataclass(frozen=True, slots=True)
class PlaneLabelDomainAxisKey(LabelDomainAxisKey):
    """Domain scoped to one runtime slice plane."""

    slice_index: int

    def domain_for(self, label_payload: ObjectLabelValue):
        plane_count = label_payload.runtime_slice_plane_count()
        if plane_count is None:
            raise ValueError(
                "Plane-scoped object labels must declare an exact plane count."
            )
        return label_payload.runtime_slice_domain(
            slice_index=self.slice_index,
            slice_count=plane_count,
        )


@dataclass(frozen=True)
class ObjectMeasurementRowCompletionSchema(
    LabelDomainAxisKeyProvider[ObjectLabelValue, LabelDomainAxisKey]
):
    """Nominal table schema for completing object-scoped measurement rows."""

    fields: tuple[FieldSpec, ...]
    object_id_field: str
    axis_fields: tuple[str, ...]

    @property
    def field_names(self) -> tuple[str, ...]:
        """Return exact carrier field names in physical column order."""
        return tuple(field.name for field in self.fields)

    @property
    def metadata_fields(self) -> frozenset[str]:
        """Return declared identity and ownership fields, excluding results."""
        return frozenset(
            (
                self.object_id_field,
                *MeasurementRowAxisField.object_id_field_names(),
                *self.axis_fields,
                *MeasurementRowAxisField.object_ownership_field_names(),
            )
        )

    @classmethod
    def for_completion_fields(
        cls,
        *,
        object_id_field: str,
        axis_fields: Sequence[str],
        field_names: Sequence[str] = (),
    ) -> ObjectMeasurementRowCompletionSchema:
        """Build a completion schema from explicit object and axis fields."""
        return cls(
            fields=tuple(FieldSpec(str(field_name)) for field_name in field_names),
            object_id_field=str(object_id_field),
            axis_fields=tuple(str(field_name) for field_name in axis_fields),
        )

    @classmethod
    def from_fields(
        cls,
        fields: tuple[FieldSpec, ...],
    ) -> ObjectMeasurementRowCompletionSchema:
        """Build completion semantics from an exact producer-owned schema."""
        field_names = tuple(field.name for field in fields)
        if not field_names:
            raise ValueError(
                "Object measurement row completion requires a declared object-row "
                "schema."
            )
        return cls(
            fields=fields,
            object_id_field=cls.object_id_field_from_fields(field_names),
            axis_fields=cls.axis_fields_from_fields(field_names),
        )

    @staticmethod
    def object_id_field_from_fields(field_names: Sequence[str]) -> str:
        object_id_field_names = MeasurementRowAxisField.object_id_field_names()
        object_id_fields = tuple(
            field_name
            for field_name in field_names
            if field_name in object_id_field_names
        )
        if len(object_id_fields) != 1:
            raise ValueError(
                "Object measurement row schemas must declare exactly one object-ID "
                f"field, got {object_id_fields!r}."
            )
        return object_id_fields[0]

    @staticmethod
    def axis_fields_from_fields(field_names: Sequence[str]) -> tuple[str, ...]:
        axis_field_names = MeasurementRowAxisField.field_names()
        object_id_field_names = MeasurementRowAxisField.object_id_field_names()
        return tuple(
            field_name
            for field_name in field_names
            if (
                field_name in axis_field_names
                and field_name not in object_id_field_names
            )
        )

    def row_object_label(
        self,
        row: Mapping[str, object],
    ) -> int | None:
        """Return the object identity encoded by one measurement row."""
        return measurement_object_label(row, object_id_field=self.object_id_field)

    def row_axis_key(
        self,
        row: Mapping[str, object],
    ) -> tuple[object, ...]:
        """Return the exact measurement-axis key encoded by one measurement row."""
        missing_fields = tuple(
            field_name for field_name in self.axis_fields if field_name not in row
        )
        if missing_fields:
            raise ValueError(
                "Object measurement row is missing declared identity axes "
                f"{missing_fields!r}."
            )
        return tuple(row[field_name] for field_name in self.axis_fields)

    def row_with_object_id(
        self,
        row: Mapping[str, object],
        object_id: int,
    ) -> dict[str, object]:
        """Return one row projected to the schema's object identity field."""
        projected_row = dict(row)
        projected_row[self.object_id_field] = object_id
        return projected_row

    def axis_key_from_columns(
        self,
        rows: ColumnarRows,
        row_index: int,
    ) -> tuple[object, ...]:
        """Return one exact axis key directly from declared row columns."""
        axis_values = tuple(
            rows.column_values(field_name)[row_index] for field_name in self.axis_fields
        )
        missing_fields = tuple(
            field_name
            for field_name, value in zip(
                self.axis_fields,
                axis_values,
                strict=True,
            )
            if is_structural_missing_measurement_cell(value)
        )
        if missing_fields:
            raise ValueError(
                "Object measurement row is missing declared identity axes "
                f"{missing_fields!r}."
            )
        return axis_values

    def axis_keys_for_label_payload(
        self,
        projection: ObjectMeasurementRowIdentityProjectionResult,
        *,
        label_payload: ObjectLabelValue,
    ) -> tuple[tuple[object, ...], ...]:
        """Return measurement axes valid for completing rows against labels."""
        if not self.axis_fields:
            return ((),)
        if projection.rows.row_count():
            return projection.axis_keys
        slice_axis = MeasurementRowAxisField.SLICE_INDEX.value
        if self.axis_fields != (slice_axis,):
            raise ValueError(
                "Empty object-measurement rows can only be completed when the sole "
                f"declared axis is {slice_axis!r}; got {self.axis_fields!r}."
            )
        axis_values = (
            label_payload.object_label_domain()
            .scope(label_payload)
            .declared_measurement_axis_values()
        )
        return tuple((axis_value,) for axis_value in axis_values)

    def object_ids_for_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        object_identity: MeasurementObjectRowIdentity,
        axis_key: tuple[object, ...],
    ) -> tuple[int, ...]:
        label_ids = self.label_ids_for_axis(
            label_payload=label_payload,
            axis_key=axis_key,
        )
        return object_ids_for_label_ids(object_identity, label_ids)

    def label_ids_for_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        axis_key: tuple[object, ...],
    ) -> tuple[int, ...]:
        """Return source label IDs in the declared domain for one measurement axis."""
        label_ids = self.explicit_label_ids_for_axis(
            label_payload=label_payload,
            axis_key=axis_key,
        )
        if label_ids is None:
            raise ValueError(
                "Object measurement completion requires an explicit object-ID domain."
            )
        return tuple(label_ids)

    def explicit_label_ids_for_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        axis_key: tuple[object, ...],
    ) -> tuple[int, ...] | None:
        """Return explicitly declared source label IDs for one measurement axis."""
        if not isinstance(label_payload, ObjectLabelValue):
            raise TypeError(
                "Object measurement completion requires an ObjectLabelValue, "
                f"got {type(label_payload).__name__}."
            )
        domain = self.label_domain_axis_key(
            label_payload,
            axis_key=axis_key,
        ).domain_for(label_payload)
        object_ids = domain.explicit_id_domain()
        return None if object_ids is None else tuple(object_ids)

    def label_domain_axis_key(
        self,
        label_payload: ObjectLabelValue,
        *,
        axis_key: tuple[object, ...],
    ) -> LabelDomainAxisKey:
        """Return the nominal axis key that identifies the label-id domain."""
        label_domain = label_payload.object_label_domain()
        return label_domain.scope.label_domain_axis_key(
            self,
            label_payload,
            axis_key=axis_key,
        )

    def payload_label_domain_axis_key(self) -> LabelDomainAxisKey:
        """Construct the key selected by a payload-wide label scope."""
        return PayloadLabelDomainAxisKey()

    def plane_label_domain_axis_key(
        self,
        label_payload: ObjectLabelValue,
        *,
        axis_key: tuple[object, ...],
    ) -> LabelDomainAxisKey:
        """Validate the declared slice axis before constructing its domain key."""
        slice_axis_name = MeasurementRowAxisField.SLICE_INDEX.value
        label_payload.plane_axis.require_runtime_slices(
            "Plane-scoped measurement domains require the runtime-slice axis."
        )
        if slice_axis_name not in self.axis_fields:
            raise ValueError("Plane-scoped measurement rows must declare slice_index.")
        slice_axis_position = self.axis_fields.index(slice_axis_name)
        if slice_axis_position >= len(axis_key):
            raise ValueError(
                "Object measurement axis key does not contain its declared slice_index value."
            )
        slice_index = coerce_int(axis_key[slice_axis_position], slice_axis_name)
        plane_count = label_payload.runtime_slice_plane_count()
        if plane_count is None:
            raise ValueError("Plane-scoped object labels must declare an exact plane count.")
        if slice_index < 0 or slice_index >= plane_count:
            raise ValueError(
                f"Measurement slice_index {slice_index} is outside label stack "
                f"with {plane_count} declared planes."
            )
        return PlaneLabelDomainAxisKey(slice_index=slice_index)

    def positive_extent_for_missing_measurements(
        self,
        *,
        label_payload: ObjectLabelValue,
        axis_key: tuple[object, ...],
        row_policy: object,
    ) -> int | None:
        policy = MissingObjectMeasurementValuePolicy(
            type(row_policy).missing_value_policy
        )
        return policy.positive_extent(self, label_payload, axis_key)

    def positive_extent_by_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        row_policy: object,
        row_keys: Sequence[tuple[int, tuple[object, ...]]],
    ) -> dict[tuple[object, ...], int | None]:
        unique_axis_keys = tuple(
            dict.fromkeys(axis_key for _object_id, axis_key in row_keys)
        )
        return {
            axis_key: self.positive_extent_for_missing_measurements(
                label_payload=label_payload,
                axis_key=axis_key,
                row_policy=row_policy,
            )
            for axis_key in unique_axis_keys
        }

    def missing_columnar_rows(
        self,
        *,
        missing_row_keys: Sequence[tuple[int, tuple[object, ...]]],
        label_payload: ObjectLabelValue,
        row_policy: object,
        object_row_identity: MeasurementObjectRowIdentity,
    ) -> MeasurementSparseColumnarRows:
        """Return missing object rows directly in the declared column schema."""
        row_keys = tuple(missing_row_keys)
        positive_extent_by_axis = self.positive_extent_by_axis(
            label_payload=label_payload,
            row_policy=row_policy,
            row_keys=row_keys,
        )
        object_ids = tuple(object_id for object_id, _axis_key in row_keys)
        axis_positions = {
            field_name: axis_index
            for axis_index, field_name in enumerate(self.axis_fields)
        }
        positive_label_extents = tuple(
            positive_extent_by_axis[axis_key] for _object_id, axis_key in row_keys
        )
        object_id_field_names = MeasurementRowAxisField.object_id_field_names()
        columns: dict[str, Sequence[object]] = {}
        for field_name in self.field_names:
            if field_name == self.object_id_field:
                columns[field_name] = object_ids
                continue
            if field_name in object_id_field_names:
                columns[field_name] = (MEASUREMENT_SPARSE_CELL,) * len(row_keys)
                continue
            axis_position = axis_positions.get(field_name)
            if axis_position is not None:
                columns[field_name] = tuple(
                    axis_key[axis_position] for _object_id, axis_key in row_keys
                )
                continue
            values = row_policy.missing_measurement_values(
                object_ids=object_ids,
                label_payload=label_payload,
                field_name=field_name,
                positive_label_extents=positive_label_extents,
            )
            columns[field_name] = tuple(
                (
                    MEASUREMENT_SPARSE_CELL
                    if value is MISSING_MEASUREMENT_ROW_VALUE
                    else value
                )
                for value in values
            )
        return MeasurementSparseColumnarRows(
            MappingProxyType(columns),
            fields=self.fields,
            object_row_identity=object_row_identity,
        )


def object_ids_for_label_ids(
    object_identity: MeasurementObjectRowIdentity,
    label_ids: tuple[int, ...],
) -> tuple[int, ...]:
    """Return required exported object IDs for a source label-ID domain."""
    if object_identity is MeasurementObjectRowIdentity.LABEL_ID:
        return label_ids
    if object_identity in (
        MeasurementObjectRowIdentity.ROW_ORDINAL,
        MeasurementObjectRowIdentity.ROW_SEQUENCE,
    ):
        return tuple(range(1, len(label_ids) + 1))
    raise ValueError(f"Unsupported measurement object-row identity: {object_identity!r}")


def project_object_measurement_rows(
    object_identity: MeasurementObjectRowIdentity,
    rows: ColumnarRows,
    schema: ObjectMeasurementRowCompletionSchema,
    row_policy: object,
) -> ObjectMeasurementRowIdentityProjectionResult:
    """Return rows projected into the requested object-row identity."""
    if object_identity is MeasurementObjectRowIdentity.LABEL_ID:
        row_mappings = rows.row_mappings()
        row_keys: list[ObjectMeasurementProjectedRowKey] = []
        measured_row_keys: list[ObjectMeasurementProjectedRowKey] = []
        metadata_fields = schema.metadata_fields
        for row_mapping in row_mappings:
            row_key = (
                schema.row_object_label(row_mapping),
                schema.row_axis_key(row_mapping),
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
    if object_identity is MeasurementObjectRowIdentity.ROW_ORDINAL:
        projected_rows: list[Mapping[str, object]] = []
        projected_row_keys_list: ObjectMeasurementSliceRowKeys = []
        measured_projected_row_keys: ObjectMeasurementSliceRowKeys = []
        axis_keys: list[tuple[object, ...]] = []
        metadata_fields = schema.metadata_fields
        for row_mapping in rows.iter_row_mappings():
            object_id = schema.row_object_label(row_mapping)
            if object_id is None or object_id <= 0:
                raise ValueError(
                    "Row-ordinal projection requires every source row to declare a "
                    "positive object ID."
                )
            axis_key = schema.row_axis_key(row_mapping)
            axis_keys.append(axis_key)
            measured = row_policy.row_has_measured_object(
                row_mapping,
                metadata_fields=metadata_fields,
            )
            if not measured and not row_policy.retains_unmeasured_compact_row_for_schema(
                schema
            ):
                continue
            projected_rows.append(row_mapping)
            projected_row_keys_list.append((object_id, axis_key))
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
            row_keys=ObjectMeasurementProjectedRowKeys(tuple(projected_row_keys_list)),
            measured_row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(measured_projected_row_keys)
            ),
            axis_keys=projected_axis_keys,
        )
    if object_identity is MeasurementObjectRowIdentity.ROW_SEQUENCE:
        ordinal_by_axis: dict[tuple[object, ...], int] = {}
        selected_indices: list[int] = []
        projected_object_ids: list[int] = []
        projected_row_keys_list = []
        measured_projected_row_keys = []
        axis_keys = []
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
            if not measured and not row_policy.retains_unmeasured_compact_row_for_schema(
                schema
            ):
                continue
            ordinal = (
                ordinal_by_axis[axis_key] if axis_key in ordinal_by_axis else 0
            ) + 1
            ordinal_by_axis[axis_key] = ordinal
            selected_indices.append(row_index)
            projected_object_ids.append(ordinal)
            projected_row_keys_list.append((ordinal, axis_key))
            if measured:
                measured_projected_row_keys.append((ordinal, axis_key))
        projected_rows_table = MeasurementProjectedColumnarRows.from_columnar_rows(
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
                    projected_rows_table.columns,
                    MappingProxyType(
                        {schema.object_id_field: tuple(projected_object_ids)}
                    ),
                ),
                fields=rows.fields,
                object_row_identity=MeasurementObjectRowIdentity.ROW_SEQUENCE,
            ),
            row_keys=ObjectMeasurementProjectedRowKeys(tuple(projected_row_keys_list)),
            measured_row_keys=ObjectMeasurementProjectedRowKeys(
                tuple(measured_projected_row_keys)
            ),
            axis_keys=tuple(dict.fromkeys(axis_keys)),
        )
    raise ValueError(f"Unsupported measurement object-row identity: {object_identity!r}")
