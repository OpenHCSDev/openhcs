"""Object-measurement row identity and completion semantics."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Collection, Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import ClassVar

from arraypipe.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
    measurement_object_label,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument
from metaclass_registry import AutoRegisterMeta

from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
    StrategyLabelRegistryMixin,
)

from openhcs.interop.cellprofiler.runtime.object_measurement_missing_value_policies import MissingObjectMeasurementValuePolicy
from openhcs.interop.cellprofiler.runtime.object_measurement_row_keys import (
    ObjectMeasurementAxisKey,
    ObjectMeasurementConcreteRowKey,
    ObjectMeasurementIdSet,
    ObjectMeasurementRowIdentityProjectionResult,
)


class CellProfilerModuleAuthority:
    """Nominal semantic capability inherited by CellProfiler module declarations."""


@dataclass(frozen=True, slots=True)
class ObjectMeasurementRowPolicyView:
    """One raw measurement row bound to its row-policy contract."""

    policy: ObjectMeasurementRowPolicyContract
    row_mapping: Mapping[str, RuntimeCallableArgument]

    def has_measured_object(
        self,
        *,
        metadata_fields: Collection[str],
    ) -> bool:
        """Return whether this source row should consume an object row identity."""
        return self.has_result_payload(metadata_fields=metadata_fields)

    def has_result_payload(
        self,
        *,
        metadata_fields: Collection[str],
    ) -> bool:
        """Return whether this row carries result values, not just identity padding."""
        return self.policy.measurement_values_have_result_payload(
            value
            for field_name, value in self.row_mapping.items()
            if field_name not in metadata_fields
        )

    def retains_unmeasured_compact_row(
        self,
        *,
        schema: ObjectMeasurementRowCompletionSchema,
    ) -> bool:
        """Return whether compact row projection should keep this unmeasured row."""
        return self.policy.retains_unmeasured_compact_row_for_schema(schema)


class ObjectMeasurementRowPolicyContract(ABC):
    """The contract completion.py needs from the row policy — 4 methods + 1 ClassVar."""

    missing_value_policy: ClassVar[MissingObjectMeasurementValuePolicy]

    def missing_measurement_values(
        self,
        *,
        object_ids: Sequence[int],
        label_payload: RuntimeCallableArgument,
        field_name: str,
        positive_label_extents: Sequence[int | None],
    ) -> tuple[float, ...]: ...

    def missing_measurement_value(
        self,
        *,
        object_id: int,
        label_payload: RuntimeCallableArgument,
        field_name: str,
        positive_label_extent: int | None = None,
    ) -> float: ...

    def for_row(
        self,
        row_mapping: Mapping[str, RuntimeCallableArgument],
    ) -> ObjectMeasurementRowPolicyView:
        """Bind one measurement row mapping to this row policy."""
        return ObjectMeasurementRowPolicyView(policy=self, row_mapping=row_mapping)

    def retains_unmeasured_compact_row_for_schema(
        self,
        schema: ObjectMeasurementRowCompletionSchema,
    ) -> bool: ...

    def measurement_values_have_result_payload(
        self,
        values: object,
    ) -> bool: ...
ObjectMeasurementIdsByAxisView = Mapping[
    ObjectMeasurementAxisKey,
    ObjectMeasurementIdSet,
]
MeasurementAxisKeyTuple = tuple[ObjectMeasurementAxisKey, ...]
ObjectMeasurementRowKey = tuple[int | None, ObjectMeasurementAxisKey]
ObjectMeasurementConcreteRowKeys = list[ObjectMeasurementConcreteRowKey]
ObjectMeasurementAxisOrder = dict[ObjectMeasurementAxisKey, int]
ObjectMeasurementRowsByName = dict[str, list[RuntimeCallableArgument]]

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


@dataclass(frozen=True, slots=True)
class BoundObjectMeasurementRow:
    """One object measurement row bound to its completion schema."""

    schema: ObjectMeasurementRowCompletionSchema
    row: Mapping[str, RuntimeCallableArgument]

    def object_label(self) -> int | None:
        """Return the object identity encoded by this bound row."""
        return measurement_object_label(
            self.row,
            object_id_field=self.schema.object_id_field,
        )

    def axis_key(self) -> tuple[RuntimeCallableArgument, ...]:
        """Return the exact measurement-axis key encoded by this bound row."""
        missing_fields = tuple(
            field_name
            for field_name in self.schema.axis_fields
            if field_name not in self.row
        )
        if missing_fields:
            raise ValueError(
                "Object measurement row is missing declared identity axes "
                f"{missing_fields!r}."
            )
        return tuple(self.row[field_name] for field_name in self.schema.axis_fields)

    def with_object_id(self, object_id: int) -> dict[str, RuntimeCallableArgument]:
        """Return this row projected to the schema's object identity field."""
        projected_row = dict(self.row)
        projected_row[self.schema.object_id_field] = object_id
        return projected_row


@dataclass(frozen=True)
class ObjectMeasurementRowCompletionSchema:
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

    def for_row(
        self,
        row: Mapping[str, RuntimeCallableArgument],
    ) -> BoundObjectMeasurementRow:
        """Bind one measurement row mapping to this completion schema."""
        return BoundObjectMeasurementRow(self, row)

    def axis_key_from_columns(
        self,
        rows: ColumnarRows,
        row_index: int,
    ) -> tuple[RuntimeCallableArgument, ...]:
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
    ) -> tuple[tuple[RuntimeCallableArgument, ...], ...]:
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
        axis_key: tuple[RuntimeCallableArgument, ...],
    ) -> tuple[int, ...]:
        label_ids = self.label_ids_for_axis(
            label_payload=label_payload,
            axis_key=axis_key,
        )
        return MeasurementObjectRowIdentityProjectionStrategy.for_enum_member(
            object_identity
        ).object_ids_for_label_ids(label_ids)

    def label_ids_for_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        axis_key: tuple[RuntimeCallableArgument, ...],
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
        axis_key: tuple[RuntimeCallableArgument, ...],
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
        axis_key: tuple[RuntimeCallableArgument, ...],
    ) -> LabelDomainAxisKey:
        """Return the nominal axis key that identifies the label-id domain."""
        label_domain = label_payload.object_label_domain()
        return label_domain.scope.label_domain_axis_key(
            self,
            label_payload,
            axis_key=axis_key,
        )

    def _payload_label_domain_axis_key(self) -> LabelDomainAxisKey:
        return PayloadLabelDomainAxisKey()

    def _plane_label_domain_axis_key(
        self,
        label_payload: ObjectLabelValue,
        *,
        axis_key: tuple[RuntimeCallableArgument, ...],
    ) -> LabelDomainAxisKey:
        slice_axis_name = MeasurementRowAxisField.SLICE_INDEX.value
        label_payload.plane_axis.require_runtime_slices(
            "Plane-scoped measurement domains require the runtime-slice axis."
        )
        if slice_axis_name not in self.axis_fields:
            raise ValueError("Plane-scoped measurement rows must declare slice_index.")
        slice_axis_position = self.axis_fields.index(slice_axis_name)
        if slice_axis_position >= len(axis_key):
            raise ValueError(
                "Object measurement axis key does not contain its declared "
                "slice_index value."
            )
        slice_index = int(axis_key[slice_axis_position])
        plane_count = label_payload.runtime_slice_plane_count()
        if plane_count is None:
            raise ValueError(
                "Plane-scoped object labels must declare an exact plane count."
            )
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
        axis_key: tuple[RuntimeCallableArgument, ...],
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> int | None:
        policy = MissingObjectMeasurementValuePolicy(
            type(row_policy).missing_value_policy
        )
        if (
            policy
            is not MissingObjectMeasurementValuePolicy.ZERO_WITHIN_POSITIVE_EXTENT
        ):
            return None
        return max(
            self.label_ids_for_axis(
                label_payload=label_payload,
                axis_key=axis_key,
            ),
            default=0,
        )

    def positive_extent_by_axis(
        self,
        *,
        label_payload: ObjectLabelValue,
        row_policy: ObjectMeasurementRowPolicyContract,
        row_keys: Sequence[tuple[int, tuple[RuntimeCallableArgument, ...]]],
    ) -> dict[tuple[RuntimeCallableArgument, ...], int | None]:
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

    def missing_rows(
        self,
        *,
        missing_row_keys: Sequence[tuple[int, tuple[RuntimeCallableArgument, ...]]],
        label_payload: ObjectLabelValue,
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> tuple[dict[str, RuntimeCallableArgument], ...]:
        positive_extent_by_axis = self.positive_extent_by_axis(
            label_payload=label_payload,
            row_policy=row_policy,
            row_keys=missing_row_keys,
        )
        return tuple(
            self.missing_row(
                object_id=object_id,
                axis_key=axis_key,
                label_payload=label_payload,
                row_policy=row_policy,
                positive_label_extent=positive_extent_by_axis[axis_key],
            )
            for object_id, axis_key in missing_row_keys
        )

    def missing_columnar_rows(
        self,
        *,
        missing_row_keys: Sequence[tuple[int, tuple[RuntimeCallableArgument, ...]]],
        label_payload: ObjectLabelValue,
        row_policy: ObjectMeasurementRowPolicyContract,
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
        columns: dict[str, Sequence[RuntimeCallableArgument]] = {}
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

    def missing_row(
        self,
        *,
        object_id: int,
        axis_key: Sequence[RuntimeCallableArgument],
        label_payload: ObjectLabelValue,
        row_policy: ObjectMeasurementRowPolicyContract,
        positive_label_extent: int | None = None,
    ) -> dict[str, RuntimeCallableArgument]:
        axis_values = self.axis_values_for_key(axis_key)
        object_id_field_names = MeasurementRowAxisField.object_id_field_names()
        row: dict[str, RuntimeCallableArgument] = {}
        for field_name in self.field_names:
            if field_name in object_id_field_names or field_name in axis_values:
                continue
            missing_value = row_policy.missing_measurement_value(
                object_id=object_id,
                label_payload=label_payload,
                field_name=field_name,
                positive_label_extent=positive_label_extent,
            )
            if missing_value is MISSING_MEASUREMENT_ROW_VALUE:
                continue
            row[field_name] = missing_value
        row.update(axis_values)
        row[self.object_id_field] = object_id
        return row

    def axis_values_for_key(
        self, axis_key: Sequence[RuntimeCallableArgument]
    ) -> dict[str, RuntimeCallableArgument]:
        if len(axis_key) != len(self.axis_fields):
            raise ValueError(
                "Measurement axis key cardinality must match declared axis fields; got "
                f"{tuple(axis_key)!r} for fields {tuple(self.axis_fields)!r}."
            )
        return dict(zip(self.axis_fields, axis_key, strict=True))


class MeasurementObjectRowIdentityProjectionStrategy(
    EnumKeyedStrategyMixin,
    StrategyLabelRegistryMixin,
    metaclass=AutoRegisterMeta,
):
    """Registered projection from source object IDs to exported row identity."""

    __enum_member_attr__ = "object_identity"
    object_identity: ClassVar[MeasurementObjectRowIdentity]

    @abstractmethod
    def project_rows(
        self,
        rows: ColumnarRows,
        schema: ObjectMeasurementRowCompletionSchema,
        row_policy: ObjectMeasurementRowPolicyContract,
    ) -> ObjectMeasurementRowIdentityProjectionResult:
        """Return rows with the requested object-row identity."""

    @abstractmethod
    def object_ids_for_label_ids(self, label_ids: tuple[int, ...]) -> tuple[int, ...]:
        """Return required exported object IDs for a source label-ID domain."""

    def row_with_object_id(
        self,
        schema: ObjectMeasurementRowCompletionSchema,
        row: Mapping[str, RuntimeCallableArgument],
        object_id: int,
    ) -> dict[str, RuntimeCallableArgument]:
        """Return a row projected into this strategy's object identity domain."""
        return schema.for_row(row).with_object_id(object_id)
