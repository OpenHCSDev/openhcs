from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import (
    asdict,
    fields as dataclass_fields,
    is_dataclass,
    replace as dataclass_replace,
)
from typing import Annotated, ClassVar, Self, get_args, get_origin, get_type_hints

from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
)
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import RuntimeSliceIdentityProjectableValue
from arraypipe.array_steps.function_runtime import RuntimeCallableKwargs

from openhcs.interop.cellprofiler.runtime.measurement_recording import CellProfilerMeasurementTableModule


class MeasurementFeatureRecord(RuntimeSliceIdentityProjectableValue):
    """Dataclass mixin for CP feature rows derived from record fields."""

    measurement_value_field: ClassVar[MeasurementRowValueField] = (
        MeasurementRowValueField.RESULT_VALUE
    )
    measurement_value_dtype: ClassVar[type[object]] = float

    @staticmethod
    def axis_annotation(field_type: object) -> MeasurementRowAxisField | None:
        """Return the nominal measurement axis declared on one record field."""
        if get_origin(field_type) is not Annotated:
            return None
        for annotation in get_args(field_type)[1:]:
            if isinstance(annotation, MeasurementRowAxisField):
                return annotation
        return None

    def with_runtime_slice_identity(
        self,
        *,
        slice_index: int,
        slice_count: int,
    ) -> Self:
        """Stamp the record field declared as the runtime-slice axis."""
        del slice_count
        if not is_dataclass(self):
            raise TypeError(
                f"{type(self).__name__} must be a dataclass measurement record."
            )
        field_types = get_type_hints(type(self), include_extras=True)
        slice_fields = tuple(
            field.name
            for field in dataclass_fields(self)
            if (axis := self.axis_annotation(field_types[field.name])) is not None
            and axis.is_slice_index
        )
        if not slice_fields:
            return self
        if len(slice_fields) != 1:
            raise TypeError(
                f"{type(self).__name__} must declare at most one runtime-slice "
                f"measurement axis field, got {slice_fields!r}."
            )
        return dataclass_replace(self, **{slice_fields[0]: int(slice_index)})


class FieldDerivedMeasurementFeatureModule(CellProfilerMeasurementTableModule):
    """Derives CP measurement feature names from module-owned result fields."""

    measurement_feature_family: ClassVar[str | None] = None
    measurement_feature_token_aliases: ClassVar[tuple[tuple[str, str], ...]] = ()

    @classmethod
    def measurement_feature_family_name(cls) -> str:
        family = cls.measurement_feature_family
        if family is not None:
            return family
        try:
            module_name = cls.module_name
        except AttributeError as exc:
            raise TypeError(
                f"{cls.__name__} must declare module_name or measurement_feature_family."
            ) from exc
        return str(module_name)

    @classmethod
    def declared_measurement_feature_family_parts(
        cls,
    ) -> tuple[tuple[str, ...], ...]:
        """Add the field-derived family to inherited finite feature families."""

        inherited = super().declared_measurement_feature_family_parts()
        family = tuple(
            part for part in cls.measurement_feature_family_name().split("_") if part
        )
        return tuple(dict.fromkeys((family, *inherited)))

    @classmethod
    def measurement_feature_stem(cls, field_name: str) -> str:
        token_aliases = dict(cls.measurement_feature_token_aliases)
        return "".join(
            (
                token_aliases[part]
                if part in token_aliases
                else part[:1].upper() + part[1:]
            )
            for part in str(field_name).split("_")
            if part
        )

    @classmethod
    def measurement_feature_name(
        cls,
        field_name: str,
        *qualified_parts: object,
    ) -> str:
        parts = (
            cls.measurement_feature_family_name(),
            cls.measurement_feature_stem(field_name),
            *(str(part) for part in qualified_parts if part not in (None, "")),
        )
        return "_".join(parts)

    @classmethod
    def mean_measurement_feature_name(
        cls,
        object_name: str,
        feature_name: str,
    ) -> str:
        del cls
        return f"Mean_{object_name}_{feature_name}"

    @classmethod
    def measurement_feature_rows(
        cls,
        *,
        axis_values: Mapping[str, object],
        feature_values: Mapping[str, object],
        qualified_parts: tuple[object, ...] = (),
        value_field: MeasurementRowValueField,
    ) -> list[RuntimeCallableKwargs]:
        return [
            {
                **dict(axis_values),
                MeasurementRowAxisField.FEATURE_NAME.value: cls.measurement_feature_name(
                    str(field_name),
                    *qualified_parts,
                ),
                value_field.value: value,
            }
            for field_name, value in feature_values.items()
        ]

    @classmethod
    def _partition_measurement_record(
        cls, record: MeasurementFeatureRecord
    ) -> tuple[dict[str, object], dict[str, object]]:
        field_types = get_type_hints(type(record), include_extras=True)
        record_values = asdict(record)
        axis_values: dict[str, object] = {}
        feature_values: dict[str, object] = {}
        for field in dataclass_fields(record):
            axis = MeasurementFeatureRecord.axis_annotation(field_types[field.name])
            if axis is None:
                feature_values[field.name] = record_values[field.name]
            else:
                axis_values[axis.value] = record_values[field.name]
        return axis_values, feature_values

    @classmethod
    def measurement_record_axis_values(
        cls, record: MeasurementFeatureRecord
    ) -> dict[str, object]:
        axis_values, _ = cls._partition_measurement_record(record)
        return axis_values

    @classmethod
    def measurement_record_field_values(
        cls, record: MeasurementFeatureRecord
    ) -> dict[str, object]:
        _, feature_values = cls._partition_measurement_record(record)
        return feature_values

    @classmethod
    def measurement_feature_row_fields(
        cls,
        record_type: type[MeasurementFeatureRecord],
    ) -> tuple[FieldSpec, ...]:
        if not is_dataclass(record_type):
            raise TypeError(
                f"{cls.__name__}.measurement_feature_row_fields() requires a "
                f"dataclass record type, got {record_type!r}."
            )
        if not issubclass(record_type, MeasurementFeatureRecord):
            raise TypeError(
                f"{record_type.__name__} must inherit MeasurementFeatureRecord."
            )
        field_types = get_type_hints(record_type, include_extras=True)
        return (
            *(
                FieldSpec.from_annotation(
                    axis.value,
                    field_types[field.name],
                )
                for field in dataclass_fields(record_type)
                for axis in (
                    MeasurementFeatureRecord.axis_annotation(field_types[field.name]),
                )
                if axis is not None
            ),
            FieldSpec(MeasurementRowAxisField.FEATURE_NAME.value, str),
            FieldSpec(
                record_type.measurement_value_field.value,
                record_type.measurement_value_dtype,
            ),
        )

    @classmethod
    def measurement_feature_rows_from_records(
        cls,
        records: tuple[MeasurementFeatureRecord, ...],
        *,
        qualified_parts: tuple[object, ...] = (),
    ) -> list[RuntimeCallableKwargs]:
        rows: list[RuntimeCallableKwargs] = []
        for record in records:
            axis_values, feature_values = cls._partition_measurement_record(record)
            rows.extend(
                cls.measurement_feature_rows(
                    axis_values=axis_values,
                    feature_values=feature_values,
                    qualified_parts=qualified_parts,
                    value_field=type(record).measurement_value_field,
                )
            )
        return rows

    @classmethod
    def mean_measurement_feature_rows(
        cls,
        *,
        axis_values: Mapping[str, object],
        feature_values: Mapping[str, object],
        object_name: str,
        qualified_parts: tuple[object, ...] = (),
        value_field: MeasurementRowValueField,
    ) -> list[RuntimeCallableKwargs]:
        return [
            {
                **dict(axis_values),
                MeasurementRowAxisField.FEATURE_NAME.value: cls.mean_measurement_feature_name(
                    object_name,
                    cls.measurement_feature_name(str(field_name), *qualified_parts),
                ),
                value_field.value: value,
            }
            for field_name, value in feature_values.items()
        ]

    @classmethod
    def mean_measurement_feature_rows_from_records(
        cls,
        records: tuple[MeasurementFeatureRecord, ...],
        *,
        axis_values: Mapping[str, object],
        object_name: str,
        qualified_parts: tuple[object, ...] = (),
    ) -> list[RuntimeCallableKwargs]:
        if not records:
            return []
        values_by_field: dict[str, list[float]] = {}
        for record in records:
            for field_name, value in cls.measurement_record_field_values(
                record
            ).items():
                values_by_field.setdefault(field_name, []).append(float(value))
        mean_values = {
            field_name: (
                sum(finite_values) / len(finite_values)
                if finite_values
                else float("nan")
            )
            for field_name, values in values_by_field.items()
            for finite_values in ([value for value in values if math.isfinite(value)],)
        }
        return cls.mean_measurement_feature_rows(
            axis_values=axis_values,
            feature_values=mean_values,
            object_name=object_name,
            qualified_parts=qualified_parts,
            value_field=type(records[0]).measurement_value_field,
        )
