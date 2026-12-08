from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from types import MappingProxyType
from typing import ClassVar, cast

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScalarLiteral,
)
from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
)


@lru_cache(maxsize=32768)
def normalized_measurement_row_fields(
    fields: tuple[str, ...],
) -> Mapping[str, str]:
    """Return normalized field-name lookup for one measurement row shape."""
    return MappingProxyType(
        {normalize_runtime_identifier(field): field for field in fields}
    )


def normalized_measurement_row_fields_for_row(
    row: Mapping[str, object],
) -> Mapping[str, str]:
    """Return cached normalized field names for one row mapping."""
    return normalized_measurement_row_fields(tuple(str(field) for field in row))


def is_structural_missing_measurement_cell(value: object) -> bool:
    """Return whether a columnar value marks structural absence, not a value."""
    return isinstance(value, MeasurementSparseCell)


class MeasurementRowDeclaredValue(ABC, metaclass=AutoRegisterMeta):
    """Nominal declaration for values projected from a measurement row."""

    __registry_key__ = "__name__"
    __skip_if_no_key__ = True
    declares_row_value: ClassVar[bool] = False

    @classmethod
    def declared_value_types(cls) -> tuple[type[MeasurementRowDeclaredValue], ...]:
        """Return registered concrete row-value declarations."""
        return tuple(
            dict.fromkeys(
                declaration_type
                for declaration_type in cls.__registry__.values()
                if declaration_type.declares_row_value
                and not declaration_type.__abstractmethods__
            )
        )

    @classmethod
    def values_for_row(
        cls,
        row: Mapping[str, object],
    ) -> Mapping[type[MeasurementRowDeclaredValue], object | None]:
        """Return every declared row value keyed by its declaration type."""
        return MappingProxyType(
            {
                declaration_type: declaration_type.value_from_row(row)
                for declaration_type in cls.declared_value_types()
            }
        )

    @classmethod
    @abstractmethod
    def value_from_row(
        cls,
        row: Mapping[str, object],
        *,
        object_id_field: str | None = None,
    ) -> object | None:
        """Return this declared value from one measurement row."""


class MeasurementRowTextValue(MeasurementRowDeclaredValue):
    """Shared declaration for normalized text values stored in row fields."""

    field_names: ClassVar[tuple[str, ...]] = ()

    @staticmethod
    def normalize_value(value: object) -> str | None:
        """Read the shared text ownership law from one physical column cell."""
        if value is None or is_structural_missing_measurement_cell(value):
            return None
        return str(value).strip() or None

    @classmethod
    def domain_from_column(
        cls, rows: ColumnarRows, column_name: str
    ) -> tuple[str | None, ...]:
        """Read distinct ownership text from physical segments in row order.

        Built-in text cells can be admitted before normalization. Other atomic
        cells retain the existing text conversion law, including unhashable
        arrays or lists. Missing physical segments own the default subject.
        """
        if column_name not in rows.columns:
            return (None,)
        raw_domain: dict[str | None, None] = {}
        row_stop = 0
        for offset, values in rows.column_value_segments(column_name):
            if offset > row_stop:
                raw_domain.setdefault(None, None)
            for value in values:
                text = (
                    value
                    if type(value) is str or type(value) is np.str_
                    else cls.normalize_value(value)
                )
                raw_domain.setdefault(text, None)
            row_stop = offset + len(values)
        if row_stop < rows.row_count():
            raw_domain.setdefault(None, None)
        return tuple(dict.fromkeys(cls.normalize_value(value) for value in raw_domain))

    @classmethod
    def value_from_row(
        cls,
        row: Mapping[str, object],
        *,
        object_id_field: str | None = None,
    ) -> str | None:
        del object_id_field
        for field_name in cls.field_names:
            value = measurement_row_declared_field_value(row, field_name)
            normalized = cls.normalize_value(value)
            if normalized is not None:
                return normalized
        return None


class MeasurementRowObjectName(MeasurementRowTextValue):
    """Object owner encoded on a measurement row."""

    declares_row_value = True
    field_names = (MeasurementRowAxisField.OBJECT_NAME.value,)


class MeasurementRowSourceImageName(MeasurementRowTextValue):
    """Source-image owner encoded on a measurement row."""

    declares_row_value = True
    field_names = (MeasurementRowAxisField.SOURCE_IMAGE_NAME.value,)


class MeasurementRowObjectLabel(MeasurementRowDeclaredValue):
    """Resolved object label encoded on a measurement row."""

    declares_row_value = True

    @classmethod
    def value_from_row(
        cls,
        row: Mapping[str, object],
        *,
        object_id_field: str | None = None,
    ) -> int | None:
        if object_id_field is not None:
            value = measurement_row_declared_field_value(row, object_id_field)
            if value is not None:
                return measurement_object_label_value(value)
        for key in MeasurementRowAxisField.object_id_field_names():
            value = measurement_row_declared_field_value(row, key)
            if value is not None:
                return measurement_object_label_value(value)
        return None


class MeasurementRowObjectIdentityRole(MeasurementRowDeclaredValue):
    """Explicit OpenHCS object-row identity role encoded on a row."""

    declares_row_value = True

    @classmethod
    def explicit_value_from_row(
        cls,
        row: Mapping[str, object],
    ) -> MeasurementObjectRowIdentity | None:
        """Return only the identity role explicitly encoded on the row."""
        value = measurement_row_declared_field_value(
            row,
            MeasurementRowAxisField.OBJECT_ROW_IDENTITY.value,
        )
        if value in MeasurementObjectRowIdentity._value2member_map_:
            return MeasurementObjectRowIdentity(value)
        return None

    @classmethod
    def value_from_row(
        cls,
        row: Mapping[str, object],
        *,
        object_id_field: str | None = None,
    ) -> MeasurementObjectRowIdentity | None:
        del object_id_field
        explicit_identity = cls.explicit_value_from_row(row)
        if explicit_identity is not None:
            return explicit_identity
        if MeasurementRowAxisField.has_object_label_in_row(
            lambda field_name: measurement_row_declared_field_value(row, field_name)
        ):
            return MeasurementObjectRowIdentity.LABEL_ID
        return None


@dataclass(frozen=True, slots=True)
class MeasurementSparseCell:
    """Structural missing-cell marker for sparse columnar row materialization."""


MEASUREMENT_SPARSE_CELL = MeasurementSparseCell()


def measurement_row_object_name(row: Mapping[str, object]) -> str | None:
    """Return the object owner encoded on one measurement row."""
    return cast(str | None, MeasurementRowObjectName.value_from_row(row))


def measurement_row_source_image_name(row: Mapping[str, object]) -> str | None:
    """Return the source-image owner encoded on one measurement row."""
    return cast(str | None, MeasurementRowSourceImageName.value_from_row(row))


def measurement_object_label_value(value: object) -> int | None:
    """Return the integer object label represented by one scalar value."""
    if value is None:
        return None
    if isinstance(value, bool):
        return int(value)
    if isinstance(value, (int, np.integer)):
        return int(value)
    if isinstance(value, (float, np.floating)):
        if not np.isfinite(value):
            return None
        integer = int(value)
        return integer if float(integer) == float(value) else None
    if isinstance(value, str):
        stripped = value.strip()
        if not stripped:
            return None
        signless = stripped[1:] if stripped[:1] in ("+", "-") else stripped
        if signless.isdecimal():
            return int(stripped)
    return MeasurementScalarLiteral(value).integer_value


def measurement_object_label(
    row: Mapping[str, object],
    *,
    object_id_field: str | None = None,
) -> int | None:
    """Return the resolved object label encoded on a measurement row."""
    return cast(
        int | None,
        MeasurementRowObjectLabel.value_from_row(
            row,
            object_id_field=object_id_field,
        ),
    )


def measurement_row_has_object_identity(
    row: Mapping[str, object],
    *,
    object_id_field: str | None = None,
) -> bool:
    """Return whether a measurement row carries resolved object identity."""
    return measurement_object_label(row, object_id_field=object_id_field) is not None


def measurement_row_has_long_form_measurement_fields(
    row: Mapping[str, object],
) -> bool:
    """Return whether a row carries long-form measurement feature/value fields."""
    if any(
        field in row for field in MeasurementRowAxisField.feature_name_field_names()
    ) and any(field in row for field in MeasurementRowValueField.field_names()):
        return True
    normalized_fields = frozenset(
        normalize_runtime_identifier(str(field)) for field in row
    )
    return bool(
        normalized_fields
        & MeasurementRowAxisField.normalized_feature_name_field_names()
    ) and bool(normalized_fields & MeasurementRowValueField.normalized_field_names())


def measurement_row_declared_field_value(
    row: Mapping[str, object],
    field_name: str,
) -> object | None:
    """Return a declared row value, falling back to normalized field lookup on miss."""
    resolved_field = field_name if field_name in row else None
    if resolved_field is None:
        normalized_fields = normalized_measurement_row_fields_for_row(row)
        resolved_field = normalized_fields.get(normalize_runtime_identifier(field_name))
    if resolved_field is None:
        return None
    value = row[resolved_field]
    return None if is_structural_missing_measurement_cell(value) else value


def measurement_row_semantic_field_names() -> frozenset[str]:
    """Return fields that identify a payload as a measurement row."""
    return (
        frozenset(field.value for field in MeasurementRowAxisField)
        | MeasurementRowValueField.field_names()
    )
