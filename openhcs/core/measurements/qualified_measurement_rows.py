from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, MutableMapping, Sequence
from dataclasses import dataclass, is_dataclass
from typing import TypeAlias

from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    DirectColumnMappingRowsMixin,
    MeasurementColumnarRowsView,
    RuntimeSliceProjectedMeasurementColumnarRows,
)
from openhcs.core.measurements.runtime_measurements import (
    DelegatedObjectMeasurementDomainMixin,
    MeasurementRowAxisField,
    MeasurementScope,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    measurement_row_mapping,
)


def column_mapping_row_count(columns: Mapping[str, Sequence[object]]) -> int:
    """Return row count for a concrete column mapping."""
    if not columns:
        return 0
    return len(next(iter(columns.values())))


MeasurementFeatureNameProjection: TypeAlias = Callable[
    [str, tuple[tuple[str, object], ...]],
    str,
]


@dataclass(frozen=True, slots=True)
class MeasurementRowQualifier:
    """One typed ownership qualifier attached to a measurement row."""

    field_name: str
    value: str

    @classmethod
    def non_empty(
        cls,
        *,
        field_name: str,
        value: str,
    ) -> MeasurementRowQualifier:
        normalized = value.strip()
        if not normalized:
            raise ValueError(f"{field_name} cannot be empty.")
        return cls(field_name=field_name, value=normalized)

    def apply(self, row: MutableMapping[str, object]) -> None:
        row[self.field_name] = self.value

    def field_spec(self) -> FieldSpec:
        """Return the output field declared by this string qualifier."""
        return FieldSpec(self.field_name, str)


@dataclass(frozen=True, slots=True)
class MeasurementRowOwnership:
    """Shared object/source ownership qualifiers for measurement rows."""

    object_name: str | None = None
    source_image_name: str | None = None

    def scope(self, default: MeasurementScope) -> MeasurementScope:
        """Return the semantic row scope declared by this ownership."""

        if self.object_name is not None:
            return MeasurementScope.OBJECT
        if not default.is_artifact:
            return default
        if self.source_image_name is not None:
            return MeasurementScope.SAMPLE
        return default

    @staticmethod
    def rows_declare_source_image(field_names: Iterable[str]) -> bool:
        """Return whether row fields own source-image qualification."""

        return MeasurementRowAxisField.SOURCE_IMAGE_NAME.value in field_names

    @property
    def qualifiers(self) -> tuple[MeasurementRowQualifier, ...]:
        qualifiers: list[MeasurementRowQualifier] = []
        if self.object_name is not None:
            qualifiers.append(
                MeasurementRowQualifier.non_empty(
                    field_name=MeasurementRowAxisField.OBJECT_NAME.value,
                    value=self.object_name,
                )
            )
        if self.source_image_name is not None:
            qualifiers.append(
                MeasurementRowQualifier.non_empty(
                    field_name=MeasurementRowAxisField.SOURCE_IMAGE_NAME.value,
                    value=self.source_image_name,
                )
            )
        return tuple(qualifiers)

    def annotate_rows(
        self, rows: Sequence[object] | ColumnarRows
    ) -> Sequence[object] | ColumnarRows:
        """Attach ownership qualifiers, copying only non-mutable row values."""
        qualifiers = self.qualifiers
        if not qualifiers:
            return rows
        if isinstance(rows, ColumnarRows):
            return QualifiedMeasurementColumnarRows(rows, qualifiers)
        if (
            rows
            and is_dataclass(type(rows[0]))
            and all(type(row) is type(rows[0]) for row in rows)
        ):
            return QualifiedMeasurementColumnarRows(
                DataclassMeasurementColumnarRows(rows),
                qualifiers,
            )
        return [self.annotate_row(row, qualifiers=qualifiers) for row in rows]

    def annotate_row(
        self,
        row: object,
        *,
        qualifiers: Sequence[MeasurementRowQualifier] | None = None,
    ) -> Mapping[str, object]:
        if qualifiers is None:
            qualifiers = self.qualifiers
        annotated_row: MutableMapping[str, object] = (
            row
            if isinstance(row, MutableMapping)
            else dict(measurement_row_mapping(row))
        )
        for qualifier in qualifiers:
            qualifier.apply(annotated_row)
        return annotated_row


@dataclass(slots=True)
class QualifiedMeasurementColumnarRows(
    DelegatedObjectMeasurementDomainMixin,
    RuntimeSliceProjectedMeasurementColumnarRows,
    DirectColumnMappingRowsMixin,
    MeasurementColumnarRowsView,
):
    """Columnar measurement rows with table-ownership qualifiers attached."""

    rows: ColumnarRows
    qualifiers: tuple[MeasurementRowQualifier, ...]

    def __post_init__(self) -> None:
        self.object_row_identity = self.rows.object_row_identity
        columns = dict(self.rows.columns)
        row_count = column_mapping_row_count(columns)
        qualifier_fields = tuple(
            qualifier.field_spec() for qualifier in self.qualifiers
        )
        self._fields = FieldSpec.merge_exact(
            (self.rows.fields, qualifier_fields),
            context="qualified columnar row fields",
        )
        for qualifier in self.qualifiers:
            columns[qualifier.field_name] = (qualifier.value,) * row_count
        self._columns = columns
        self.validate_fields()

    def __iter__(self):
        yield from self.iter_row_mappings()
