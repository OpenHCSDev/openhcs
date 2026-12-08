"""Measurement row materialization and columnar view semantics."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import (
    Callable,
    Iterable,
    Iterator,
    Mapping,
    MutableMapping,
    Sequence,
)
from dataclasses import dataclass, field, fields as dataclass_fields, is_dataclass
from dataclasses import replace as dataclass_replace
from functools import lru_cache
from types import MappingProxyType
from typing import Any, ClassVar, TypeAlias, cast

from metaclass_registry import AutoRegisterMeta
from openhcs.core.axes.alias_property import AliasProperty
import numpy as np

from metaclass_registry.strategies import NominalTypeStrategyFamilyMixin
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.measurements.runtime_measurements import (
    DelegatedObjectMeasurementDomainMixin,
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementScope,
    MeasurementTable,
    measurement_axis_integer_domain,
    measurement_axis_integer_value,
)
from openhcs.core.payload.runtime_tabular_values import (
    ColumnarRows,
    MeasurementObjectRowIdentity,
    StoredColumnsMixin,
    measurement_row_mapping,
)
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_matching import source_component_metadata_value

from enum import Enum
from openhcs.core.axes.axis_declarations import AxisFamily


def columnar_row_values(rows: ColumnarRows, column: str) -> Sequence[object]:
    """Return one column from a nominal columnar payload."""
    return rows.column_values(column)


def projected_columnar_fields(
    rows: ColumnarRows,
    field_spec: FieldSpec,
) -> tuple[FieldSpec, ...]:
    """Return fields for a projection that adds or replaces one exact column."""
    return FieldSpec.merge_exact(
        (rows.fields, (field_spec,)),
        context="projected column fields",
    )


def column_mapping_row_count(columns: Mapping[str, Sequence[object]]) -> int:
    """Return row count for a concrete column mapping."""
    if not columns:
        return 0
    return len(next(iter(columns.values())))


def iter_measurement_rows(
    measurement_tables: Iterable[MeasurementTable],
) -> Iterator[object]:
    """Yield row payloads from measurement tables without materializing them."""
    for table in measurement_tables:
        yield from table.rows.iter_row_mappings()


def measurement_rows(
    measurement_tables: tuple[MeasurementTable, ...],
) -> tuple[object, ...]:
    """Flatten row payloads from measurement tables."""
    return tuple(iter_measurement_rows(measurement_tables))


def measurement_table_axis_values(
    table: MeasurementTable,
    axis: MeasurementRowAxisField,
) -> set[int]:
    """Return declared row-axis values for one measurement table."""
    axis_field = axis.value
    column_names = tuple(str(column) for column in table.rows.columns)
    if axis_field not in column_names:
        return set()
    return set(
        measurement_axis_integer_domain(
            columnar_row_values(table.rows, axis_field),
            axis,
        )
    )


MeasurementFeatureNameProjection: TypeAlias = Callable[
    [str, tuple[tuple[str, object], ...]],
    str,
]


class RuntimeSliceProjectedMeasurementColumnarRows(ColumnarRows):
    """Columnar measurement rows projected along a declared runtime-slice axis."""

    def value_for_slice(self, context: RuntimePlaneAxisValueProjection) -> Any:
        if context.axis.one_plane_per_runtime_slice:
            return MeasurementRowsAxisProjection.from_rows(
                self
            ).project_runtime_slice_index(context.require_plane_index())
        return self


class DeclaredObjectMeasurementDomainFlagColumnarRows(ColumnarRows):
    """Columnar measurement rows declaring object-domain coverage via a boolean field."""

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        """Return whether these rows span their declared object domain."""
        return bool(self.declared_object_measurement_domain_covered)


class DirectColumnMappingRowsMixin(ColumnarRows):
    """Columnar measurement rows yielding row mappings directly from ``_columns``."""

    def iter_row_mappings(self):
        columns = self._columns
        for row_index in range(len(self)):
            yield {
                field_name: values[row_index] for field_name, values in columns.items()
            }


class ObjectMeasurementColumnarRows(RuntimeSliceProjectedMeasurementColumnarRows):
    """Object measurement columns spanning their declared label domain."""

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        """Object-measurement carriers span their declared label domain."""
        return True

    def __iter__(self):
        yield from self.iter_row_mappings()


@dataclass(frozen=True, slots=True)
class MeasurementProjectedColumnarRows(
    RuntimeSliceProjectedMeasurementColumnarRows,
    DeclaredObjectMeasurementDomainFlagColumnarRows,
):
    """Columnar measurement rows with projected row-axis values."""

    columns: Mapping[str, Sequence[Any]]
    fields: tuple[FieldSpec, ...] = ()
    declared_object_measurement_domain_covered: bool = False
    object_row_identity: MeasurementObjectRowIdentity | None = None

    def __post_init__(self) -> None:
        self.validate_fields()

    @classmethod
    def from_columnar_rows(
        cls,
        rows: ColumnarRows,
        *,
        row_indices: Sequence[int] | None = None,
        declared_object_measurement_domain_covered: bool,
        object_row_identity: MeasurementObjectRowIdentity | None,
    ) -> MeasurementProjectedColumnarRows:
        """Project declared columns without reconstructing row mappings."""
        fields = rows.fields
        if row_indices is None:
            columns = {
                field_spec.name: rows.column_values(field_spec.name)
                for field_spec in fields
            }
        else:
            selected_indices = tuple(int(row_index) for row_index in row_indices)
            row_count = rows.row_count()
            invalid_indices = tuple(
                row_index
                for row_index in selected_indices
                if row_index < 0 or row_index >= row_count
            )
            if invalid_indices:
                raise IndexError(
                    "Columnar row projection indices are outside the row domain: "
                    f"{invalid_indices!r} for {row_count} rows."
                )
            numpy_indices = np.asarray(selected_indices, dtype=np.intp)

            def selected_values(field_spec: FieldSpec) -> Sequence[Any]:
                values = rows.column_values(field_spec.name)
                if isinstance(values, np.ndarray):
                    return values[numpy_indices]
                return tuple(values[row_index] for row_index in selected_indices)

            columns = {
                field_spec.name: selected_values(field_spec) for field_spec in fields
            }
        return cls(
            MappingProxyType(columns),
            fields=fields,
            declared_object_measurement_domain_covered=(
                declared_object_measurement_domain_covered
            ),
            object_row_identity=object_row_identity,
        )

    def __iter__(self):
        yield from self.iter_row_mappings()

    def __getitem__(
        self, row_index: int | slice
    ) -> Mapping[str, object] | tuple[Mapping[str, object], ...]:
        if not isinstance(row_index, (int, slice)):
            raise TypeError(
                f"{type(self).__name__} indices must be integers or slices, got "
                f"{type(row_index).__name__}."
            )
        if isinstance(row_index, slice):
            return tuple(
                self._row_mapping_at(selected_index)
                for selected_index in range(*row_index.indices(len(self)))
            )
        selected_index = row_index if row_index >= 0 else len(self) + row_index
        if selected_index < 0 or selected_index >= len(self):
            raise IndexError(row_index)
        return self._row_mapping_at(selected_index)

    def _row_mapping_at(self, row_index: int) -> Mapping[str, object]:
        return {
            field_name: value
            for field_name, values in self.columns.items()
            for value in (values[row_index],)
            if not is_structural_missing_measurement_cell(value)
        }

    def iter_row_mappings(self):
        columns = tuple(str(column) for column in self.columns)
        column_values = tuple(self.column_values(column) for column in columns)
        for row_index in range(len(self)):
            yield {
                field_name: values[row_index]
                for field_name, values in zip(columns, column_values, strict=True)
                if not is_structural_missing_measurement_cell(values[row_index])
            }


class _ColumnNamesMappingMixin(Mapping[str, Sequence[Any]]):
    """Shared Mapping interface over a declared ``column_names`` tuple."""

    __slots__ = ()
    column_names: tuple[str, ...]

    def __contains__(self, column_name: object) -> bool:
        return column_name in self.column_names

    def __iter__(self):
        return iter(self.column_names)

    def __len__(self) -> int:
        return len(self.column_names)


@dataclass(frozen=True, slots=True)
class ColumnarRowColumnOverlay(_ColumnNamesMappingMixin):
    """Lazy column mapping that overlays projected columns on an existing table."""

    base_columns: Mapping[str, Sequence[Any]]
    overlay_columns: Mapping[str, Sequence[Any]]
    column_names: tuple[str, ...] = field(init=False)

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "column_names",
            tuple(
                dict.fromkeys(
                    (
                        *(str(column) for column in self.base_columns),
                        *(str(column) for column in self.overlay_columns),
                    )
                )
            ),
        )

    def __getitem__(self, column_name: str) -> Sequence[Any]:
        if column_name in self.overlay_columns:
            return self.overlay_columns[column_name]
        return self.base_columns[column_name]


class MeasurementRowsAxisProjection(
    NominalTypeStrategyFamilyMixin,
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Project measurement rows along the OpenHCS runtime slice axis."""

    @classmethod
    def from_rows(
        cls,
        rows: Sequence[object] | ColumnarRows,
    ) -> MeasurementRowsAxisProjection:
        projection_type = cls.strategy_types_for_nominal_value(rows)[0]
        return cast(MeasurementRowsAxisProjection, projection_type(rows=rows))

    @staticmethod
    def row_has_axis(row: Mapping[str, object]) -> bool:
        return MeasurementRowAxisField.SLICE_INDEX.value in row

    @property
    @abstractmethod
    def has_rows(self) -> bool:
        """Return whether this projection has row payloads to project."""

    @property
    @abstractmethod
    def row_count(self) -> int:
        """Return the number of measurement rows represented by this projection."""

    @property
    @abstractmethod
    def columns(self) -> Mapping[str, Sequence[Any]]:
        """Return column vectors when the underlying rows are columnar."""

    @abstractmethod
    def declares_axis_field(self, axis: MeasurementRowAxisField) -> bool:
        """Return whether the row representation declares ``axis``."""

    @abstractmethod
    def has_axisless_rows(self, axis: MeasurementRowAxisField) -> bool:
        """Return whether any represented row omits an exact ``axis`` value."""

    @property
    def has_axis(self) -> bool:
        """Return whether rows declare the runtime slice coordinate."""
        return self.declares_axis_field(MeasurementRowAxisField.SLICE_INDEX)

    @abstractmethod
    def present_axis_values(self, field_name: str) -> tuple[int, ...]:
        """Return present integer value domain for one measurement row-axis field."""

    @abstractmethod
    def project_runtime_slice_index(
        self,
        slice_index: int,
    ) -> Sequence[object] | ColumnarRows:
        """Return rows stamped into one runtime slice."""

    @abstractmethod
    def remap_runtime_slice_indices(
        self,
        values: Mapping[int, int],
        *,
        axisless_value: int | None = None,
    ) -> Sequence[object] | ColumnarRows:
        """Return rows with declared runtime-slice values remapped exactly."""


@dataclass(frozen=True, slots=True)
class SequenceMeasurementRowsAxisProjection(MeasurementRowsAxisProjection):
    """Row-axis projection for row-sequence measurement payloads."""

    value_type = Sequence
    rows: Sequence[object]

    @property
    def has_rows(self) -> bool:
        return bool(self.rows)

    @property
    def row_count(self) -> int:
        return len(self.rows)

    @property
    def columns(self) -> Mapping[str, Sequence[Any]]:
        return MappingProxyType({})

    def declares_axis_field(self, axis: MeasurementRowAxisField) -> bool:
        return any(axis.value in measurement_row_mapping(row) for row in self.rows)

    def has_axisless_rows(self, axis: MeasurementRowAxisField) -> bool:
        return any(
            measurement_axis_integer_value(
                measurement_row_mapping(row).get(axis.value),
                axis,
            )
            is None
            for row in self.rows
        )

    def project_runtime_slice_index(
        self,
        slice_index: int,
    ) -> Sequence[object]:
        """Stamp runtime-slice index while preserving row dataclass types."""
        slice_index_field = MeasurementRowAxisField.SLICE_INDEX.value
        projected_rows: list[object] = []
        for row in self.rows:
            row_mapping = measurement_row_mapping(row)
            if (
                is_dataclass(row)
                and slice_index_field in row_mapping
                and slice_index_field in dataclass_init_field_names(type(row))
            ):
                projected_rows.append(
                    dataclass_replace(row, **{slice_index_field: int(slice_index)})
                )
                continue
            projected_row = dict(row_mapping)
            projected_row[slice_index_field] = int(slice_index)
            projected_rows.append(projected_row)
        return projected_rows

    def remap_runtime_slice_indices(
        self,
        values: Mapping[int, int],
        *,
        axisless_value: int | None = None,
    ) -> Sequence[object]:
        slice_index_field = MeasurementRowAxisField.SLICE_INDEX.value
        projected_rows: list[object] = []
        for row in self.rows:
            row_mapping = measurement_row_mapping(row)
            slice_index = measurement_axis_integer_value(
                row_mapping.get(slice_index_field),
                MeasurementRowAxisField.SLICE_INDEX,
            )
            if slice_index is None:
                if axisless_value is None:
                    projected_rows.append(row)
                    continue
                projected_row = dict(row_mapping)
                projected_row[slice_index_field] = int(axisless_value)
                projected_rows.append(projected_row)
                continue
            if slice_index not in values:
                raise ValueError(
                    "Measurement row runtime-slice remapping has no value for "
                    f"slice_index={slice_index}."
                )
            projected_index = int(values[slice_index])
            if (
                is_dataclass(row)
                and slice_index_field in row_mapping
                and slice_index_field in dataclass_init_field_names(type(row))
            ):
                projected_rows.append(
                    dataclass_replace(row, **{slice_index_field: projected_index})
                )
                continue
            projected_row = dict(row_mapping)
            projected_row[slice_index_field] = projected_index
            projected_rows.append(projected_row)
        return projected_rows

    def present_axis_values(self, field_name: str) -> tuple[int, ...]:
        """Return present integer axis values for one measurement row field."""
        axis = MeasurementRowAxisField(field_name)
        return tuple(
            dict.fromkeys(
                integer_value
                for row in (measurement_row_mapping(row) for row in self.rows)
                for integer_value in (
                    measurement_axis_integer_value(row.get(field_name), axis),
                )
                if integer_value is not None
            )
        )


def dataclass_init_field_names(row_type: type[object]) -> frozenset[str]:
    """Return constructor-backed dataclass field names for row replacement."""
    return frozenset(field.name for field in dataclass_fields(row_type) if field.init)


@dataclass(frozen=True, slots=True)
class ColumnarMeasurementRowsAxisProjection(
    StoredColumnsMixin,
    MeasurementRowsAxisProjection,
):
    """Row-axis projection for nominal columnar measurement payloads."""

    value_type = ColumnarRows
    rows: ColumnarRows
    _columns: Mapping[str, Sequence[Any]] = field(
        init=False,
        repr=False,
        compare=False,
    )

    def __post_init__(self) -> None:
        columns = self.rows.columns
        if isinstance(columns, Mapping) and all(
            isinstance(column, str) for column in columns
        ):
            object.__setattr__(self, "_columns", columns)
            return
        object.__setattr__(
            self,
            "_columns",
            MappingProxyType(
                {
                    str(column): columnar_row_values(self.rows, str(column))
                    for column in self.rows.columns
                }
            ),
        )

    @property
    def has_rows(self) -> bool:
        return self.rows.row_count() > 0

    @property
    def row_count(self) -> int:
        return self.rows.row_count()

    def declares_axis_field(self, axis: MeasurementRowAxisField) -> bool:
        return axis.value in self.columns

    @staticmethod
    def _integer_column(values: Sequence[object]) -> np.ndarray | None:
        """Admit a numeric integer vector without retaining mutable source state."""
        column = np.asarray(values)
        return column if column.ndim == 1 and column.dtype.kind in "biu" else None

    def has_axisless_rows(self, axis: MeasurementRowAxisField) -> bool:
        values = self.columns.get(axis.value)
        if values is None:
            return self.has_rows
        if self._integer_column(values) is not None:
            return False
        return any(
            measurement_axis_integer_value(value, axis) is None for value in values
        )

    def present_axis_values(self, field_name: str) -> tuple[int, ...]:
        """Return present integer axis values in their source encounter order."""
        values = self.columns.get(field_name, ())
        integers = self._integer_column(values)
        if integers is not None:
            domain, first_positions = np.unique(integers, return_index=True)
            return tuple(int(value) for value in domain[np.argsort(first_positions)])
        return measurement_axis_integer_domain(
            values, MeasurementRowAxisField(field_name)
        )

    def project_runtime_slice_index(
        self,
        slice_index: int,
    ) -> ColumnarRows:
        slice_index_field = MeasurementRowAxisField.SLICE_INDEX.value
        return MeasurementProjectedColumnarRows(
            ColumnarRowColumnOverlay(
                self.columns,
                MappingProxyType(
                    {slice_index_field: (int(slice_index),) * self.rows.row_count()}
                ),
            ),
            fields=projected_columnar_fields(
                self.rows,
                FieldSpec(slice_index_field, int),
            ),
            declared_object_measurement_domain_covered=(
                self.rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=self.rows.object_row_identity,
        )

    def remap_runtime_slice_indices(
        self,
        values: Mapping[int, int],
        *,
        axisless_value: int | None = None,
    ) -> ColumnarRows:
        slice_index_field = MeasurementRowAxisField.SLICE_INDEX.value
        if slice_index_field not in self.columns:
            if axisless_value is None:
                return self.rows
            return self.project_runtime_slice_index(axisless_value)
        source_values = self.columns[slice_index_field]
        integers = self._integer_column(source_values)
        if integers is not None:
            domain, inverse = np.unique(integers, return_inverse=True)
            remapped = []
            for value in domain:
                slice_index = int(value)
                if slice_index not in values:
                    raise ValueError(
                        "Measurement row runtime-slice remapping has no value for "
                        f"slice_index={slice_index!r}."
                    )
                remapped.append(int(values[slice_index]))
            integer_bounds = np.iinfo(np.int64)
            dtype = (
                np.int64
                if all(
                    integer_bounds.min <= value <= integer_bounds.max
                    for value in remapped
                )
                else object
            )
            projected_values = np.asarray(remapped, dtype=dtype)[inverse]
        else:
            projected_values = []
            for value in self.columns[slice_index_field]:
                if is_structural_missing_measurement_cell(value):
                    projected_values.append(
                        value if axisless_value is None else int(axisless_value)
                    )
                    continue
                slice_index = measurement_axis_integer_value(
                    value,
                    MeasurementRowAxisField.SLICE_INDEX,
                )
                if slice_index is None:
                    if axisless_value is None:
                        projected_values.append(value)
                        continue
                    projected_values.append(int(axisless_value))
                    continue
                if slice_index not in values:
                    raise ValueError(
                        "Measurement row runtime-slice remapping has no value for "
                        f"slice_index={slice_index!r}."
                    )
                projected_values.append(int(values[slice_index]))
        return MeasurementProjectedColumnarRows(
            ColumnarRowColumnOverlay(
                self.columns,
                MappingProxyType({slice_index_field: projected_values}),
            ),
            fields=projected_columnar_fields(
                self.rows,
                FieldSpec(slice_index_field, int),
            ),
            declared_object_measurement_domain_covered=(
                self.rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=self.rows.object_row_identity,
        )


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
class MeasurementColumnarRowsView(ColumnarRows):
    """Base for columnar measurement views that derive columns from another table."""

    _columns: Mapping[str, Sequence[object]] = field(
        init=False,
        repr=False,
        compare=False,
    )
    _fields: tuple[FieldSpec, ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    object_row_identity: MeasurementObjectRowIdentity | None = field(
        default=None,
        init=False,
    )

    columns: ClassVar[AliasProperty[Mapping[str, Sequence[object]]]] = AliasProperty(
        "_columns"
    )
    fields: ClassVar[AliasProperty[tuple[FieldSpec, ...]]] = AliasProperty("_fields")

    def iter_row_mappings(self) -> Iterator[Mapping[str, object]]:
        columns = tuple(str(column) for column in self.columns)
        column_values = tuple(self.column_values(column) for column in columns)
        for values in zip(*column_values, strict=True):
            yield {
                column: value
                for column, value in zip(columns, values, strict=True)
                if not is_structural_missing_measurement_cell(value)
            }


def columnar_row_count(rows: ColumnarRows) -> int:
    """Return row count for a nominal columnar payload."""
    return rows.row_count()


@dataclass(frozen=True, slots=True)
class ConcatenatedColumnarRowColumns(_ColumnNamesMappingMixin):
    """Lazy mapping over columns concatenated from multiple columnar batches."""

    row_batches: tuple[ColumnarRows, ...]
    column_names: tuple[str, ...]
    _batch_columns: tuple[Mapping[str, object], ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    _batch_row_counts: tuple[int, ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    _column_cache: dict[str, Sequence[object]] = field(
        default_factory=dict,
        init=False,
        repr=False,
        compare=False,
    )

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "_batch_columns",
            tuple(
                MappingProxyType({str(column): column for column in row_batch.columns})
                for row_batch in self.row_batches
            ),
        )
        object.__setattr__(
            self,
            "_batch_row_counts",
            tuple(columnar_row_count(row_batch) for row_batch in self.row_batches),
        )

    @classmethod
    def from_row_batches(
        cls,
        row_batches: tuple[ColumnarRows, ...],
        fields: tuple[FieldSpec, ...],
    ) -> ConcatenatedColumnarRowColumns:
        return cls(
            row_batches=row_batches,
            column_names=tuple(field_spec.name for field_spec in fields),
        )

    def __getitem__(self, column_name: str) -> Sequence[object]:
        if column_name not in self.column_names:
            raise KeyError(column_name)
        cached = self._column_cache.get(column_name)
        if cached is not None:
            return cached
        column_batches = tuple(
            (row_batch, batch_columns.get(column_name), row_count)
            for row_batch, batch_columns, row_count in zip(
                self.row_batches,
                self._batch_columns,
                self._batch_row_counts,
                strict=True,
            )
        )
        dense_columns = None
        if all(
            column_key is not None or not row_count
            for _row_batch, column_key, row_count in column_batches
        ):
            dense_columns = tuple(
                ColumnarRows.column_array(columnar_row_values(row_batch, column_key))
                for row_batch, column_key, _row_count in column_batches
                if column_key is not None
            )
            # Preserve the sparse join's object representation at a physical
            # dtype boundary, including declarations carried by empty batches.
            if not dense_columns or any(
                column.dtype != dense_columns[0].dtype for column in dense_columns[1:]
            ):
                dense_columns = None
        if dense_columns is not None:
            values = np.concatenate(dense_columns)
        else:
            values = np.empty(sum(self._batch_row_counts), dtype=object)
            values.fill(MEASUREMENT_SPARSE_CELL)
            row_offset = 0
            for row_batch, row_count, batch_columns in zip(
                self.row_batches,
                self._batch_row_counts,
                self._batch_columns,
                strict=True,
            ):
                column_key = batch_columns.get(column_name)
                if column_key is not None:
                    values[row_offset : row_offset + row_count] = columnar_row_values(
                        row_batch,
                        column_key,
                    )
                row_offset += row_count
        self._column_cache[column_name] = values
        return values


@dataclass(slots=True)
class ConcatenatedColumnarRows(MeasurementColumnarRowsView):
    """Columnar table view over multiple columnar row batches."""

    row_batches: tuple[ColumnarRows, ...]

    def __post_init__(self) -> None:
        self.object_row_identity = ColumnarRows.common_object_row_identity(
            self.row_batches
        )
        self._fields = FieldSpec.merge_exact(
            (row_batch.fields for row_batch in self.row_batches),
            context="concatenated columnar row fields",
        )
        self._columns = ConcatenatedColumnarRowColumns.from_row_batches(
            self.row_batches,
            self._fields,
        )
        self.validate_fields()

    def __len__(self) -> int:
        return sum(columnar_row_count(row_batch) for row_batch in self.row_batches)

    def row_count(self) -> int:
        return len(self)

    def flat_row_batches(self) -> tuple[ColumnarRows, ...]:
        return self.row_batches

    def map_row_batches(
        self,
        transform: Callable[[ColumnarRows], ColumnarRows],
    ) -> ColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(row_batch.map_row_batches(transform) for row_batch in self.row_batches)
        )

    def column_value_segments(
        self, column: str
    ) -> Iterable[tuple[int, Sequence[object]]]:
        if column not in self.columns:
            raise KeyError(column)
        cached = self.columns._column_cache.get(column)
        if cached is not None:
            yield 0, cached
            return
        offset = 0
        for row_batch in self.row_batches:
            if column in row_batch.columns:
                for local_offset, values in row_batch.column_value_segments(column):
                    yield offset + local_offset, values
            offset += row_batch.row_count()

    def bounded_column_values(self, column: str, row_stop: int) -> Sequence[object]:
        cached = self.columns._column_cache.get(column)
        if cached is not None:
            return cached[:row_stop]
        values = np.empty(min(max(0, row_stop), self.row_count()), dtype=object)
        values.fill(MEASUREMENT_SPARSE_CELL)
        for offset, segment in self.column_value_segments(column):
            if offset >= len(values):
                break
            count = min(len(segment), len(values) - offset)
            values[offset : offset + count] = segment[:count]
        return values

    def columnar_row_batches(
        self,
    ) -> Iterable[tuple[int, Mapping[str, Sequence[object]]]]:
        offset = 0
        for row_batch in self.row_batches:
            for count, columns in row_batch.columnar_row_batches():
                yield count, {
                    name: (
                        self.columns._column_cache[name][offset : offset + count]
                        if name in self.columns._column_cache
                        else columns[name]
                    )
                    for name in self.columns
                    if name in self.columns._column_cache or name in columns
                }
                offset += count

    @property
    def covers_declared_object_measurement_domain(self) -> bool:
        """Return whether every concatenated batch covers its declared domain."""
        return bool(self.row_batches) and all(
            row_batch.covers_declared_object_measurement_domain
            for row_batch in self.row_batches
        )

    def iter_row_mappings(self):
        for row_batch in self.row_batches:
            yield from row_batch.iter_row_mappings()


@dataclass(frozen=True, slots=True)
class ConcatenatedMeasurementRowsAxisProjection(ColumnarMeasurementRowsAxisProjection):
    """Project a concatenated table without erasing its batch schemas."""

    value_type = ConcatenatedColumnarRows
    rows: ConcatenatedColumnarRows

    def project_runtime_slice_index(
        self,
        slice_index: int,
    ) -> ConcatenatedColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(
                MeasurementRowsAxisProjection.from_rows(
                    row_batch
                ).project_runtime_slice_index(slice_index)
                for row_batch in self.rows.row_batches
            )
        )

    def remap_runtime_slice_indices(
        self,
        values: Mapping[int, int],
        *,
        axisless_value: int | None = None,
    ) -> ConcatenatedColumnarRows:
        return ConcatenatedColumnarRows(
            tuple(
                MeasurementRowsAxisProjection.from_rows(
                    row_batch
                ).remap_runtime_slice_indices(
                    values,
                    axisless_value=axisless_value,
                )
                for row_batch in self.rows.row_batches
            )
        )


@dataclass(slots=True)
class DataclassMeasurementColumnarRows(
    RuntimeSliceProjectedMeasurementColumnarRows,
    DirectColumnMappingRowsMixin,
):
    """Columnar view over homogeneous dataclass measurement rows."""

    rows: Sequence[object]
    row_type: type[object] | None = None
    _columns: Mapping[str, Sequence[object]] = field(
        init=False,
        repr=False,
        compare=False,
    )
    columns: ClassVar[AliasProperty[Mapping[str, Sequence[object]]]] = AliasProperty(
        "_columns"
    )
    _fields: tuple[FieldSpec, ...] = field(
        init=False,
        repr=False,
        compare=False,
    )
    fields: ClassVar[AliasProperty[tuple[FieldSpec, ...]]] = AliasProperty("_fields")

    def __post_init__(self) -> None:
        row_type = self.row_type
        if row_type is None:
            if not self.rows:
                raise TypeError(
                    "DataclassMeasurementColumnarRows requires row_type for zero rows."
                )
            row_type = type(self.rows[0])
        if not is_dataclass(row_type):
            raise TypeError(
                "DataclassMeasurementColumnarRows requires dataclass rows, "
                f"got {row_type.__name__}."
            )
        if not all(type(row) is row_type for row in self.rows):
            raise TypeError(
                "DataclassMeasurementColumnarRows requires homogeneous row types."
            )
        self.row_type = row_type
        self._fields = FieldSpec.from_dataclass_type(row_type)
        column_names = tuple(field_spec.name for field_spec in self._fields)
        row_mappings = tuple(measurement_row_mapping(row) for row in self.rows)
        self._columns = {
            column_name: tuple(row[column_name] for row in row_mappings)
            for column_name in column_names
        }
        self.validate_fields()

    def __len__(self) -> int:
        return len(self.rows)

    def __iter__(self):
        yield from self.iter_row_mappings()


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


def measurement_rows_with_source_provenance(
    rows: ColumnarRows,
    provenance: SourceImageProvenance,
) -> ColumnarRows:
    """Attach exact source coordinates to measurement rows.

    Runtime-plane provenance owns biological coordinates. Rows carrying the
    canonical ``slice_index`` receive the matching plane's coordinates; axisless
    rows receive only values common to the complete represented stack. Existing
    producer-declared biological coordinate columns require exact consistency.
    Producer-declared source-image ownership is retained, with runtime provenance
    filling only missing source-image values.
    """

    row_count = rows.row_count()
    if row_count == 0 or not provenance.has_values:
        return rows

    projection = MeasurementRowsAxisProjection.from_rows(rows)
    if not isinstance(projection, ColumnarMeasurementRowsAxisProjection):
        raise TypeError(
            "Measurement source-provenance projection requires schema-bearing "
            "ColumnarRows."
        )
    source_provenance = provenance.with_common_scalar_identity_from_planes()
    slice_field = MeasurementRowAxisField.SLICE_INDEX.value
    slice_values = projection.columns.get(slice_field)
    coordinate_columns: dict[str, tuple[object, ...]] = {}

    def metadata_for_row(row_index: int):
        if slice_values is None:
            return source_provenance.source_component_metadata
        slice_index = measurement_axis_integer_value(
            slice_values[row_index],
            MeasurementRowAxisField.SLICE_INDEX,
        )
        if slice_index is None:
            return source_provenance.source_component_metadata
        if slice_index < 0 or (
            source_provenance.source_plane_count
            and slice_index >= source_provenance.source_plane_count
        ):
            raise ValueError(
                "Measurement row source coordinate projection has "
                f"slice_index={slice_index}, but provenance declares "
                f"{source_provenance.source_plane_count} runtime plane(s)."
            )
        return source_provenance.component_metadata_for_plane(slice_index)

    metadata_by_row = tuple(metadata_for_row(index) for index in range(row_count))
    for component in AxisFamily.active().axes:
        values = tuple(
            (
                MEASUREMENT_SPARSE_CELL
                if (
                    value := source_component_metadata_value(
                        metadata_by_row[row_index] or {},
                        component,
                    )
                )
                is None
                else value
            )
            for row_index in range(row_count)
        )
        if not all(is_structural_missing_measurement_cell(value) for value in values):
            coordinate_columns[component.name] = values


    def source_names_for_row(row_index: int) -> tuple[str, ...]:
        if slice_values is None:
            return source_provenance.represented_source_image_names
        slice_index = measurement_axis_integer_value(
            slice_values[row_index],
            MeasurementRowAxisField.SLICE_INDEX,
        )
        if slice_index is None:
            return source_provenance.represented_source_image_names
        return source_provenance.source_image_names_for_plane(slice_index)

    overlay_columns: dict[str, Sequence[object]] = {}
    added_fields: list[FieldSpec] = []
    for field_name, projected_values in coordinate_columns.items():
        existing_values = projection.columns.get(field_name)
        if existing_values is None:
            overlay_columns[field_name] = projected_values
            added_fields.append(FieldSpec(field_name, str, required=False))
            continue
        reconciled_values: list[object] = []
        for row_index, (existing, projected) in enumerate(
            zip(existing_values, projected_values, strict=True)
        ):
            if existing is None or is_structural_missing_measurement_cell(existing):
                reconciled_values.append(projected)
                continue
            if is_structural_missing_measurement_cell(projected):
                reconciled_values.append(existing)
                continue
            if str(existing) != str(projected):
                raise ValueError(
                    "Measurement row source coordinate conflicts with runtime "
                    f"provenance for field {field_name!r}, row {row_index}: "
                    f"{existing!r} != {projected!r}."
                )
            reconciled_values.append(existing)
        overlay_columns[field_name] = tuple(reconciled_values)

    source_names = tuple(
        MEASUREMENT_SPARSE_CELL if len(names) != 1 else names[0]
        for row_index in range(row_count)
        for names in (source_names_for_row(row_index),)
    )
    if not all(is_structural_missing_measurement_cell(value) for value in source_names):
        source_field = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
        existing_source_names = projection.columns.get(source_field)
        if existing_source_names is None:
            overlay_columns[source_field] = source_names
            added_fields.append(FieldSpec(source_field, str, required=False))
        else:
            overlay_columns[source_field] = tuple(
                (
                    projected
                    if existing is None
                    or is_structural_missing_measurement_cell(existing)
                    else existing
                )
                for existing, projected in zip(
                    existing_source_names,
                    source_names,
                    strict=True,
                )
            )

    if not overlay_columns:
        return rows

    return MeasurementProjectedColumnarRows(
        ColumnarRowColumnOverlay(
            projection.columns,
            MappingProxyType(overlay_columns),
        ),
        fields=FieldSpec.merge_exact(
            (rows.fields, tuple(added_fields)),
            context="source-provenance-qualified measurement fields",
        ),
        declared_object_measurement_domain_covered=(
            rows.covers_declared_object_measurement_domain
        ),
        object_row_identity=rows.object_row_identity,
    )


class MeasurementTableRowLayout(str, Enum):
    """Nominal row layout for measurement tables."""

    LONG = "long"
    WIDE = "wide"


def measurement_table_row_layout_from_fields(
    fields: Iterable[FieldSpec],
) -> MeasurementTableRowLayout | None:
    """Return row layout declared by table fields when fields are authoritative."""
    return _measurement_table_row_layout_from_field_names(
        tuple((field.name for field in fields))
    )


@lru_cache(maxsize=256)
def _measurement_table_row_layout_from_field_names(
    field_names_tuple: tuple[str, ...],
) -> MeasurementTableRowLayout | None:
    """Return row layout declared by field names."""
    field_names = frozenset(field_names_tuple)
    if not field_names:
        return None
    has_feature_field = bool(
        field_names & MeasurementRowAxisField.feature_name_field_names()
    )
    has_value_field = bool(field_names & MeasurementRowValueField.field_names())
    if has_feature_field and (not has_value_field):
        raise ValueError(
            f"Long-form measurement table fields must declare both a feature field and a value field, got fields {sorted(field_names)!r}."
        )
    return (
        MeasurementTableRowLayout.LONG
        if has_feature_field
        else MeasurementTableRowLayout.WIDE
    )


