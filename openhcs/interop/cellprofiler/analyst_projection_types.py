from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from arraypipe.payload.field_spec import FieldSpec

from openhcs.interop.cellprofiler.analyst_export_channel_specs import CPAPropertyName
from openhcs.interop.cellprofiler.analyst_export_settings import CellProfilerDatabaseExportSettings
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerProjectedTable


class CellProfilerRelationshipProjectionName(str, Enum):
    """Canonical SQLite object names owned by CellProfiler relationships."""

    TYPES = "Per_RelationshipTypes"
    ROWS = "Per_Relationships"
    VIEW = "Per_RelationshipsView"


class CPAExperimentPropertyColumn(str, Enum):
    """Canonical columns in CellProfiler's Experiment_Properties table."""

    EXPERIMENT_ID = "experiment_id"
    OBJECT_NAME = "object_name"
    FIELD = "field"
    VALUE = "value"


@dataclass(frozen=True, slots=True)
class CPARelationshipTable:
    """Rows for one CPA relationship table."""

    table_name: str
    rows: tuple[Mapping[str, object], ...]
    relationship: str
    object_name1: str
    object_name2: str
    module_number: int | None = None


def _required_table_subject(
    table: CellProfilerProjectedTable,
    scope: MeasurementScope,
) -> MeasurementSubject:
    subject = table.subject
    if subject is None or subject.scope is not scope:
        raise ValueError(
            f"Projected table {table.table_name!r} requires a {scope.value} subject."
        )
    return subject


def _required_table_subject_name(
    table: CellProfilerProjectedTable,
    scope: MeasurementScope,
) -> str:
    subject = _required_table_subject(table, scope)
    return subject.for_subject_required_table_subject_name(table)


@dataclass(frozen=True, slots=True)
class CPAPropertiesFile:
    """One CellProfiler Analyst properties file render."""

    object_name: str | None
    file_name: str
    properties: Mapping[str, str]
    text: str


class CPADeclaredDtype(Enum):
    """Nominal owner for CPA declared column dtype semantics and SQLite spelling."""

    python_types: tuple[type, ...]
    aliases: tuple[str, ...]
    sqlite_type: str
    is_numeric: bool

    BOOL = ("bool", (bool,), ("bool", "boolean"), "INTEGER", False)
    INTEGER = (
        "integer",
        (int,),
        (
            "int",
            "integer",
            "int8",
            "int16",
            "int32",
            "int64",
            "uint8",
            "uint16",
            "uint32",
            "uint64",
        ),
        "INTEGER",
        True,
    )
    FLOAT = (
        "float",
        (float,),
        ("float", "float16", "float32", "float64"),
        "float",
        True,
    )
    REAL = ("real", (), ("real",), "REAL", True)
    DOUBLE = ("double", (), ("double",), "double", True)
    TEXT = ("text", (str,), ("str", "string", "text", "varchar"), "TEXT", False)
    BYTES = ("bytes", (bytes,), ("bytes", "longblob"), "longblob", False)
    BLOB = ("blob", (), ("blob",), "BLOB", False)

    def __new__(
        cls,
        value: str,
        python_types: tuple[type, ...],
        aliases: tuple[str, ...],
        sqlite_type: str,
        is_numeric: bool,
    ):
        member = object.__new__(cls)
        member._value_ = value
        member.python_types = python_types
        member.aliases = aliases
        member.sqlite_type = sqlite_type
        member.is_numeric = is_numeric
        return member

    def matches(self, dtype: object) -> bool:
        return any(dtype is py_type for py_type in self.python_types) or (
            dtype in self.aliases
        )

    @classmethod
    def match(cls, dtype: object) -> CPADeclaredDtype | None:
        for member in cls:
            if member.matches(dtype):
                return member
        return None


@dataclass(frozen=True, slots=True)
class _CPAObjectScope:
    """Resolved object-table scope for one CPA properties file."""

    object_name: str | None
    object_table_name: str
    projected_object_table: CellProfilerProjectedTable | None
    location_subject: MeasurementSubject | None
    object_id_name: str | None

    def file_name(self, settings: CellProfilerDatabaseExportSettings) -> str:
        sqlite_stem = Path(settings.sqlite_file).stem
        prefix = settings.table_prefix.rstrip("_")
        base_name = "_".join(part for part in (sqlite_stem, prefix) if part)
        if self.object_name is not None:
            return f"{base_name}_{self.object_name}.properties"
        return f"{base_name}.properties"

    def object_id_fields(self) -> tuple[FieldSpec, ...]:
        if self.projected_object_table is None or self.object_id_name is None:
            return ()
        return tuple(
            field_spec
            for field_spec in self.projected_object_table.columns
            if field_spec.name == self.object_id_name
        )

    def location_fields(
        self,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> dict[CPAPropertyName, tuple[FieldSpec, ...]]:
        location_axes = tuple(
            (CPAPropertyName.for_object_location_axis(axis_name), axis_name)
            for axis_name in dialect.object_location_axis_names()
        )
        if self.location_subject is None:
            return {property_name: () for property_name, _axis_name in location_axes}
        subject_dialect = dialect.for_subject(self.location_subject)
        return {
            property_name: (subject_dialect.object_location_field(axis_name),)
            for property_name, axis_name in location_axes
        }

from functools import singledispatch
from numbers import Integral, Real
from typing import TypeAlias
import numpy as np

SqliteScalarValue: TypeAlias = int | float | str | bytes | None

@singledispatch
def coerce_sqlite_scalar(value: object) -> SqliteScalarValue:
    raise TypeError(f"CPA SQLite rows require scalar values, got {type(value).__name__}.")

@coerce_sqlite_scalar.register(type(None))
def _(value: None) -> None:
    return None

@coerce_sqlite_scalar.register(bool)
def _(value: bool) -> int:
    return int(value)

@coerce_sqlite_scalar.register(int | float | str | bytes)
def _(value: int | float | str | bytes) -> SqliteScalarValue:
    return value

@coerce_sqlite_scalar.register(np.bool_)
def _(value: np.bool_) -> int:
    return int(bool(value))

@coerce_sqlite_scalar.register(np.integer | Integral)
def _(value: Integral) -> int:
    return int(value)

@coerce_sqlite_scalar.register(np.floating | Real)
def _(value: Real) -> float:
    return float(value)
