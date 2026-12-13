from __future__ import annotations

from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any, ClassVar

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

    @classmethod
    def image_identity_fields(cls, table_name: str) -> tuple[str, ...] | None:
        """Declare the two image endpoints of CellProfiler's saved edge tables."""
        if table_name not in (cls.ROWS.value, cls.VIEW.value):
            return None
        return tuple(f"image_number{endpoint}" for endpoint in (1, 2))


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
    rows: tuple[Mapping[str, Any], ...]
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


@dataclass(frozen=True, slots=True)
class CPADeclaredDtype(ABC):
    """Nominal owner for CPA declared column dtype semantics and SQLite spelling."""

    python_types: ClassVar[tuple[type, ...]] = ()
    aliases: ClassVar[tuple[str, ...]] = ()
    sqlite_type: ClassVar[str]
    is_numeric: ClassVar[bool] = False

    @classmethod
    def matches(cls, dtype: object) -> bool:
        return any(dtype is py_type for py_type in cls.python_types) or (
            dtype in cls.aliases
        )

    @classmethod
    def match(cls, dtype: object) -> type[CPADeclaredDtype] | None:
        for member in cls.__subclasses__():
            if member.matches(dtype):
                return member
        return None


class CPABoolDtype(CPADeclaredDtype):
    python_types = (bool,)
    aliases = ("bool", "boolean")
    sqlite_type = "INTEGER"


class CPAIntegerDtype(CPADeclaredDtype):
    python_types = (int,)
    aliases = (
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
    )
    sqlite_type = "INTEGER"
    is_numeric = True


class CPAFloatDtype(CPADeclaredDtype):
    python_types = (float,)
    aliases = ("float", "float16", "float32", "float64")
    sqlite_type = "float"
    is_numeric = True


class CPARealDtype(CPADeclaredDtype):
    aliases = ("real",)
    sqlite_type = "REAL"
    is_numeric = True


class CPADoubleDtype(CPADeclaredDtype):
    aliases = ("double",)
    sqlite_type = "double"
    is_numeric = True


class CPATextDtype(CPADeclaredDtype):
    python_types = (str,)
    aliases = ("str", "string", "text", "varchar")
    sqlite_type = "TEXT"


class CPABytesDtype(CPADeclaredDtype):
    python_types = (bytes,)
    aliases = ("bytes", "longblob")
    sqlite_type = "longblob"


class CPABlobDtype(CPADeclaredDtype):
    aliases = ("blob",)
    sqlite_type = "BLOB"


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
