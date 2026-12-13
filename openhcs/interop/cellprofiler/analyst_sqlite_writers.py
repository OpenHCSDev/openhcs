"""SQLite schema, table, combined-view, and relationship writers for CPA export."""

from __future__ import annotations

import sqlite3
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from numbers import Integral, Real
from types import MappingProxyType
from typing import Any

import numpy as np

from arraypipe.measurements.measurement_row_values import (
    is_structural_missing_measurement_cell,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementScope
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
)
from openhcs.interop.cellprofiler.analyst_projection_types import (
    CPADeclaredDtype,
    CPAExperimentPropertyColumn,
    CPAPropertiesFile,
    CPARelationshipTable,
    CellProfilerRelationshipProjectionName,
    _required_table_subject,
    _required_table_subject_name,
)
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)
from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerProjectedTable,
)


@dataclass(frozen=True, slots=True)
class CPASQLiteTableWriter:
    """SQLite table, combined-object, view, property, and relationship writer bound to one connection and dialect."""

    connection: sqlite3.Connection
    dialect: CellProfilerDatabaseColumnDialect

    def write_experiment_properties(
        self,
        properties_files: Sequence[CPAPropertiesFile],
    ) -> None:
        self.connection.executemany(
            'INSERT INTO "Experiment_Properties" '
            f'("{CPAExperimentPropertyColumn.EXPERIMENT_ID.value}", '
            f'"{CPAExperimentPropertyColumn.OBJECT_NAME.value}", '
            f'"{CPAExperimentPropertyColumn.FIELD.value}", '
            f'"{CPAExperimentPropertyColumn.VALUE.value}") '
            "VALUES (1, ?, ?, ?)",
            tuple(
                (
                    properties_file.object_name or "Object",
                    field,
                    value,
                )
                for properties_file in properties_files
                for field, value in properties_file.properties.items()
            ),
        )

    def write_object_tables(
        self,
        all_object_tables: Sequence[CellProfilerProjectedTable],
        settings: CellProfilerDatabaseExportSettings,
    ) -> None:
        dialect = self.dialect
        object_tables = tuple(
            table
            for table in all_object_tables
            if settings.exports_object(
                _required_table_subject_name(
                    table,
                    MeasurementScope.OBJECT,
                )
            )
        )
        if settings.object_table_mode.is_per_object:
            for object_table in object_tables:
                subject = _required_table_subject(
                    object_table,
                    MeasurementScope.OBJECT,
                )
                image_id_field = self._required_field(
                    object_table,
                    dialect.image_id_field().name,
                )
                object_id_field = self._required_field(
                    object_table,
                    dialect.for_subject(subject).object_id_field().name,
                )
                self.write_table(
                    replace(
                        object_table,
                        columns=dialect.ordered_measurement_fields(
                            object_table.columns,
                            (image_id_field, object_id_field),
                        ),
                    ),
                    primary_key=(image_id_field, object_id_field),
                )
            return

        combined_table_name = dialect.combined_object_table_name()
        if settings.object_table_mode.writes_combined_table:
            combined_table = self._combined_object_table(
                object_tables,
                combined_table_name,
                dialect,
            )
            image_id_field = self._required_field(
                combined_table,
                dialect.image_id_field().name,
            )
            object_id_field = self._required_field(
                combined_table,
                dialect.combined_object_id_field().name,
            )
            self.write_table(
                combined_table,
                primary_key=(image_id_field, object_id_field),
            )
            return

        source_tables: list[CellProfilerProjectedTable] = []
        for object_table in object_tables:
            subject = _required_table_subject(
                object_table,
                MeasurementScope.OBJECT,
            )
            image_id_field = self._required_field(
                object_table,
                dialect.image_id_field().name,
            )
            object_id_field = self._required_field(
                object_table,
                dialect.for_subject(subject).object_id_field().name,
            )
            ordered_table = replace(
                object_table,
                columns=dialect.ordered_measurement_fields(
                    object_table.columns,
                    (image_id_field, object_id_field),
                ),
            )
            self.write_table(
                ordered_table,
                primary_key=(image_id_field, object_id_field),
            )
            source_tables.append(ordered_table)
        self.write_combined_view(
            combined_table_name,
            source_tables,
        )

    @classmethod
    def _combined_object_table(
        cls,
        object_tables: Sequence[CellProfilerProjectedTable],
        table_name: str,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> CellProfilerProjectedTable:
        image_id = dialect.image_id_field()
        object_id = dialect.combined_object_id_field()
        combined_columns: tuple[FieldSpec, ...] = (image_id, object_id)
        batches: list[ColumnarRows] = []
        for object_table in sorted(
            object_tables,
            key=lambda table: _required_table_subject_name(
                table,
                MeasurementScope.OBJECT,
            ),
        ):
            subject = _required_table_subject(
                object_table,
                MeasurementScope.OBJECT,
            )
            source_image_id = cls._required_field(
                object_table,
                dialect.image_id_field().name,
            )
            source_object_id = cls._required_field(
                object_table,
                dialect.for_subject(subject).object_id_field().name,
            )
            nullable_columns = tuple(
                replace(field_spec, required=False)
                for field_spec in dialect.ordered_measurement_fields(
                    object_table.columns,
                    (source_image_id, source_object_id),
                )
                if field_spec != source_image_id
            )
            combined_columns = FieldSpec.merge_exact(
                (combined_columns, nullable_columns),
                context=f"CPA table {table_name!r} fields",
            )
            nullable_names = frozenset(
                field_spec.name for field_spec in nullable_columns
            )
            columns = {
                name: object_table.rows.column_values(name)
                for name in object_table.rows.columns
                if name in nullable_names
            }
            columns[image_id.name] = object_table.rows.column_values(
                source_image_id.name
            )
            columns[object_id.name] = object_table.rows.column_values(
                source_object_id.name
            )
            batch_fields = (image_id, object_id, *nullable_columns)
            batch_fields = FieldSpec.merge_exact(
                (batch_fields,), context="CPA combined fields"
            )
            columns = {field.name: columns[field.name] for field in batch_fields}
            batches.append(
                MeasurementSparseColumnarRows(
                    MappingProxyType(columns),
                    fields=batch_fields,
                )
            )
        return CellProfilerProjectedTable.from_columnar_batches(
            table_name=table_name,
            batches=batches,
            columns=combined_columns,
            identity_fields=(image_id.name, object_id.name),
        )

    def write_table(
        self,
        table: CellProfilerProjectedTable,
        *,
        primary_key: Sequence[FieldSpec] = (),
    ) -> None:
        dialect = self.dialect
        columns = dialect.ordered_fields(
            table.columns,
            tuple(primary_key),
        )
        if not columns:
            return
        primary_key_columns = tuple(primary_key)
        missing_primary_key = tuple(
            column for column in primary_key_columns if column not in columns
        )
        if missing_primary_key:
            raise ValueError(
                f"CPA table '{table.table_name}' primary key columns are undeclared: "
                f"{missing_primary_key!r}."
            )
        rendered_columns = tuple(
            (field_spec, dialect.render_name(field_spec.name)) for field_spec in columns
        )
        rendered_by_column = dict(rendered_columns)
        column_definitions: list[str] = []
        for field_spec, column_name in rendered_columns:
            sql_type = field_spec.for_field_spec_write_table(self, table)
            column_definitions.append(
                f"{self._quote_identifier(column_name)} {sql_type}"
            )
        if primary_key_columns:
            column_definitions.append(
                "PRIMARY KEY ("
                + ", ".join(
                    self._quote_identifier(rendered_by_column[column])
                    for column in primary_key_columns
                )
                + ")"
            )
        self.connection.execute(
            f"CREATE TABLE {self._quote_identifier(table.table_name)} "
            f"({', '.join(column_definitions)})"
        )
        placeholders = ", ".join("?" for _field in columns)
        insert_sql = (
            f"INSERT INTO {self._quote_identifier(table.table_name)} "
            f"({', '.join(self._quote_identifier(name) for _field, name in rendered_columns)}) "
            f"VALUES ({placeholders})"
        )
        values_by_column = []
        for field_spec in columns:
            if field_spec.name not in table.rows.columns:
                values_by_column.append([None] * table.rows.row_count())
                continue
            array = ColumnarRows.column_array(
                table.rows.column_values(field_spec.name)
            )
            if any(
                np.issubdtype(array.dtype, scalar_type)
                for scalar_type in (np.bool_, np.integer, np.floating, np.character)
            ):
                native_values = (
                    array.astype(float, copy=False).tolist()
                    if np.issubdtype(array.dtype, np.floating)
                    else array.tolist()
                )
                if np.issubdtype(array.dtype, np.bool_):
                    native_values = [int(value) for value in native_values]
            else:
                native_values = [
                    (
                        None
                        if is_structural_missing_measurement_cell(value)
                        else self._sqlite_value(value)
                    )
                    for value in array
                ]
            values_by_column.append(native_values)
        parameters = zip(*values_by_column, strict=True)
        self.connection.executemany(insert_sql, parameters)

    @staticmethod
    def _required_field(
        table: CellProfilerProjectedTable,
        field_name: str,
    ) -> FieldSpec:
        matches = tuple(
            field_spec for field_spec in table.columns if field_spec.name == field_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"Projected table {table.table_name!r} requires exactly one "
                f"field {field_name!r}, got {len(matches)}."
            )
        return matches[0]

    def write_combined_view(
        self,
        view_name: str,
        source_tables: Sequence[CellProfilerProjectedTable],
    ) -> None:
        if not source_tables:
            return
        dialect = self.dialect
        first_table = source_tables[0]
        image_id = dialect.render_name(dialect.image_id_field().name)
        object_id = dialect.render_name(dialect.combined_object_id_field().name)
        first_subject = _required_table_subject(
            first_table,
            MeasurementScope.OBJECT,
        )
        first_qualified_object_id = dialect.render_name(
            self._required_field(
                first_table,
                dialect.for_subject(first_subject).object_id_field().name,
            ).name
        )
        selected_columns = [
            f"{self._quote_identifier(first_table.table_name)}.{self._quote_identifier(image_id)}"
            f" AS {self._quote_identifier(image_id)}",
            f"{self._quote_identifier(first_table.table_name)}."
            f"{self._quote_identifier(first_qualified_object_id)}"
            f" AS {self._quote_identifier(object_id)}",
            *(
                f"{self._quote_identifier(table.table_name)}."
                f"{self._quote_identifier(dialect.render_name(field_spec.name))}"
                for table in source_tables
                for field_spec in table.columns
                if field_spec.name != dialect.image_id_field().name
            ),
        ]
        joins = []
        for table in source_tables[1:]:
            subject = _required_table_subject(table, MeasurementScope.OBJECT)
            qualified_object_id = dialect.render_name(
                self._required_field(
                    table,
                    dialect.for_subject(subject).object_id_field().name,
                ).name
            )
            joins.append(
                f"INNER JOIN {self._quote_identifier(table.table_name)} ON "
                f"{self._quote_identifier(first_table.table_name)}."
                f"{self._quote_identifier(image_id)} = "
                f"{self._quote_identifier(table.table_name)}."
                f"{self._quote_identifier(image_id)} AND "
                f"{self._quote_identifier(first_table.table_name)}."
                f"{self._quote_identifier(first_qualified_object_id)} = "
                f"{self._quote_identifier(table.table_name)}."
                f"{self._quote_identifier(qualified_object_id)}"
            )
        self.connection.execute(
            f"CREATE VIEW {self._quote_identifier(view_name)} AS "
            f"SELECT {', '.join(selected_columns)} "
            f"FROM {self._quote_identifier(first_table.table_name)} " + " ".join(joins)
        )

    def write_relationship_tables(
        self,
        relationship_tables: Sequence[CPARelationshipTable],
    ) -> None:
        connection = self.connection
        dialect = self.dialect
        type_table = dialect.relationship_table_name(
            CellProfilerRelationshipProjectionName.TYPES.value
        )
        relationship_table = dialect.relationship_table_name(
            CellProfilerRelationshipProjectionName.ROWS.value
        )
        relationship_view = dialect.relationship_table_name(
            CellProfilerRelationshipProjectionName.VIEW.value
        )
        type_unique = dialect.relationship_table_name("RelationshipTypesUnique")
        relationship_unique = dialect.relationship_table_name("RelationshipUnique")
        foreign_key = dialect.relationship_table_name("RRTypeIdFK")
        first_index = dialect.relationship_table_name("IRelationships1")
        second_index = dialect.relationship_table_name("IRelationships2")

        connection.execute(
            f"CREATE TABLE {self._quote_identifier(type_table)} ("
            '"relationship_type_id" INTEGER PRIMARY KEY, '
            '"module_number" INTEGER, '
            '"relationship" varchar(255), '
            '"object_name1" varchar(255), '
            '"object_name2" varchar(255), '
            f"CONSTRAINT {self._quote_identifier(type_unique)} UNIQUE ("
            '"relationship_type_id", "module_number", "relationship", '
            '"object_name1", "object_name2"))'
        )
        connection.execute(
            f"CREATE TABLE {self._quote_identifier(relationship_table)} ("
            '"relationship_type_id" INTEGER, '
            '"image_number1" INTEGER, '
            '"object_number1" INTEGER, '
            '"image_number2" INTEGER, '
            '"object_number2" INTEGER, '
            f"CONSTRAINT {self._quote_identifier(foreign_key)} FOREIGN KEY ("
            '"relationship_type_id") REFERENCES '
            f'{self._quote_identifier(type_table)} ("relationship_type_id"), '
            f"CONSTRAINT {self._quote_identifier(relationship_unique)} UNIQUE ("
            '"relationship_type_id", "image_number1", "object_number1", '
            '"image_number2", "object_number2"))'
        )

        for relationship_type_id, relationship in enumerate(
            relationship_tables,
            start=1,
        ):
            connection.execute(
                f"INSERT INTO {self._quote_identifier(type_table)} ("
                '"relationship_type_id", "module_number", "relationship", '
                '"object_name1", "object_name2") VALUES (?, ?, ?, ?, ?)',
                (
                    relationship_type_id,
                    relationship.module_number,
                    relationship.relationship,
                    relationship.object_name1,
                    relationship.object_name2,
                ),
            )
            connection.executemany(
                f"INSERT OR IGNORE INTO {self._quote_identifier(relationship_table)} ("
                '"relationship_type_id", "image_number1", "object_number1", '
                '"image_number2", "object_number2") VALUES (?, ?, ?, ?, ?)',
                tuple(
                    (
                        relationship_type_id,
                        self._required_relationship_int(row, "image_number1"),
                        self._required_relationship_int(row, "object_number1"),
                        self._required_relationship_int(row, "image_number2"),
                        self._required_relationship_int(row, "object_number2"),
                    )
                    for row in relationship.rows
                ),
            )

        connection.execute(
            f"CREATE INDEX {self._quote_identifier(first_index)} ON "
            f"{self._quote_identifier(relationship_table)} ("
            '"image_number1", "object_number1", "relationship_type_id")'
        )
        connection.execute(
            f"CREATE INDEX {self._quote_identifier(second_index)} ON "
            f"{self._quote_identifier(relationship_table)} ("
            '"image_number2", "object_number2", "relationship_type_id")'
        )
        connection.execute(
            f"CREATE VIEW {self._quote_identifier(relationship_view)} AS SELECT "
            'T."module_number", T."relationship", T."object_name1", '
            'T."object_name2", R."image_number1", R."object_number1", '
            'R."image_number2", R."object_number2" FROM '
            f"{self._quote_identifier(type_table)} T JOIN "
            f"{self._quote_identifier(relationship_table)} R ON "
            'T."relationship_type_id" = R."relationship_type_id"'
        )

    @staticmethod
    def _required_relationship_int(row: Mapping[str, Any], field_name: str) -> int:
        if field_name not in row:
            raise ValueError(f"CPA relationship row requires field '{field_name}'.")
        value = row[field_name]
        if isinstance(value, bool) or not isinstance(value, Integral):
            raise TypeError(
                f"CPA relationship field '{field_name}' must be an integer, "
                f"got {value!r}."
            )
        return int(value)

    @staticmethod
    def _declared_sqlite_type(dtype: object) -> str:
        matched = CPADeclaredDtype.match(dtype)
        if matched is not None:
            return matched.sqlite_type
        if isinstance(dtype, str) and dtype.strip():
            return dtype
        raise TypeError(f"Unsupported declared CPA SQLite dtype {dtype!r}.")

    @classmethod
    def _sqlite_type(
        cls,
        rows: ColumnarRows,
        field_name: str,
    ) -> str:
        source = (
            rows.column_values(field_name) if field_name in rows.columns else ()
        )
        values = tuple(
            cls._sqlite_value(value)
            for value in source
            if value is not None and not is_structural_missing_measurement_cell(value)
        )
        if not values:
            return "TEXT"
        if all(
            isinstance(value, int) and not isinstance(value, bool) for value in values
        ):
            return "INTEGER"
        if all(
            isinstance(value, (int, float)) and not isinstance(value, bool)
            for value in values
        ):
            return "REAL"
        if all(isinstance(value, bytes) for value in values):
            return "BLOB"
        return "TEXT"

    @staticmethod
    def _sqlite_value(value: Any) -> int | float | str | bytes | None:
        # Native SQLite scalars already satisfy the transport contract. Numeric
        # ABC admission is only needed for non-native scalar implementations.
        if value is None or type(value) in (int, float, str, bytes):
            return value
        if isinstance(value, bool):
            return int(value)
        if isinstance(value, np.floating):
            return float(value)
        if isinstance(value, (str, bytes)):
            return value
        if isinstance(value, Integral):
            return int(value)
        if isinstance(value, Real):
            return float(value)
        raise TypeError(
            f"CPA SQLite rows require scalar values, got {type(value).__name__}."
        )

    @staticmethod
    def _quote_identifier(identifier: str) -> str:
        if not isinstance(identifier, str) or not identifier:
            raise ValueError("SQLite identifiers must be non-empty strings.")
        return '"' + identifier.replace('"', '""') + '"'
