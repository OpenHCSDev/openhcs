from __future__ import annotations

import sqlite3
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace

from arraypipe.context.processing_context import ExecutingContext
from arraypipe.measurements.runtime_measurements import MeasurementScope
from arraypipe.payload.field_spec import FieldSpec

from openhcs.interop.cellprofiler.analyst_export_channel_specs import (
    CPAImageChannelSpec,
    CPAPropertyName,
)
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
)
from openhcs.interop.cellprofiler.analyst_projection_types import (
    CPAExperimentPropertyColumn,
    CPAPropertiesFile,
    CPARelationshipTable,
    _CPAObjectScope,
    _required_table_subject,
    _required_table_subject_name,
)
from openhcs.interop.cellprofiler.analyst_sqlite_writers import (
    CPASQLiteTableWriterMixin,
)
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)
from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerProjectedTable,
)
from openhcs.interop.cellprofiler.image_set_numbering import (
    CellProfilerImageSetNumbering,
)


@dataclass(frozen=True, slots=True)
class CellProfilerAnalystProjection:
    """Render-only CPA database view derived from runtime stores."""

    image_table: CellProfilerProjectedTable
    object_tables: tuple[CellProfilerProjectedTable, ...]
    relationship_tables: tuple[CPARelationshipTable, ...]
    experiment_table: CellProfilerProjectedTable
    image_channels: tuple[CPAImageChannelSpec, ...] = ()
    image_set_numbering: CellProfilerImageSetNumbering | None = None

    def database_column_names(
        self,
        settings: CellProfilerDatabaseExportSettings,
    ) -> tuple[str, ...]:
        """Return the complete raw field universe used by tables and properties."""

        names = [
            field_spec.name
            for table in (self.image_table, self.experiment_table, *self.object_tables)
            for field_spec in table.columns
        ]
        if settings.object_table_mode.uses_combined_objects:
            raw_dialect = CellProfilerDatabaseColumnDialect(settings.table_prefix)
            selected_object_tables = tuple(
                table
                for table in self.object_tables
                if settings.exports_object(
                    _required_table_subject_name(table, MeasurementScope.OBJECT)
                )
            )
            combined_table = CPASQLiteRenderer._combined_object_table(
                selected_object_tables,
                raw_dialect.combined_object_table_name(),
                raw_dialect,
            )
            names.extend(field_spec.name for field_spec in combined_table.columns)
        names.extend(
            field_spec.name
            for field_spec in CPAPropertiesRenderer.property_fields(
                settings,
                self.image_channels,
                self,
            )
        )
        return tuple(dict.fromkeys(names))

    def database_dialect(
        self,
        dialect: CellProfilerDatabaseColumnDialect,
        settings: CellProfilerDatabaseExportSettings,
    ) -> CellProfilerDatabaseColumnDialect:
        """Resolve this projection's single external column-name dialect."""

        mapping = dialect.column_name_mapping
        if mapping is not None:
            if mapping.maximum_length != settings.maximum_column_name_length:
                raise ValueError(
                    "CellProfiler projection dialect maximum-column length does "
                    "not match its export settings."
                )
            return dialect
        return dialect.with_column_names(
            self.database_column_names(settings),
            settings.maximum_column_name_length,
        )

    def for_projection_prepare_bundle(
        self,
        context: ExecutingContext | None,
        bundle: dict[str, bytes | str],
    ) -> None:
        """Handle projection presence for ExportToDatabaseModule.prepare_bundle."""
        if self.image_set_numbering is not None:
            self.image_set_numbering.observe_export_paths(context, tuple(bundle))


@dataclass(frozen=True)
class CPADialectRenderer:
    """Shared CellProfiler column-dialect state and resolution for CPA renderers."""

    dialect: CellProfilerDatabaseColumnDialect | None = None

    def _dialect(
        self,
        settings: CellProfilerDatabaseExportSettings,
        projection: CellProfilerAnalystProjection,
    ) -> CellProfilerDatabaseColumnDialect:
        dialect = self.dialect or CellProfilerDatabaseColumnDialect(
            settings.table_prefix
        )
        return projection.database_dialect(
            dialect,
            settings,
        )


@dataclass(frozen=True, slots=True)
class CPAPropertiesRenderer(CPADialectRenderer):
    """Render CPA properties text from a projection and export request."""

    @classmethod
    def _object_scopes(
        cls,
        settings: CellProfilerDatabaseExportSettings,
        projection: CellProfilerAnalystProjection,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> tuple[_CPAObjectScope, ...]:
        selected_object_tables = tuple(
            table
            for table in projection.object_tables
            if settings.exports_object(
                _required_table_subject_name(table, MeasurementScope.OBJECT)
            )
        )
        if settings.object_table_mode.uses_combined_objects:
            combined_name = dialect.combined_object_table_name()
            return (
                _CPAObjectScope(
                    object_name=None,
                    object_table_name=combined_name,
                    projected_object_table=CPASQLiteRenderer._combined_object_table(
                        selected_object_tables,
                        combined_name,
                        dialect,
                    ),
                    location_subject=settings.for_settings_property_fields_for_table(),
                    object_id_name=dialect.combined_object_id_field().name,
                ),
            )
        if settings.object_table_mode.is_per_object and selected_object_tables:
            return tuple(
                _CPAObjectScope(
                    object_name=_required_table_subject_name(
                        table, MeasurementScope.OBJECT
                    ),
                    object_table_name=table.table_name,
                    projected_object_table=table,
                    location_subject=subject,
                    object_id_name=dialect.for_subject(subject).object_id_field().name,
                )
                for table in selected_object_tables
                for subject in (
                    _required_table_subject(table, MeasurementScope.OBJECT),
                )
            )
        return (
            _CPAObjectScope(
                object_name=None,
                object_table_name="",
                projected_object_table=None,
                location_subject=None,
                object_id_name=None,
            ),
        )

    def render(
        self,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
    ) -> tuple[CPAPropertiesFile, ...]:
        if not settings.wants_properties_file:
            return ()
        dialect = self._dialect(settings, projection)
        return tuple(
            self._render_for_scope(
                settings=settings,
                image_channels=image_channels,
                projection=projection,
                dialect=dialect,
                scope=scope,
            )
            for scope in self._object_scopes(settings, projection, dialect)
        )

    def _render_for_scope(
        self,
        *,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
        dialect: CellProfilerDatabaseColumnDialect,
        scope: _CPAObjectScope,
    ) -> CPAPropertiesFile:
        properties = self._properties(
            settings=settings,
            image_channels=image_channels,
            projection=projection,
            dialect=dialect,
            scope=scope,
        )
        return CPAPropertiesFile(
            object_name=scope.object_name,
            file_name=scope.file_name(settings),
            properties=properties,
            text="\n".join(f"{key} = {value}" for key, value in properties.items())
            + "\n",
        )

    def _properties(
        self,
        *,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
        dialect: CellProfilerDatabaseColumnDialect,
        scope: _CPAObjectScope,
    ) -> Mapping[str, str]:
        object_table_name = scope.object_table_name
        property_fields = self._property_fields_for_scope(
            settings,
            image_channels,
            projection,
            scope,
            dialect,
        )
        rendered_columns = {
            property_name: ",".join(
                dialect.render_name(field_spec.name) for field_spec in fields
            )
            for property_name, fields in property_fields.items()
        }
        properties = {
            CPAPropertyName.DATABASE_TYPE.value: "sqlite",
            CPAPropertyName.SQLITE_FILE.value: settings.sqlite_file,
            CPAPropertyName.IMAGE_TABLE.value: projection.image_table.table_name,
            CPAPropertyName.OBJECT_TABLE.value: object_table_name,
            CPAPropertyName.IMAGE_ID.value: rendered_columns[CPAPropertyName.IMAGE_ID],
            CPAPropertyName.OBJECT_ID.value: rendered_columns[
                CPAPropertyName.OBJECT_ID
            ],
            CPAPropertyName.PLATE_ID.value: rendered_columns[CPAPropertyName.PLATE_ID],
            CPAPropertyName.WELL_ID.value: rendered_columns[CPAPropertyName.WELL_ID],
            CPAPropertyName.SERIES_ID.value: rendered_columns[
                CPAPropertyName.SERIES_ID
            ],
            CPAPropertyName.GROUP_ID.value: rendered_columns[CPAPropertyName.GROUP_ID],
            CPAPropertyName.TIMEPOINT_ID.value: rendered_columns[
                CPAPropertyName.TIMEPOINT_ID
            ],
            CPAPropertyName.CELL_X_LOCATION.value: rendered_columns[
                CPAPropertyName.CELL_X_LOCATION
            ],
            CPAPropertyName.CELL_Y_LOCATION.value: rendered_columns[
                CPAPropertyName.CELL_Y_LOCATION
            ],
            CPAPropertyName.CELL_Z_LOCATION.value: rendered_columns[
                CPAPropertyName.CELL_Z_LOCATION
            ],
            CPAPropertyName.IMAGE_PATH_COLUMNS.value: rendered_columns[
                CPAPropertyName.IMAGE_PATH_COLUMNS
            ],
            CPAPropertyName.IMAGE_FILE_COLUMNS.value: rendered_columns[
                CPAPropertyName.IMAGE_FILE_COLUMNS
            ],
            CPAPropertyName.IMAGE_NAMES.value: ",".join(
                channel.image_name for channel in image_channels
            ),
            CPAPropertyName.IMAGE_CHANNEL_COLORS.value: ",".join(
                channel.channel_color for channel in image_channels
            ),
            CPAPropertyName.CHANNELS_PER_IMAGE.value: ",".join(
                str(channel.channels_per_image) for channel in image_channels
            ),
            CPAPropertyName.IMAGE_THUMBNAIL_COLUMNS.value: rendered_columns[
                CPAPropertyName.IMAGE_THUMBNAIL_COLUMNS
            ],
            CPAPropertyName.IMAGE_CHANNEL_BLEND_MODES.value: "",
            CPAPropertyName.IMAGE_URL_PREPEND.value: settings.image_url_prepend,
            CPAPropertyName.OBJECT_NAME.value: "cell, cells,",
            CPAPropertyName.PLATE_TYPE.value: settings.plate_type or "None",
            CPAPropertyName.CLASSIFIER_IGNORE_COLUMNS.value: (
                "table_number_key_column, image_number_key_column, "
                "object_number_key_column"
            ),
            CPAPropertyName.IMAGE_TILE_SIZE.value: "50",
            CPAPropertyName.IMAGE_SIZE.value: "",
            CPAPropertyName.CLASSIFICATION_TYPE.value: (
                "image" if settings.classification_type == "image" else ""
            ),
            CPAPropertyName.TRAINING_SET.value: "",
            CPAPropertyName.AREA_SCORING_COLUMN.value: "",
            CPAPropertyName.CLASS_TABLE.value: (
                f"{settings.table_prefix}{settings.phenotype_class_table}"
                if settings.phenotype_class_table
                else ""
            ),
            CPAPropertyName.CHECK_TABLES.value: "no",
            CPAPropertyName.FORCE_BIOFORMATS.value: "no",
            CPAPropertyName.USE_LEGACY_FETCHER.value: "no",
            CPAPropertyName.PROCESS_3D.value: "False",
        }
        properties.update(
            {
                f"group_SQL_{group_name}": (
                    f"SELECT {columns} FROM {projection.image_table.table_name}"
                )
                for group_name, columns in settings.group_fields
            }
        )
        return properties

    @classmethod
    def property_fields(
        cls,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
    ) -> tuple[FieldSpec, ...]:
        """Return actual projected fields referenced by generated properties."""

        dialect = CellProfilerDatabaseColumnDialect(settings.table_prefix)
        return tuple(
            dict.fromkeys(
                field_spec
                for scope in cls._object_scopes(settings, projection, dialect)
                for fields in cls._property_fields_for_scope(
                    settings,
                    image_channels,
                    projection,
                    scope,
                    dialect,
                ).values()
                for field_spec in fields
            )
        )

    @classmethod
    def _property_fields_for_scope(
        cls,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
        scope: _CPAObjectScope,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> Mapping[CPAPropertyName, tuple[FieldSpec, ...]]:
        locations = scope.location_fields(dialect)
        image_table = projection.image_table
        return {
            CPAPropertyName.IMAGE_ID: cls._matching_fields(
                image_table,
                dialect.image_id_field().name,
            ),
            CPAPropertyName.OBJECT_ID: scope.object_id_fields(),
            CPAPropertyName.PLATE_ID: cls._matching_fields(
                image_table,
                dialect.metadata_field(FieldSpec(settings.plate_metadata)).name,
            ),
            CPAPropertyName.WELL_ID: cls._matching_fields(
                image_table,
                dialect.metadata_field(FieldSpec(settings.well_metadata)).name,
            ),
            CPAPropertyName.SERIES_ID: cls._matching_fields(
                image_table,
                dialect.group_field("Number").name,
            ),
            CPAPropertyName.GROUP_ID: cls._matching_fields(
                image_table,
                dialect.group_field("Number").name,
            ),
            CPAPropertyName.TIMEPOINT_ID: cls._matching_fields(
                image_table,
                dialect.group_field("Index").name,
            ),
            **locations,
            CPAPropertyName.IMAGE_PATH_COLUMNS: tuple(
                field_spec
                for channel in image_channels
                for field_spec in cls._matching_fields(
                    image_table,
                    dialect.for_source_image(channel.alias).path_field().name,
                )
            ),
            CPAPropertyName.IMAGE_FILE_COLUMNS: tuple(
                field_spec
                for channel in image_channels
                for field_spec in cls._matching_fields(
                    image_table,
                    dialect.for_source_image(channel.alias).file_field().name,
                )
            ),
            CPAPropertyName.IMAGE_THUMBNAIL_COLUMNS: tuple(
                field_spec
                for image_name in settings.thumbnail_image_names
                for field_spec in cls._matching_fields(
                    image_table,
                    dialect.for_source_image(image_name).thumbnail_field().name,
                )
            ),
        }

    @staticmethod
    def _matching_fields(
        table: CellProfilerProjectedTable,
        field_name: str,
    ) -> tuple[FieldSpec, ...]:
        return tuple(
            field_spec
            for field_spec in table.columns
            if field_spec.name == field_name
        )


@dataclass(frozen=True, slots=True)
class CPASQLiteRenderer(CPADialectRenderer, CPASQLiteTableWriterMixin):
    """Render a CPA projection as a self-contained SQLite database."""

    def __post_init__(self) -> None:
        if self.dialect is not None and not isinstance(
            self.dialect,
            CellProfilerDatabaseColumnDialect,
        ):
            raise TypeError(
                "CPASQLiteRenderer.dialect must be "
                "CellProfilerDatabaseColumnDialect, "
                f"got {type(self.dialect).__name__}."
            )

    def render(
        self,
        projection: CellProfilerAnalystProjection,
        settings: CellProfilerDatabaseExportSettings,
    ) -> bytes:
        """Return SQLite bytes for the exact projected image/object/relationship rows."""

        if not isinstance(projection, CellProfilerAnalystProjection):
            raise TypeError(
                "CPASQLiteRenderer.render requires CellProfilerAnalystProjection."
            )
        if not isinstance(settings, CellProfilerDatabaseExportSettings):
            raise TypeError(
                "CPASQLiteRenderer.render requires CellProfilerDatabaseExportSettings."
            )

        connection = sqlite3.connect(":memory:")
        try:
            connection.execute("PRAGMA foreign_keys = ON")
            connection.execute(
                'CREATE TABLE "Experiment" ('
                '"experiment_id" INTEGER PRIMARY KEY AUTOINCREMENT, '
                '"name" TEXT)'
            )
            connection.execute(
                'INSERT INTO "Experiment" ("name") VALUES (?)',
                (settings.experiment_name,),
            )
            connection.execute(
                'CREATE TABLE "Experiment_Properties" ('
                f'"{CPAExperimentPropertyColumn.EXPERIMENT_ID.value}" '
                "INTEGER NOT NULL, "
                f'"{CPAExperimentPropertyColumn.OBJECT_NAME.value}" TEXT NOT NULL, '
                f'"{CPAExperimentPropertyColumn.FIELD.value}" TEXT NOT NULL, '
                f'"{CPAExperimentPropertyColumn.VALUE.value}" longtext, '
                f'PRIMARY KEY ("{CPAExperimentPropertyColumn.EXPERIMENT_ID.value}", '
                f'"{CPAExperimentPropertyColumn.OBJECT_NAME.value}", '
                f'"{CPAExperimentPropertyColumn.FIELD.value}"))'
            )
            dialect = self._dialect(settings, projection)
            self._write_experiment_properties(
                connection,
                projection,
                settings,
                dialect,
            )
            if projection.image_table.columns:
                image_id_field = self._required_field(
                    projection.image_table,
                    dialect.image_id_field().name,
                )
                self._write_table(
                    connection,
                    dialect,
                    replace(
                        projection.image_table,
                        columns=dialect.ordered_measurement_fields(
                            projection.image_table.columns,
                            (image_id_field,),
                        ),
                    ),
                    primary_key=(image_id_field,),
                )
            if projection.experiment_table.columns or projection.experiment_table.rows:
                self._write_table(
                    connection,
                    dialect,
                    projection.experiment_table,
                )
            self._write_object_tables(
                connection,
                projection.object_tables,
                settings,
                dialect,
            )
            if settings.wants_relationship_tables and projection.relationship_tables:
                self._write_relationship_tables(
                    connection,
                    projection.relationship_tables,
                    dialect,
                )
            connection.commit()
            return bytes(connection.serialize())
        finally:
            connection.close()

    def _write_experiment_properties(
        self,
        connection: sqlite3.Connection,
        projection: CellProfilerAnalystProjection,
        settings: CellProfilerDatabaseExportSettings,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> None:
        if settings.object_table_mode.is_per_object:
            return
        properties_files = CPAPropertiesRenderer(dialect).render(
            settings,
            projection.image_channels,
            projection,
        )
        connection.executemany(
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
