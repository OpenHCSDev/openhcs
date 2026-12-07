"""CellProfiler Analyst export projections.

This module intentionally builds render-only CPA views from existing OpenHCS
runtime artifacts. It does not make CPA tables a new semantic authority.
"""
from __future__ import annotations

from abc import ABC, abstractmethod


from openhcs.core.object_labels.runtime_relationships import ObjectRelationship
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.interop.cellprofiler.analyst_export_rows import (
    CPATableRowProjection,
    _merge_projected_row_values,
)
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
    CellProfilerObjectTableMode,
    CPAImageChannelSpec,
    CPAPropertyName,
)

from collections import defaultdict
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from enum import Enum
from numbers import Integral, Real
from pathlib import Path
from types import MappingProxyType
import sqlite3
from typing import cast, Any

import numpy as np

from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementBearingArtifactType,
    RelationshipsArtifactType,
)
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.measurements.measurement_row_materialization import (
    ConcatenatedColumnarRows,
    MEASUREMENT_SPARSE_CELL,
    MeasurementSparseColumnarRows,
    is_structural_missing_measurement_cell,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    RuntimeScopedMeasurementTable,
    MeasurementScope,
    MeasurementSubject,
)
from openhcs.core.artifact_store.runtime_stores import RuntimeArtifactBatch, StoredRuntimeValue
from openhcs.core.measurements.runtime_measurements import (
    MeasurementTable,
)
from openhcs.core.source.source_image_provenance import source_component_metadata_consensus
from openhcs.core.source.source_bindings import CompiledSourceBindingPlan
from openhcs.core.source.source_metadata import SourceMetadataScalar

from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
    CellProfilerExperimentProjectionField,
    CellProfilerImageAggregateStatistic,
    CellProfilerProjectedTable,
    CellProfilerSourceImageProjectionField,
)
from openhcs.interop.cellprofiler.image_set_numbering import CellProfilerImageSetNumbering
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule

_INDEX_LENGTH_NUMBER_ROSTER: tuple[str, ...] = ('Index', 'Length', 'Number')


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
        if settings.object_table_mode is not CellProfilerObjectTableMode.PER_OBJECT:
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

    def for_projection_prepare_bundle(self, context: ExecutingContext | None, bundle: dict[str, bytes | str]) -> None:
        """Handle projection presence for ExportToDatabaseModule.prepare_bundle."""
        if self.image_set_numbering is not None:
            self.image_set_numbering.observe_export_paths(context, tuple(bundle))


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
class CellProfilerAnalystProjectionBuilder:
    """Build CPA projection records from typed OpenHCS runtime values."""

    source_binding_plan: CompiledSourceBindingPlan
    dialect: CellProfilerDatabaseColumnDialect | None = None
    context: ExecutingContext | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.source_binding_plan, CompiledSourceBindingPlan):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.source_binding_plan must be "
                "CompiledSourceBindingPlan."
            )
        if self.dialect is not None and not isinstance(
            self.dialect,
            CellProfilerDatabaseColumnDialect,
        ):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.dialect must be "
                "CellProfilerDatabaseColumnDialect, got "
                f"{type(self.dialect).__name__}."
            )

    def build(
        self,
        artifact_batch: RuntimeArtifactBatch,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        *,
        map_partition_invocations: (
            Callable[[Callable[[object], object], Sequence[object]], tuple[object, ...]]
            | None
        ) = None,
    ) -> CellProfilerAnalystProjection:
        if not isinstance(artifact_batch, RuntimeArtifactBatch):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.build requires "
                "RuntimeArtifactBatch."
            )
        if not isinstance(settings, CellProfilerDatabaseExportSettings):
            raise TypeError(
                "CellProfilerAnalystProjectionBuilder.build requires "
                "CellProfilerDatabaseExportSettings."
            )
        self._validate_image_channels(artifact_batch, image_channels)
        image_inputs = ArtifactSpecCollection(
            artifact_batch.specs_of_type(ImageArtifactType)
        )
        if settings.write_image_thumbnails:
            for image_name in settings.thumbnail_image_names:
                image_inputs.require_by_name_and_artifact_type(
                    image_name, ImageArtifactType
                )

        dialect = self._dialect(settings)
        row_projection = CPATableRowProjection(
            dialect,
            CellProfilerImageSetNumbering(
                artifact_batch.source_image_set_identity_policy
            ),
            self.context,
        )
        image_subject = MeasurementSubject(MeasurementScope.SAMPLE, CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE))
        image_rows_by_number: dict[
            int,
            dict[str, Any],
        ] = {}
        source_metadata_by_image_number: dict[
            int,
            list[Mapping[str, SourceMetadataScalar]],
        ] = defaultdict(list)
        image_columns: tuple[FieldSpec, ...] = (
            row_projection.dialect.image_id_field(),
            *(
                field_spec
                for channel in image_channels
                for field_spec in (
                    dialect.source_image_path_field(channel.alias),
                    dialect.source_image_file_field(channel.alias),
                    *(
                        dialect.source_image_feature_field(
                            channel.alias,
                            feature.field_spec,
                        )
                        for feature in CellProfilerSourceImageProjectionField
                    ),
                )
            ),
            *(
                dialect.group_field(group_name)
                for group_name in _INDEX_LENGTH_NUMBER_ROSTER
            ),
            *(
                dialect.thumbnail_field(image_name)
                for image_name in settings.thumbnail_image_names
            ),
        )
        experiment_rows: list[Mapping[str, Any]] = []
        experiment_columns = tuple(
            field.field_spec for field in CellProfilerExperimentProjectionField
        )
        object_rows_by_subject: dict[
            MeasurementSubject,
            list[ColumnarRows],
        ] = {}
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ] = {}
        relationship_rows_by_name: dict[str, list[Mapping[str, Any]]] = defaultdict(
            list
        )
        relationship_declarations_by_name: dict[
            str,
            tuple[str, str, str, int | None],
        ] = {}

        measurement_inputs = frozenset(
            (spec.name, spec.artifact_type)
            for spec in artifact_batch.input_specs
            if issubclass(spec.artifact_type, MeasurementBearingArtifactType)
        )
        measurement_tables = {
            axis_id: tuple(
                RuntimeScopedMeasurementTable(
                    table,
                    record_identity=record.location.path,
                    execution_scope=record.key.scope,
                )
                for record in records
                if (record.key.name, record.key.artifact_type) in measurement_inputs
                for table in record.key.artifact_type.measurement_tables(
                    record,
                    CELLPROFILER_MEASUREMENT_DIALECT,
                )
            )
            for axis_id, records in artifact_batch.records_by_axis.items()
        }
        image_records = artifact_batch.records_of_type(ImageArtifactType)
        relationship_records = artifact_batch.records_of_type(RelationshipsArtifactType)
        sources_by_axis = {
            axis_id: tuple(
                row_projection.image_provenance_sources(
                    measurement_tables[axis_id], image_records[axis_id], image_channels
                )
            )
            for axis_id in artifact_batch.records_by_axis
        }
        projected_by_axis = {}
        # Source-bound thumbnail loading remains the original serial owner.
        # Its pixel materialization cannot be duplicated merely to admit numbers.
        if (
            map_partition_invocations is not None
            and len(measurement_tables) > 1
            and not settings.write_image_thumbnails
        ):
            partition_rows = {}
            for axis_id, tables in measurement_tables.items():
                partition_rows[axis_id] = tuple(
                    (
                        (
                            scoped.table.rows
                            if scoped.table.subject.scope is MeasurementScope.RUN
                            else row_projection.image_set_numbering.project_measurement_rows(
                                scope=scoped.execution_scope, table=scoped.table
                            )
                        )
                        if scoped.table.subject.scope
                        in {
                            MeasurementScope.SAMPLE,
                            MeasurementScope.OBJECT,
                            MeasurementScope.RUN,
                        }
                        else None
                    )
                    for scoped in tables
                )
                for provenance, scope, alias in sources_by_axis[axis_id]:
                    row_projection.image_numbers_for_provenance(
                        provenance, scope=scope, owner=alias
                    )
                if settings.wants_relationship_tables:
                    for record in relationship_records[axis_id]:
                        row_projection.image_numbers_for_relationship(
                            record, cast(ObjectRelationship, record.data)
                        )
            worker_projection = replace(row_projection, context=None)
            projected_partitions = map_partition_invocations(
                CellProfilerAnalystProjectionBuilder.project_measurement_partition,
                tuple(
                    (worker_projection, tables, partition_rows[axis_id])
                    for axis_id, tables in measurement_tables.items()
                ),
            )
            projected_by_axis = dict(
                zip(measurement_tables, projected_partitions, strict=True)
            )
        for axis_id in artifact_batch.records_by_axis:
            prepared = projected_by_axis.get(axis_id)
            if prepared is None:
                image_columns, experiment_columns = self._collect_measurements(
                    tables=measurement_tables[axis_id],
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                    image_columns=image_columns,
                    experiment_rows=experiment_rows,
                    experiment_columns=experiment_columns,
                    object_rows_by_subject=object_rows_by_subject,
                    object_columns_by_subject=object_columns_by_subject,
                )
            else:
                image_columns, experiment_columns = self._collect_partition(
                    prepared,
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                    image_columns=image_columns,
                    experiment_rows=experiment_rows,
                    experiment_columns=experiment_columns,
                    object_rows_by_subject=object_rows_by_subject,
                    object_columns_by_subject=object_columns_by_subject,
                )
            for provenance, scope, alias in sources_by_axis[axis_id]:
                row_projection.collect_image_provenance(
                    provenance,
                    scope=scope,
                    source_image_name=alias,
                    image_rows_by_number=image_rows_by_number,
                    source_metadata_by_image_number=source_metadata_by_image_number,
                )
            row_projection.collect_source_bound_image_provenance(
                source_binding_plan=self.source_binding_plan,
                image_inputs=image_inputs,
                image_channels=image_channels,
                axis_id=axis_id,
                settings=settings,
                image_rows_by_number=image_rows_by_number,
                source_metadata_by_image_number=source_metadata_by_image_number,
            )
            if settings.write_image_thumbnails:
                self._collect_image_thumbnails(
                    image_inputs=image_inputs,
                    records=image_records[axis_id],
                    settings=settings,
                    row_projection=row_projection,
                    image_rows_by_number=image_rows_by_number,
                )
            if settings.wants_relationship_tables:
                self._collect_relationships(
                    records=relationship_records[axis_id],
                    row_projection=row_projection,
                    relationship_rows_by_name=relationship_rows_by_name,
                    relationship_declarations_by_name=(
                        relationship_declarations_by_name
                    ),
                )
        all_measurement_tables = tuple(
            scoped_table.table
            for tables in measurement_tables.values()
            for scoped_table in tables
        )
        for table in CellProfilerModule.derive_experiment_measurement_tables(
            all_measurement_tables
        ):
            image_columns, experiment_columns = self._collect_measurement_table(
                table=table,
                scope=None,
                row_projection=row_projection,
                image_rows_by_number=image_rows_by_number,
                image_columns=image_columns,
                experiment_rows=experiment_rows,
                experiment_columns=experiment_columns,
                object_rows_by_subject=object_rows_by_subject,
                object_columns_by_subject=object_columns_by_subject,
            )
        source_metadata_columns = self._collect_common_source_metadata(
            source_metadata_by_image_number=source_metadata_by_image_number,
            declared_fields=self.source_binding_plan.metadata_fields,
            row_projection=row_projection,
            image_rows_by_number=image_rows_by_number,
        )
        image_columns = FieldSpec.merge_exact(
            (image_columns, source_metadata_columns),
            context=f"CPA table {dialect.image_table_name()!r} fields",
        )
        self._collect_image_group_values(
            image_rows_by_number,
            row_projection=row_projection,
        )

        if projected_by_axis:
            # Numbering keys include the axis namespace. Complete axis joins
            # therefore have disjoint object identities and need no global join.
            object_tables = tuple(
                CellProfilerProjectedTable(
                    table_name=row_projection.dialect.object_table_name(
                        subject.object_name
                    ),
                    rows=ConcatenatedColumnarRows(tuple(rows)),
                    columns=object_columns_by_subject[subject],
                    subject=subject,
                )
                for subject, rows in object_rows_by_subject.items()
            )
        else:
            object_tables = self._join_object_tables(
                object_rows_by_subject,
                object_columns_by_subject,
                row_projection=row_projection,
            )
        image_columns = self._collect_image_aggregates(
            settings=settings,
            object_tables=tuple(_item for table in object_tables for _item in table.for_table_build(settings)),
            image_rows_by_number=image_rows_by_number,
            image_columns=image_columns,
            row_projection=row_projection,
        )
        relationship_tables = tuple(
            CPARelationshipTable(
                table_name=dialect.relationship_table_name(table_name),
                rows=tuple(rows),
                relationship=relationship_declarations_by_name[table_name][0],
                object_name1=relationship_declarations_by_name[table_name][1],
                object_name2=relationship_declarations_by_name[table_name][2],
                module_number=relationship_declarations_by_name[table_name][3],
            )
            for table_name, rows in relationship_rows_by_name.items()
        )
        return CellProfilerAnalystProjection(
            image_table=CellProfilerProjectedTable(
                table_name=dialect.image_table_name(),
                rows=tuple(
                    row for _image_number, row in sorted(image_rows_by_number.items())
                ),
                columns=image_columns,
                subject=image_subject,
            ),
            object_tables=object_tables,
            relationship_tables=relationship_tables,
            experiment_table=CellProfilerProjectedTable(
                table_name=dialect.object_table_name("Experiment"),
                rows=tuple(experiment_rows or ({},)),
                columns=experiment_columns,
                subject=MeasurementSubject(
                    MeasurementScope.RUN,
                    "Experiment",
                ),
            ),
            image_channels=tuple(image_channels),
            image_set_numbering=row_projection.image_set_numbering,
        )

    @staticmethod
    def project_measurement_partition(
        invocation: tuple[
            CPATableRowProjection,
            tuple[RuntimeScopedMeasurementTable, ...],
            tuple[ColumnarRows | None, ...],
        ],
    ) -> CellProfilerAnalystProjection:
        """Complete the measurement tables in one admitted axis namespace."""
        projection, tables, rows = invocation
        projected = tuple(
            (
                tuple(
                    projection.measurement_projections(
                        scoped.table,
                        scope=scoped.execution_scope,
                        projected_rows=prepared,
                    )
                )
                if prepared is not None
                else ()
            )
            for scoped, prepared in zip(tables, rows, strict=True)
        )
        image_rows: dict[int, dict[str, Any]] = {}
        experiment_rows: list[Mapping[str, Any]] = []
        object_rows: dict[MeasurementSubject, list[ColumnarRows]] = {}
        object_columns: dict[MeasurementSubject, tuple[FieldSpec, ...]] = {}
        image_columns, experiment_columns = (
            CellProfilerAnalystProjectionBuilder._collect_measurements(
                tables=tables,
                projections=projected,
                row_projection=projection,
                image_rows_by_number=image_rows,
                image_columns=(),
                experiment_rows=experiment_rows,
                experiment_columns=(),
                object_rows_by_subject=object_rows,
                object_columns_by_subject=object_columns,
            )
        )
        return CellProfilerAnalystProjection(
            image_table=CellProfilerProjectedTable(
                table_name=projection.dialect.image_table_name(),
                rows=tuple(image_rows.values()),
                columns=image_columns,
                subject=MeasurementSubject(MeasurementScope.SAMPLE, CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE)),
            ),
            experiment_table=CellProfilerProjectedTable(
                table_name=projection.dialect.object_table_name("Experiment"),
                rows=tuple(experiment_rows),
                columns=experiment_columns,
                subject=MeasurementSubject(MeasurementScope.RUN, "Experiment"),
            ),
            object_tables=CellProfilerAnalystProjectionBuilder._join_object_tables(
                object_rows, object_columns, row_projection=projection
            ),
            relationship_tables=(),
        )

    @staticmethod
    def _join_object_tables(
        object_rows_by_subject: Mapping[MeasurementSubject, Sequence[ColumnarRows]],
        object_columns_by_subject: Mapping[MeasurementSubject, tuple[FieldSpec, ...]],
        *,
        row_projection: CPATableRowProjection,
    ) -> tuple[CellProfilerProjectedTable, ...]:
        object_table_values: list[CellProfilerProjectedTable] = []
        for subject, rows in object_rows_by_subject.items():
            object_name = subject.object_name
            if object_name is None:
                raise ValueError("CPA object table requires an object subject.")
            object_table_values.append(
                CellProfilerProjectedTable(
                    table_name=row_projection.dialect.object_table_name(object_name),
                    rows=MeasurementSparseColumnarRows.from_columnar_batches(
                        rows
                        or (
                            MeasurementSparseColumnarRows(
                                MappingProxyType(
                                    {
                                        field.name: ()
                                        for field in object_columns_by_subject[subject]
                                    }
                                ),
                                fields=object_columns_by_subject[subject],
                            ),
                        ),
                        identity_fields=(
                            row_projection.dialect.image_id_field().name,
                            row_projection.object_id_field(subject).name,
                        ),
                        values_equal=lambda left, right: bool(left == right),
                    ),
                    columns=object_columns_by_subject.get(subject, ()),
                    subject=subject,
                )
            )
        return tuple(object_table_values)

    @classmethod
    def _collect_partition(
        cls,
        prepared: CellProfilerAnalystProjection,
        *,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, Any]],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, Any]],
        experiment_columns: tuple[FieldSpec, ...],
        object_rows_by_subject: dict[MeasurementSubject, list[ColumnarRows]],
        object_columns_by_subject: dict[MeasurementSubject, tuple[FieldSpec, ...]],
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        image = prepared.image_table
        image_columns = FieldSpec.merge_exact(
            (image_columns, image.columns),
            context=f"CPA table {image.table_name!r} fields",
        )
        cls._collect_image_rows(
            owner=image.table_name,
            rows=image.rows,
            row_projection=row_projection,
            target=image_rows_by_number,
        )
        experiment = prepared.experiment_table
        experiment_columns = FieldSpec.merge_exact(
            (experiment_columns, experiment.columns),
            context=f"CPA table {experiment.table_name!r} fields",
        )
        cls._merge_experiment_rows(
            owner=experiment.table_name, rows=experiment.rows, target=experiment_rows
        )
        for table in prepared.object_tables:
            subject = table.subject
            if subject is None:
                raise ValueError('CPA object table requires an object subject.')
            subject.for_subject_collect_partition()
            object_columns_by_subject[subject] = FieldSpec.merge_exact(
                (object_columns_by_subject.get(subject, ()), table.columns),
                context=f"CPA table {table.table_name!r} fields",
            )
            object_rows_by_subject.setdefault(subject, []).append(table.rows)
        return image_columns, experiment_columns

    @classmethod
    def _collect_measurements(
        cls,
        *,
        tables: Sequence[RuntimeScopedMeasurementTable],
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, Any]],
        object_rows_by_subject: dict[
            MeasurementSubject,
            list[ColumnarRows],
        ],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, Any]],
        experiment_columns: tuple[FieldSpec, ...],
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ],
        projections: (
            Sequence[
                Sequence[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]
            ]
            | None
        ) = None,
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        for scoped_table, projected in zip(
            tables,
            (None for _ in tables) if projections is None else projections,
            strict=True,
        ):
            table = scoped_table.table
            image_columns, experiment_columns = cls._collect_measurement_table(
                table=table,
                projections=projected,
                scope=scoped_table.execution_scope,
                row_projection=row_projection,
                image_rows_by_number=image_rows_by_number,
                image_columns=image_columns,
                experiment_rows=experiment_rows,
                experiment_columns=experiment_columns,
                object_rows_by_subject=object_rows_by_subject,
                object_columns_by_subject=object_columns_by_subject,
            )
        return image_columns, experiment_columns

    @classmethod
    def _collect_measurement_table(
        cls,
        *,
        table: MeasurementTable,
        scope: RuntimeExecutionAxisScope | None,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, Any]],
        image_columns: tuple[FieldSpec, ...],
        experiment_rows: list[Mapping[str, Any]],
        experiment_columns: tuple[FieldSpec, ...],
        object_rows_by_subject: dict[
            MeasurementSubject,
            list[ColumnarRows],
        ],
        object_columns_by_subject: dict[
            MeasurementSubject,
            tuple[FieldSpec, ...],
        ],
        projections: (
            Sequence[tuple[MeasurementSubject, ColumnarRows, tuple[FieldSpec, ...]]]
            | None
        ) = None,
    ) -> tuple[tuple[FieldSpec, ...], tuple[FieldSpec, ...]]:
        if table.subject.scope not in {
            MeasurementScope.SAMPLE,
            MeasurementScope.OBJECT,
            MeasurementScope.RUN,
        }:
            return image_columns, experiment_columns
        for subject, rows, columns in (
            row_projection.measurement_projections(table, scope=scope)
            if projections is None
            else projections
        ):
            if subject.scope is MeasurementScope.SAMPLE:
                image_table_name = row_projection.dialect.image_table_name()
                image_columns = FieldSpec.merge_exact(
                    (image_columns, columns),
                    context=f"CPA table {image_table_name!r} fields",
                )
                cls._collect_image_rows(
                    owner=table.name,
                    rows=rows,
                    row_projection=row_projection,
                    target=image_rows_by_number,
                )
                continue
            if subject.scope is MeasurementScope.RUN:
                experiment_table_name = row_projection.dialect.object_table_name(
                    "Experiment"
                )
                experiment_columns = FieldSpec.merge_exact(
                    (experiment_columns, columns),
                    context=f"CPA table {experiment_table_name!r} fields",
                )
                cls._merge_experiment_rows(
                    owner=table.name,
                    rows=rows,
                    target=experiment_rows,
                )
                continue
            object_name = subject.object_name
            if object_name is None:
                raise ValueError("CPA object table requires an object subject.")
            object_rows = object_rows_by_subject.setdefault(subject, [])
            object_table_name = row_projection.dialect.object_table_name(object_name)
            object_columns_by_subject[subject] = FieldSpec.merge_exact(
                (object_columns_by_subject.get(subject, ()), columns),
                context=f"CPA table {object_table_name!r} fields",
            )
            cls._merge_object_rows(
                table=table,
                rows=rows,
                subject=subject,
                row_projection=row_projection,
                target=object_rows,
            )
        return image_columns, experiment_columns

    @staticmethod
    def _collect_image_rows(
        *,
        owner: str,
        rows: Sequence[Mapping[str, Any]] | ColumnarRows,
        row_projection: CPATableRowProjection,
        target: dict[int, dict[str, Any]],
    ) -> None:
        image_id_field = row_projection.dialect.image_id_field()
        for row in (
            rows.iter_row_mappings() if isinstance(rows, ColumnarRows) else rows
        ):
            image_number = row_projection.required_int(
                row,
                image_id_field,
                owner,
            )
            projected_row = target.setdefault(
                image_number,
                {image_id_field.name: image_number},
            )
            _merge_projected_row_values(
                projected_row,
                row,
                owner=f"CPA image {image_number}",
            )

    @staticmethod
    def _merge_experiment_rows(
        *,
        owner: str,
        rows: Sequence[Mapping[str, Any]],
        target: list[Mapping[str, Any]],
    ) -> None:
        if len(rows) > 1:
            raise ValueError(
                f"CPA experiment measurement table '{owner}' must contain "
                f"at most one row, got {len(rows)}."
            )
        if not rows:
            return
        if not target:
            target.append(dict(rows[0]))
            return
        merged = dict(target[0])
        for field_name, value in rows[0].items():
            if field_name in merged and merged[field_name] != value:
                raise ValueError(
                    "CPA experiment measurements have conflicting values for "
                    f"field {field_name!r}: {merged[field_name]!r} != {value!r}."
                )
            merged[field_name] = value
        target[0] = merged

    def _collect_relationships(
        self,
        *,
        records: Sequence[StoredRuntimeValue],
        row_projection: CPATableRowProjection,
        relationship_rows_by_name: dict[str, list[Mapping[str, Any]]],
        relationship_declarations_by_name: dict[
            str,
            tuple[str, str, str, int | None],
        ],
    ) -> None:
        for record in records:
            relationship = cast(ObjectRelationship, record.data)
            relationship_declaration = relationship.declaration
            declaration = (
                relationship_declaration.relationship_type,
                relationship_declaration.source.name,
                relationship_declaration.target.name,
                relationship_declaration.producer_module_number,
            )
            existing = relationship_declarations_by_name.get(relationship.name)
            if existing is not None and existing != declaration:
                raise ValueError(
                    f"CPA relationship artifact '{relationship.name}' has "
                    f"conflicting declarations: {existing!r} != {declaration!r}."
                )
            relationship_declarations_by_name[relationship.name] = declaration
            rows = row_projection.relationship_rows(record, relationship)
            relationship_rows_by_name[relationship.name].extend(rows)

    @staticmethod
    def _collect_image_group_values(
        image_rows_by_number: dict[int, dict[str, Any]],
        *,
        row_projection: CPATableRowProjection,
    ) -> None:
        group_fields = tuple(
            row_projection.dialect.group_field(group_name)
            for group_name in _INDEX_LENGTH_NUMBER_ROSTER
        )
        image_numbers = tuple(sorted(image_rows_by_number))
        image_count = len(image_numbers)
        for index, image_number in enumerate(image_numbers, start=1):
            row = image_rows_by_number[image_number]
            row[group_fields[0].name] = index
            row[group_fields[1].name] = image_count
            row[group_fields[2].name] = 1

    def _collect_image_thumbnails(
        self,
        *,
        image_inputs: ArtifactSpecCollection,
        records: Sequence[StoredRuntimeValue],
        settings: CellProfilerDatabaseExportSettings,
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, Any]],
    ) -> None:
        for image_name in settings.thumbnail_image_names:
            spec = image_inputs.require_by_name_and_artifact_type(
                image_name, ImageArtifactType
            )
            if self.source_binding_plan.declares_artifact_ref(spec.ref()):
                continue  # The declared source-occurrence owner projects these pixels.
            for record in records:
                if record.key.name == image_name:
                    row_projection.collect_image_thumbnail(
                        record.data,
                        scope=record.key.scope,
                        image_name=image_name,
                        settings=settings,
                        image_rows_by_number=image_rows_by_number,
                    )

    @classmethod
    def _collect_image_aggregates(
        cls,
        *,
        settings: CellProfilerDatabaseExportSettings,
        object_tables: Sequence[CellProfilerProjectedTable],
        image_rows_by_number: dict[int, dict[str, Any]],
        image_columns: tuple[FieldSpec, ...],
        row_projection: CPATableRowProjection,
    ) -> tuple[FieldSpec, ...]:
        statistics = tuple(
            (name, reducer)
            for enabled, name, reducer in (
                (
                    settings.calculate_per_image_mean,
                    CellProfilerImageAggregateStatistic.MEAN,
                    np.nanmean,
                ),
                (
                    settings.calculate_per_image_median,
                    CellProfilerImageAggregateStatistic.MEDIAN,
                    np.nanmedian,
                ),
                (
                    settings.calculate_per_image_standard_deviation,
                    CellProfilerImageAggregateStatistic.STANDARD_DEVIATION,
                    np.nanstd,
                ),
            )
            if enabled
        )
        if not statistics:
            return image_columns
        image_id_field = row_projection.dialect.image_id_field()
        aggregate_fields: list[FieldSpec] = []
        for object_table in object_tables:
            subject = object_table.subject
            if subject is None:
                raise ValueError('CPA object aggregate requires an object subject.')
            subject.for_subject_collect_image_aggregates()
            object_id_field = row_projection.object_id_field(subject)
            feature_fields = tuple(
                field_spec
                for field_spec in object_table.columns
                if field_spec.name not in {image_id_field.name, object_id_field.name}
                and cls._aggregate_field_is_numeric(
                    field_spec,
                    object_table.rows,
                )
            )
            if isinstance(object_table.rows, ColumnarRows):
                physical_columns = {
                    name: object_table.rows.column_values(name)
                    for name in object_table.rows.columns
                }
                image_ids = tuple(
                    int(value) for value in physical_columns[image_id_field.name]
                )
                indexes_by_image: dict[int, list[int]] = defaultdict(list)
                for index, image_number in enumerate(image_ids):
                    indexes_by_image[image_number].append(index)
                feature_values = {
                    field.name: ColumnarRows.column_array(
                        physical_columns.get(
                            field.name, (MEASUREMENT_SPARSE_CELL,) * len(image_ids)
                        )
                    )
                    for field in feature_fields
                }
            else:
                indexes_by_image = defaultdict(list)
                for index, row in enumerate(object_table.rows):
                    indexes_by_image[int(row[image_id_field.name])].append(index)
                feature_values = {
                    field.name: ColumnarRows.column_array(
                        tuple(
                            row.get(field.name, MEASUREMENT_SPARSE_CELL)
                            for row in object_table.rows
                        )
                    )
                    for field in feature_fields
                }
            for statistic_name, reducer in statistics:
                for feature_field in feature_fields:
                    aggregate_field = row_projection.dialect.image_aggregate_field(
                        statistic_name,
                        feature_field,
                    )
                    aggregate_fields.append(aggregate_field)
                    source = feature_values[feature_field.name]
                    for image_number, indexes in indexes_by_image.items():
                        selected = source[indexes]
                        values = (
                            selected.astype(float, copy=False)
                            if selected.dtype.kind in "biuf"
                            else np.asarray(
                                [
                                    float(value)
                                    for value in selected
                                    if value is not None
                                    and not is_structural_missing_measurement_cell(
                                        value
                                    )
                                ],
                                dtype=float,
                            )
                        )
                        value = None if not values.size else float(reducer(values))
                        image_rows_by_number.setdefault(
                            image_number,
                            {image_id_field.name: image_number},
                        )[aggregate_field.name] = value
        return FieldSpec.merge_exact(
            (image_columns, tuple(aggregate_fields)),
            context=f"CPA table {row_projection.dialect.image_table_name()!r} fields",
        )

    @staticmethod
    def _aggregate_field_is_numeric(
        field_spec: FieldSpec,
        rows: Sequence[Mapping[str, Any]],
    ) -> bool:
        if field_spec.dtype is not None:
            return (
                field_spec.dtype is int
                or field_spec.dtype is float
                or field_spec.dtype
                in {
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
                    "float",
                    "float16",
                    "float32",
                    "float64",
                    "real",
                    "double",
                }
            )
        if isinstance(rows, ColumnarRows):
            source = (
                rows.column_values(field_spec.name)
                if field_spec.name in rows.columns
                else ()
            )
        else:
            source = (row[field_spec.name] for row in rows if field_spec.name in row)
        values = tuple(
            value
            for value in source
            if value is not None and not is_structural_missing_measurement_cell(value)
        )
        return bool(values) and all(
            isinstance(value, Real) and not isinstance(value, bool) for value in values
        )

    @classmethod
    def _collect_common_source_metadata(
        cls,
        *,
        source_metadata_by_image_number: Mapping[
            int,
            Sequence[Mapping[str, SourceMetadataScalar]],
        ],
        declared_fields: Sequence[FieldSpec],
        row_projection: CPATableRowProjection,
        image_rows_by_number: dict[int, dict[str, Any]],
    ) -> tuple[FieldSpec, ...]:
        source_fields = FieldSpec.merge_exact(
            (tuple(declared_fields),),
            context="CPA declared source metadata fields",
        )
        declared_by_name = {field.name: field for field in source_fields}
        for image_number, metadata_rows in source_metadata_by_image_number.items():
            if not metadata_rows:
                continue
            consensus = source_component_metadata_consensus(metadata_rows)
            common_metadata = {} if consensus is None else consensus
            projected_metadata = {
                row_projection.dialect.metadata_field(declared_by_name[key]).name: (
                    declared_by_name[key].coerce_scalar(value)
                )
                for key, value in common_metadata.items()
                if key in declared_by_name
            }
            _merge_projected_row_values(
                image_rows_by_number[image_number],
                projected_metadata,
                owner=f"CPA image {image_number}",
            )
        return tuple(
            row_projection.dialect.metadata_field(field_spec)
            for field_spec in source_fields
        )

    @staticmethod
    def _merge_object_rows(
        *,
        table: MeasurementTable,
        rows: ColumnarRows,
        subject: MeasurementSubject,
        row_projection: CPATableRowProjection,
        target: list[ColumnarRows],
    ) -> None:
        if not rows.row_count():
            return
        identities = (
            row_projection.dialect.image_id_field(),
            row_projection.object_id_field(subject),
        )
        columns = {name: rows.column_values(name) for name in rows.columns}
        for field_spec in identities:
            if field_spec.name not in columns:
                raise ValueError(
                    f"CPA export requires field {field_spec.name!r} in table '{table.name}'."
                )
            columns[field_spec.name] = tuple(
                row_projection.required_int(
                    {field_spec.name: value}, field_spec, table.name
                )
                for value in columns[field_spec.name]
            )
        target.append(
            MeasurementSparseColumnarRows(
                MappingProxyType(columns),
                fields=rows.fields,
            )
        )

    @staticmethod
    def _validate_image_channels(
        artifact_batch: RuntimeArtifactBatch,
        image_channels: Sequence[CPAImageChannelSpec],
    ) -> None:
        declared_image_names = frozenset(
            spec.name for spec in artifact_batch.specs_of_type(ImageArtifactType)
        )
        seen_aliases: set[str] = set()
        for channel in image_channels:
            if not isinstance(channel, CPAImageChannelSpec):
                raise TypeError(
                    "CellProfilerAnalystProjectionBuilder image channels must be "
                    f"CPAImageChannelSpec values, got {type(channel).__name__}."
                )
            if channel.alias not in declared_image_names:
                raise ValueError(
                    "CPA image channel references an image absent from the exact "
                    f"runtime artifact contract: {channel.alias!r}."
                )
            if channel.alias in seen_aliases:
                raise ValueError(
                    f"CPA image channel alias {channel.alias!r} is declared twice."
                )
            seen_aliases.add(channel.alias)

    def _dialect(
        self,
        settings: CellProfilerDatabaseExportSettings,
    ) -> CellProfilerDatabaseColumnDialect:
        if self.dialect is not None:
            return self.dialect
        return CellProfilerDatabaseColumnDialect(settings.table_prefix)


class ObjectNamePresence(ABC):
    """Presence family for object_name in CPAPropertiesRenderer._file_name."""

    @abstractmethod
    def for_object_name_file_name(self, base_name) -> str:
        """Apply object_name presence in CPAPropertiesRenderer._file_name."""
        ...

    @classmethod
    def from_optional(cls, value: str | None) -> ObjectNamePresence:
        return AbsentObjectNamePresence() if value is None else HeldObjectNamePresence(value)


@dataclass(frozen=True)
class AbsentObjectNamePresence(ObjectNamePresence):
    """Absent `ObjectNamePresence` carrying no value."""

    def for_object_name_file_name(self, base_name) -> str:
        return f'{base_name}.properties'


@dataclass(frozen=True)
class HeldObjectNamePresence(ObjectNamePresence):
    """Held `ObjectNamePresence` carrying its present value."""

    value: str

    def for_object_name_file_name(self, base_name) -> str:
        return f'{base_name}_{self.value}.properties'


class FieldNamePresence(ABC):
    """Presence family for field_name in CPAPropertiesRenderer._matching_fields."""

    @abstractmethod
    def for_field_name_matching_fields(self, table: CellProfilerProjectedTable | None) -> tuple[FieldSpec, ...]:
        """Apply field_name presence in CPAPropertiesRenderer._matching_fields."""
        ...

    @classmethod
    def from_optional(cls, value: str | None) -> FieldNamePresence:
        return AbsentFieldNamePresence() if value is None else HeldFieldNamePresence(value)


@dataclass(frozen=True)
class AbsentFieldNamePresence(FieldNamePresence):
    """Absent `FieldNamePresence` carrying no value."""

    def for_field_name_matching_fields(self, table: CellProfilerProjectedTable | None) -> tuple[FieldSpec, ...]:
        return ()


@dataclass(frozen=True)
class HeldFieldNamePresence(FieldNamePresence):
    """Held `FieldNamePresence` carrying its present value."""

    value: str

    def for_field_name_matching_fields(self, table: CellProfilerProjectedTable | None) -> tuple[FieldSpec, ...]:
        return tuple((field_spec for field_spec in table.columns if field_spec.name == self.value))


class TablePresence2(ABC):
    """Presence family for table in CPAPropertiesRenderer._matching_fields."""

    @abstractmethod
    def for_table_matching_fields(self, field_name: FieldNamePresence) -> tuple[FieldSpec, ...]:
        """Apply table presence in CPAPropertiesRenderer._matching_fields."""
        ...

    @classmethod
    def from_optional(cls, value: CellProfilerProjectedTable | None) -> TablePresence2:
        return AbsentTablePresence2() if value is None else HeldTablePresence2(value)


@dataclass(frozen=True)
class AbsentTablePresence2(TablePresence2):
    """Absent `TablePresence2` carrying no value."""

    def for_table_matching_fields(self, field_name: FieldNamePresence) -> tuple[FieldSpec, ...]:
        return ()


@dataclass(frozen=True)
class HeldTablePresence2(TablePresence2):
    """Held `TablePresence2` carrying its present value."""

    value: CellProfilerProjectedTable

    def for_table_matching_fields(self, field_name: FieldNamePresence) -> tuple[FieldSpec, ...]:
        return field_name.for_field_name_matching_fields(self.value)


@dataclass(frozen=True, slots=True)
class CPAPropertiesRenderer:
    """Render CPA properties text from a projection and export request."""

    dialect: CellProfilerDatabaseColumnDialect | None = None

    def render(
        self,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
    ) -> tuple[CPAPropertiesFile, ...]:
        if not settings.wants_properties_file:
            return ()
        object_tables: tuple[CellProfilerProjectedTable | None, ...]
        if settings.object_table_mode is CellProfilerObjectTableMode.PER_OBJECT:
            object_tables = tuple(
                table
                for table in projection.object_tables
                if settings.exports_object(
                    _required_table_subject_name(
                        table,
                        MeasurementScope.OBJECT,
                    )
                )
            ) or (None,)
        else:
            object_tables = (None,)
        dialect = self._dialect(settings, projection)
        return tuple(
            self._render_for_object_table(
                settings=settings,
                image_channels=image_channels,
                projection=projection,
                dialect=dialect,
                object_table=object_table,
            )
            for object_table in object_tables
        )

    def _render_for_object_table(
        self,
        *,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
        dialect: CellProfilerDatabaseColumnDialect,
        object_table: CellProfilerProjectedTable | None,
    ) -> CPAPropertiesFile:
        properties = self._properties(
            settings=settings,
            image_channels=image_channels,
            projection=projection,
            dialect=dialect,
            object_table=object_table,
        )
        object_name = (
            None
            if object_table is None
            else _required_table_subject_name(
                object_table,
                MeasurementScope.OBJECT,
            )
        )
        return CPAPropertiesFile(
            object_name=object_name,
            file_name=self._file_name(settings=settings, object_name=ObjectNamePresence.from_optional(object_name)),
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
        object_table: CellProfilerProjectedTable | None,
    ) -> Mapping[str, str]:
        combined_objects = (
            settings.object_table_mode is not CellProfilerObjectTableMode.PER_OBJECT
        )
        object_table_name = (
            dialect.combined_object_table_name()
            if combined_objects
            else "" if object_table is None else object_table.table_name
        )
        property_fields = self._property_fields_for_table(
            settings,
            image_channels,
            projection,
            object_table,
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

        object_tables: tuple[CellProfilerProjectedTable | None, ...]
        if settings.object_table_mode is CellProfilerObjectTableMode.PER_OBJECT:
            object_tables = tuple(
                table
                for table in projection.object_tables
                if settings.exports_object(
                    _required_table_subject_name(
                        table,
                        MeasurementScope.OBJECT,
                    )
                )
            ) or (None,)
        else:
            object_tables = (None,)
        dialect = CellProfilerDatabaseColumnDialect(settings.table_prefix)
        return tuple(
            dict.fromkeys(
                field_spec
                for object_table in object_tables
                for fields in cls._property_fields_for_table(
                    settings,
                    image_channels,
                    projection,
                    object_table,
                    dialect,
                ).values()
                for field_spec in fields
            )
        )

    @classmethod
    def _property_fields_for_table(
        cls,
        settings: CellProfilerDatabaseExportSettings,
        image_channels: Sequence[CPAImageChannelSpec],
        projection: CellProfilerAnalystProjection,
        object_table: CellProfilerProjectedTable | None,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> Mapping[CPAPropertyName, tuple[FieldSpec, ...]]:
        combined_objects = (
            settings.object_table_mode is not CellProfilerObjectTableMode.PER_OBJECT
        )
        selected_object_tables = tuple(
            table
            for table in projection.object_tables
            if settings.exports_object(
                _required_table_subject_name(table, MeasurementScope.OBJECT)
            )
        )
        projected_object_table = object_table
        if combined_objects:
            projected_object_table = CPASQLiteRenderer._combined_object_table(
                selected_object_tables,
                dialect.combined_object_table_name(),
                dialect,
            )
        location_subject = (
            (_found if combined_objects and (_found := settings.for_settings_property_fields_for_table()) is not None else None if object_table is None else _required_table_subject(object_table, MeasurementScope.OBJECT))
        )
        object_id_name = (
            dialect.object_id_field().name
            if combined_objects
            else (
                None
                if object_table is None
                else dialect.object_id_field(
                    _required_table_subject(
                        object_table,
                        MeasurementScope.OBJECT,
                    )
                ).name
            )
        )
        location_axes = (
            (CPAPropertyName.CELL_X_LOCATION, "X"),
            (CPAPropertyName.CELL_Y_LOCATION, "Y"),
            (CPAPropertyName.CELL_Z_LOCATION, "Z"),
        )
        locations: dict[CPAPropertyName, tuple[FieldSpec, ...]] = {
            property_name: () for property_name, _axis_name in location_axes
        }
        if location_subject is not None:
            for property_name, axis_name in location_axes:
                location_field = dialect.object_location_field(
                    location_subject,
                    axis_name,
                )
                locations[property_name] = (location_field,)
        image_table = projection.image_table
        return {
            CPAPropertyName.IMAGE_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.image_id_field().name),
            ),
            CPAPropertyName.OBJECT_ID: cls._matching_fields(
                TablePresence2.from_optional(projected_object_table),
                FieldNamePresence.from_optional(object_id_name),
            ),
            CPAPropertyName.PLATE_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.metadata_field(FieldSpec(settings.plate_metadata)).name),
            ),
            CPAPropertyName.WELL_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.metadata_field(FieldSpec(settings.well_metadata)).name),
            ),
            CPAPropertyName.SERIES_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.group_field("Number").name),
            ),
            CPAPropertyName.GROUP_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.group_field("Number").name),
            ),
            CPAPropertyName.TIMEPOINT_ID: cls._matching_fields(
                TablePresence2.from_optional(image_table),
                FieldNamePresence.from_optional(dialect.group_field("Index").name),
            ),
            **locations,
            CPAPropertyName.IMAGE_PATH_COLUMNS: tuple(
                field_spec
                for channel in image_channels
                for field_spec in cls._matching_fields(
                    TablePresence2.from_optional(image_table),
                    FieldNamePresence.from_optional(dialect.source_image_path_field(channel.alias).name),
                )
            ),
            CPAPropertyName.IMAGE_FILE_COLUMNS: tuple(
                field_spec
                for channel in image_channels
                for field_spec in cls._matching_fields(
                    TablePresence2.from_optional(image_table),
                    FieldNamePresence.from_optional(dialect.source_image_file_field(channel.alias).name),
                )
            ),
            CPAPropertyName.IMAGE_THUMBNAIL_COLUMNS: tuple(
                field_spec
                for image_name in settings.thumbnail_image_names
                for field_spec in cls._matching_fields(
                    TablePresence2.from_optional(image_table),
                    FieldNamePresence.from_optional(dialect.thumbnail_field(image_name).name),
                )
            ),
        }

    @staticmethod
    def _matching_fields(
        table: TablePresence2,
        field_name: FieldNamePresence,
    ) -> tuple[FieldSpec, ...]:
        return table.for_table_matching_fields(field_name)

    def _file_name(
        self,
        *,
        settings: CellProfilerDatabaseExportSettings,
        object_name: ObjectNamePresence,
    ) -> str:
        sqlite_stem = Path(settings.sqlite_file).stem
        prefix = settings.table_prefix.rstrip("_")
        base_name = "_".join(part for part in (sqlite_stem, prefix) if part)
        return object_name.for_object_name_file_name(base_name)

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
class CPASQLiteRenderer:
    """Render a CPA projection as a self-contained SQLite database."""

    dialect: CellProfilerDatabaseColumnDialect | None = None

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
            self._write_object_projection(
                connection,
                projection,
                settings,
                dialect,
            )
            if settings.wants_relationship_tables and projection.relationship_tables:
                self._write_relationship_projection(
                    connection,
                    projection,
                    settings,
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
        if settings.object_table_mode is CellProfilerObjectTableMode.PER_OBJECT:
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

    def _write_object_projection(
        self,
        connection: sqlite3.Connection,
        projection: CellProfilerAnalystProjection,
        settings: CellProfilerDatabaseExportSettings,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> None:
        object_tables = tuple(
            table
            for table in projection.object_tables
            if settings.exports_object(
                _required_table_subject_name(
                    table,
                    MeasurementScope.OBJECT,
                )
            )
        )
        if settings.object_table_mode is CellProfilerObjectTableMode.PER_OBJECT:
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
                    dialect.object_id_field(subject).name,
                )
                self._write_table(
                    connection,
                    dialect,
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
        if settings.object_table_mode is CellProfilerObjectTableMode.COMBINED:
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
                dialect.object_id_field().name,
            )
            self._write_table(
                connection,
                dialect,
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
                dialect.object_id_field(subject).name,
            )
            ordered_table = replace(
                object_table,
                columns=dialect.ordered_measurement_fields(
                    object_table.columns,
                    (image_id_field, object_id_field),
                ),
            )
            self._write_table(
                connection,
                dialect,
                ordered_table,
                primary_key=(image_id_field, object_id_field),
            )
            source_tables.append(ordered_table)
        self._write_combined_view(
            connection,
            dialect,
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
        object_id = dialect.object_id_field()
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
                dialect.object_id_field(subject).name,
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
            if isinstance(object_table.rows, ColumnarRows):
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
            else:
                projected = tuple(
                    {
                        image_id.name: int(row[source_image_id.name]),
                        object_id.name: int(row[source_object_id.name]),
                        **{
                            name: value
                            for name, value in row.items()
                            if name in nullable_names
                        },
                    }
                    for row in object_table.rows
                )
                batches.append(
                    MeasurementSparseColumnarRows.from_rows(
                        projected, fields=(image_id, object_id, *nullable_columns)
                    )
                )
        return CellProfilerProjectedTable(
            table_name=table_name,
            rows=MeasurementSparseColumnarRows.from_columnar_batches(
                batches
                or (
                    MeasurementSparseColumnarRows(
                        MappingProxyType(
                            {field.name: () for field in combined_columns}
                        ),
                        fields=combined_columns,
                    ),
                ),
                identity_fields=(image_id.name, object_id.name),
                values_equal=lambda left, right: bool(left == right),
            ),
            columns=combined_columns,
        )

    def _write_table(
        self,
        connection: sqlite3.Connection,
        dialect: CellProfilerDatabaseColumnDialect,
        table: CellProfilerProjectedTable,
        *,
        primary_key: Sequence[FieldSpec] = (),
    ) -> None:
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
            sql_type = (
                field_spec.for_field_spec_write_table(self, table)
            )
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
        connection.execute(
            f"CREATE TABLE {self._quote_identifier(table.table_name)} "
            f"({', '.join(column_definitions)})"
        )
        placeholders = ", ".join("?" for _field in columns)
        insert_sql = (
            f"INSERT INTO {self._quote_identifier(table.table_name)} "
            f"({', '.join(self._quote_identifier(name) for _field, name in rendered_columns)}) "
            f"VALUES ({placeholders})"
        )
        if isinstance(table.rows, ColumnarRows):
            values_by_column = []
            for field_spec in columns:
                if field_spec.name not in table.rows.columns:
                    values_by_column.append([None] * table.rows.row_count())
                    continue
                array = ColumnarRows.column_array(
                    table.rows.column_values(field_spec.name)
                )
                if array.dtype.kind in "biufUS":
                    native_values = (
                        array.astype(float, copy=False).tolist()
                        if array.dtype.kind == "f"
                        else array.tolist()
                    )
                    if array.dtype.kind == "b":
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
        else:
            parameters = (
                tuple(
                    self._sqlite_value(row.get(field_spec.name))
                    for field_spec in columns
                )
                for row in table.rows
            )
        connection.executemany(insert_sql, parameters)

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

    @classmethod
    def _write_combined_view(
        cls,
        connection: sqlite3.Connection,
        dialect: CellProfilerDatabaseColumnDialect,
        view_name: str,
        source_tables: Sequence[CellProfilerProjectedTable],
    ) -> None:
        if not source_tables:
            return
        first_table = source_tables[0]
        image_id = dialect.render_name(dialect.image_id_field().name)
        object_id = dialect.render_name(dialect.object_id_field().name)
        first_subject = _required_table_subject(
            first_table,
            MeasurementScope.OBJECT,
        )
        first_qualified_object_id = dialect.render_name(
            cls._required_field(
                first_table,
                dialect.object_id_field(first_subject).name,
            ).name
        )
        selected_columns = [
            f"{cls._quote_identifier(first_table.table_name)}.{cls._quote_identifier(image_id)}"
            f" AS {cls._quote_identifier(image_id)}",
            f"{cls._quote_identifier(first_table.table_name)}."
            f"{cls._quote_identifier(first_qualified_object_id)}"
            f" AS {cls._quote_identifier(object_id)}",
            *(
                f"{cls._quote_identifier(table.table_name)}."
                f"{cls._quote_identifier(dialect.render_name(field_spec.name))}"
                for table in source_tables
                for field_spec in table.columns
                if field_spec.name != dialect.image_id_field().name
            ),
        ]
        joins = []
        for table in source_tables[1:]:
            subject = _required_table_subject(table, MeasurementScope.OBJECT)
            qualified_object_id = dialect.render_name(
                cls._required_field(
                    table,
                    dialect.object_id_field(subject).name,
                ).name
            )
            joins.append(
                f"INNER JOIN {cls._quote_identifier(table.table_name)} ON "
                f"{cls._quote_identifier(first_table.table_name)}."
                f"{cls._quote_identifier(image_id)} = "
                f"{cls._quote_identifier(table.table_name)}."
                f"{cls._quote_identifier(image_id)} AND "
                f"{cls._quote_identifier(first_table.table_name)}."
                f"{cls._quote_identifier(first_qualified_object_id)} = "
                f"{cls._quote_identifier(table.table_name)}."
                f"{cls._quote_identifier(qualified_object_id)}"
            )
        connection.execute(
            f"CREATE VIEW {cls._quote_identifier(view_name)} AS "
            f"SELECT {', '.join(selected_columns)} "
            f"FROM {cls._quote_identifier(first_table.table_name)} " + " ".join(joins)
        )

    def _write_relationship_projection(
        self,
        connection: sqlite3.Connection,
        projection: CellProfilerAnalystProjection,
        settings: CellProfilerDatabaseExportSettings,
        dialect: CellProfilerDatabaseColumnDialect,
    ) -> None:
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
            projection.relationship_tables,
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
        if dtype is bool or dtype in {"bool", "boolean"}:
            return "INTEGER"
        if dtype is int or dtype in {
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
        }:
            return "INTEGER"
        if dtype is float or dtype in {
            "float",
            "float16",
            "float32",
            "float64",
        }:
            return "float"
        if dtype == "real":
            return "REAL"
        if dtype == "double":
            return "double"
        if dtype is str or dtype in {"str", "string", "text", "varchar"}:
            return "TEXT"
        if dtype is bytes or dtype == "bytes":
            return "longblob"
        if dtype == "blob":
            return "BLOB"
        if dtype == "longblob":
            return "longblob"
        if isinstance(dtype, str) and dtype.strip():
            return dtype
        raise TypeError(f"Unsupported declared CPA SQLite dtype {dtype!r}.")

    @classmethod
    def _sqlite_type(
        cls,
        rows: Sequence[Mapping[str, Any]],
        field_name: str,
    ) -> str:
        if isinstance(rows, ColumnarRows):
            source = (
                rows.column_values(field_name) if field_name in rows.columns else ()
            )
        else:
            source = (row[field_name] for row in rows if field_name in row)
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
