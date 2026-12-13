"""CellProfiler Analyst export projections.

This module intentionally builds render-only CPA views from existing OpenHCS
runtime artifacts. It does not make CPA tables a new semantic authority.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any, cast

from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifact_store.runtime_artifact_records import StoredRuntimeValue
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementBearingArtifactType,
    RelationshipsArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
    RuntimeScopedMeasurementTable,
)
from arraypipe.object_labels.runtime_relationships import ObjectRelationship
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.source.source_binding_plans import CompiledSourceBindingPlan
from arraypipe.source.source_metadata import SourceMetadataScalar

from openhcs.interop.cellprofiler.analyst_export_channel_specs import (
    CPAImageChannelSpec,
)
from openhcs.interop.cellprofiler.analyst_export_rows import CPATableRowProjection
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
)
from openhcs.interop.cellprofiler.analyst_partition_collection import (
    CellProfilerAnalystPartitionCollectorMixin,
    _INDEX_LENGTH_NUMBER_ROSTER,
)
from openhcs.interop.cellprofiler.analyst_projection import (
    CellProfilerAnalystProjection,
)
from openhcs.interop.cellprofiler.analyst_projection_types import CPARelationshipTable
from openhcs.interop.cellprofiler.database_column_dialect import (
    CellProfilerDatabaseColumnDialect,
)
from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerExperimentProjectionField,
    CellProfilerProjectedTable,
    CellProfilerSourceImageProjectionField,
)
from openhcs.interop.cellprofiler.image_set_numbering import (
    CellProfilerImageSetNumbering,
)
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule


@dataclass(frozen=True, slots=True)
class CellProfilerAnalystProjectionBuilder(CellProfilerAnalystPartitionCollectorMixin):
    """Build CPA projection records from typed OpenHCS runtime values."""

    source_binding_plan: CompiledSourceBindingPlan
    dialect: CellProfilerDatabaseColumnDialect | None = None
    context: ExecutingContext | None = None

    def __post_init__(self) -> None:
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
        image_subject = MeasurementSubject(
            MeasurementScope.SAMPLE,
            CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE),
        )
        image_rows_by_number: dict[int, dict[str, Any]] = {}
        source_metadata_by_image_number: dict[
            int,
            list[Mapping[str, SourceMetadataScalar]],
        ] = defaultdict(list)
        image_columns: tuple[FieldSpec, ...] = (
            row_projection.dialect.image_id_field(),
            *(
                field_spec
                for channel in image_channels
                for source_image in (dialect.for_source_image(channel.alias),)
                for field_spec in (
                    source_image.path_field(),
                    source_image.file_field(),
                    *(
                        source_image.feature_field(feature.field_spec)
                        for feature in CellProfilerSourceImageProjectionField
                    ),
                )
            ),
            *(
                dialect.group_field(group_name)
                for group_name in _INDEX_LENGTH_NUMBER_ROSTER
            ),
            *(
                dialect.for_source_image(image_name).thumbnail_field()
                for image_name in settings.thumbnail_image_names
            ),
        )
        experiment_rows: list[Mapping[str, Any]] = []
        experiment_columns = tuple(
            field.field_spec for field in CellProfilerExperimentProjectionField
        )
        object_rows_by_subject: dict[MeasurementSubject, list[ColumnarRows]] = {}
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
        projected_by_axis: dict[str, CellProfilerAnalystProjection] = {}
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
                    scoped.table.subject.scope.project_cpa_rows(
                        scoped, row_projection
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
                zip(
                    measurement_tables,
                    cast(
                        tuple[CellProfilerAnalystProjection, ...],
                        projected_partitions,
                    ),
                    strict=True,
                )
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
                scoped_table=RuntimeScopedMeasurementTable(table=table),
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
            object_tables=tuple(
                _item
                for table in object_tables
                for _item in table.for_table_build(settings)
            ),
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
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(
                        row
                        for _image_number, row in sorted(image_rows_by_number.items())
                    ),
                    fields=image_columns,
                ),
                columns=image_columns,
                subject=image_subject,
            ),
            object_tables=object_tables,
            relationship_tables=relationship_tables,
            experiment_table=CellProfilerProjectedTable(
                table_name=dialect.object_table_name("Experiment"),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(experiment_rows or ({},)),
                    fields=experiment_columns,
                ),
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
                        scoped,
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
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(image_rows.values()),
                    fields=image_columns,
                ),
                columns=image_columns,
                subject=MeasurementSubject(
                    MeasurementScope.SAMPLE,
                    CELLPROFILER_MEASUREMENT_DIALECT.scope_name(
                        MeasurementScope.SAMPLE
                    ),
                ),
            ),
            experiment_table=CellProfilerProjectedTable(
                table_name=projection.dialect.object_table_name("Experiment"),
                rows=MeasurementSparseColumnarRows.from_rows(
                    tuple(experiment_rows),
                    fields=experiment_columns,
                ),
                columns=experiment_columns,
                subject=MeasurementSubject(MeasurementScope.RUN, "Experiment"),
            ),
            object_tables=CellProfilerAnalystProjectionBuilder._join_object_tables(
                object_rows, object_columns, row_projection=projection
            ),
            relationship_tables=(),
        )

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

    def _dialect(
        self,
        settings: CellProfilerDatabaseExportSettings,
    ) -> CellProfilerDatabaseColumnDialect:
        if self.dialect is not None:
            return self.dialect
        return CellProfilerDatabaseColumnDialect(settings.table_prefix)
