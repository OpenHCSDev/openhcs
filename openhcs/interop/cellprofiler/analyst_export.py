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
_INDEX_LENGTH_NUMBER_ROSTER: tuple[str, ...] = ("Index", "Length", "Number")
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
from openhcs.interop.cellprofiler.analyst_projection_types import CPADeclaredDtype
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerImageAggregateStatistic
from collections.abc import Iterable
from arraypipe.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from types import MappingProxyType
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from numbers import Real
from openhcs.interop.cellprofiler.analyst_export_rows import _merge_projected_row_values
from arraypipe.measurements.measurement_row_values import is_structural_missing_measurement_cell
import numpy as np
from arraypipe.source.source_image_identity import source_component_metadata_consensus


@dataclass(frozen=True, slots=True)
class CellProfilerAnalystProjectionBuilder:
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
                CellProfilerProjectedTable.from_columnar_batches(
                    table_name=row_projection.dialect.object_table_name(object_name),
                    batches=rows,
                    columns=object_columns_by_subject[subject],
                    identity_fields=(
                        row_projection.dialect.image_id_field().name,
                        row_projection.dialect.for_subject(subject).object_id_field().name,
                    ),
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
            rows=image.rows.iter_row_mappings(),
            row_projection=row_projection,
            target=image_rows_by_number,
        )
        experiment = prepared.experiment_table
        experiment_columns = FieldSpec.merge_exact(
            (experiment_columns, experiment.columns),
            context=f"CPA table {experiment.table_name!r} fields",
        )
        cls._merge_experiment_rows(
            owner=experiment.table_name,
            rows=experiment.rows.iter_row_mappings(),
            target=experiment_rows,
        )
        for table in prepared.object_tables:
            subject = table.subject
            if subject is None:
                raise ValueError("CPA object table requires an object subject.")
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
            image_columns, experiment_columns = cls._collect_measurement_table(
                scoped_table=scoped_table,
                projections=projected,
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
        scoped_table: RuntimeScopedMeasurementTable,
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
        table = scoped_table.table
        if not table.subject.scope.exports_to_cpa_tables:
            return image_columns, experiment_columns
        for subject, rows, columns in (
            row_projection.measurement_projections(scoped_table)
            if projections is None
            else projections
        ):
            if subject.scope.is_sample:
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
            if subject.scope.is_run:
                experiment_table_name = row_projection.dialect.object_table_name(
                    "Experiment"
                )
                experiment_columns = FieldSpec.merge_exact(
                    (experiment_columns, columns),
                    context=f"CPA table {experiment_table_name!r} fields",
                )
                cls._merge_experiment_rows(
                    owner=table.name,
                    rows=rows.iter_row_mappings(),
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
        rows: Iterable[Mapping[str, Any]] | ColumnarRows,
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
        rows: Iterable[Mapping[str, Any]],
        target: list[Mapping[str, Any]],
    ) -> None:
        row_tuple = tuple(rows)
        if len(row_tuple) > 1:
            raise ValueError(
                f"CPA experiment measurement table '{owner}' must contain "
                f"at most one row, got {len(row_tuple)}."
            )
        if not row_tuple:
            return
        if not target:
            target.append(dict(row_tuple[0]))
            return
        merged = dict(target[0])
        for field_name, value in row_tuple[0].items():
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
            relationship_declaration = cast(
                ObjectRelationshipDeclaration,
                relationship.declaration,
            )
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
                raise ValueError("CPA object aggregate requires an object subject.")
            subject.for_subject_collect_image_aggregates()
            object_id_field = row_projection.dialect.for_subject(subject).object_id_field()
            feature_fields = tuple(
                field_spec
                for field_spec in object_table.columns
                if field_spec.name not in {image_id_field.name, object_id_field.name}
                and cls._aggregate_field_is_numeric(
                    field_spec,
                    object_table.rows,
                )
            )
            physical_columns = {
                name: object_table.rows.column_values(name)
                for name in object_table.rows.columns
            }
            image_ids = tuple(
                row_projection.required_int(
                    {image_id_field.name: value},
                    image_id_field,
                    object_table.table_name,
                )
                for value in physical_columns[image_id_field.name]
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
        rows: ColumnarRows,
    ) -> bool:
        if field_spec.dtype is not None:
            matched = CPADeclaredDtype.match(field_spec.dtype)
            return False if matched is None else matched.is_numeric
        source = (
            rows.column_values(field_spec.name)
            if field_spec.name in rows.columns
            else ()
        )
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
            row_projection.dialect.for_subject(subject).object_id_field(),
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
