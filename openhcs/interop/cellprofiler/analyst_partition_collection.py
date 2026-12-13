"""Partition measurement, aggregate, and metadata collectors for CPA export."""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable, Mapping, Sequence
from numbers import Real
from types import MappingProxyType
from typing import Any, cast

import numpy as np

from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifact_store.runtime_artifact_records import StoredRuntimeValue
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementSubject,
    MeasurementTable,
    RuntimeScopedMeasurementTable,
)
from arraypipe.object_labels.runtime_relationships import (
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.source.source_image_identity import source_component_metadata_consensus
from arraypipe.source.source_metadata import SourceMetadataScalar

from openhcs.interop.cellprofiler.analyst_export_channel_specs import (
    CPAImageChannelSpec,
)
from openhcs.interop.cellprofiler.analyst_export_rows import (
    CPATableRowProjection,
    _merge_projected_row_values,
)
from openhcs.interop.cellprofiler.analyst_export_settings import (
    CellProfilerDatabaseExportSettings,
)
from openhcs.interop.cellprofiler.analyst_projection import (
    CellProfilerAnalystProjection,
)
from openhcs.interop.cellprofiler.analyst_projection_types import CPADeclaredDtype
from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerImageAggregateStatistic,
    CellProfilerProjectedTable,
)

_INDEX_LENGTH_NUMBER_ROSTER: tuple[str, ...] = ("Index", "Length", "Number")


class CellProfilerAnalystPartitionCollectorMixin:
    """Stateless partition, measurement, aggregate, and metadata collectors for CPA export."""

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
