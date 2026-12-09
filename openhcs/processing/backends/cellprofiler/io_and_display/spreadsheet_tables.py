from __future__ import annotations

import statistics
from collections import OrderedDict
from collections.abc import Mapping, Sequence
from dataclasses import replace
from numbers import Real
from typing import cast

import numpy as np
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.source.source_image_identity import source_component_metadata_consensus

from openhcs.core.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from openhcs.core.artifact_store.runtime_artifact_records import StoredRuntimeValue
from arraypipe.artifacts.kinds import ArtifactType
from openhcs.core.artifacts.kinds import RelationshipsArtifactType
from openhcs.core.measurements.measurement_row_materialization import MeasurementRowsAxisProjection
from openhcs.core.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementScope,
    MeasurementSubject,
    MeasurementTable,
    measurement_axis_integer_value,
)
from openhcs.core.measurements.wide_measurement_accumulator import WideMeasurementRowAccumulator
from openhcs.core.object_labels.runtime_relationships import ObjectRelationship
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.image_set_numbering import CellProfilerImageSetNumbering
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
    CellProfilerMeasurementDialect,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_options import SpreadsheetFileSelection


def _record_measurement_tables(artifact_batch: RuntimeArtifactBatch):
    """Yield exact declared record/table order, shared by numbering and export."""
    for spec in artifact_batch.input_specs:
        yield from spec.artifact_type.handle_record_measurement_tables(artifact_batch, spec, CELLPROFILER_MEASUREMENT_DIALECT)


def _measurement_tables(
    artifact_batch: RuntimeArtifactBatch,
    image_numbers: CellProfilerImageSetNumbering,
    *,
    add_image_metadata: bool,
    add_image_file_names: bool,
    experiment_tables: tuple[MeasurementTable, ...] | None = None,
    required_subjects: frozenset[str] | None = None,
) -> tuple[
    OrderedDict[str, ColumnarRows],
    tuple[str, ...],
]:
    accumulator = WideMeasurementRowAccumulator(
        CELLPROFILER_MEASUREMENT_DIALECT.row_identity_contract,
        required_subjects=required_subjects,
    )
    projected_tables: list[
        tuple[StoredRuntimeValue, MeasurementTable, ColumnarRows | None]
    ] = []
    source_metadata_by_image_number: OrderedDict[
        int,
        list[tuple[Mapping[str, object], Mapping[str, object]]],
    ] = OrderedDict()
    all_tables: list[MeasurementTable] = []
    slice_axis = MeasurementRowAxisField.SLICE_INDEX
    for _spec, record_tables in _record_measurement_tables(artifact_batch):
        all_tables.extend(table for _record, table in record_tables)
        for record, table in record_tables:
            projection = MeasurementRowsAxisProjection.from_rows(table.rows)
            image_numbers_by_slice = image_numbers.for_source_slices(
                scope=record.key.scope,
                provenance=table.source_provenance,
                slice_indices=image_numbers.source_slices_for_measurement_table(
                    table, projection=projection
                ),
                owner=table.name,
            )
            default_subject = _measurement_subject_name(table)
            if accumulator.admits_declared_rows(
                table.rows,
                default_subject=default_subject,
                default_scope=table.subject.scope,
            ):
                projected_rows = image_numbers.project_measurement_rows(
                    scope=record.key.scope,
                    table=table,
                    projection=projection,
                )
                accumulator.add_declared_rows(
                    projected_rows,
                    CELLPROFILER_MEASUREMENT_DIALECT,
                    default_subject=default_subject,
                    default_scope=table.subject.scope,
                    object_id_field=table.subject.object_id_field,
                    qualifier_field_names=CELLPROFILER_MEASUREMENT_DIALECT.row_qualifier_field_names(),
                )
            else:
                image_numbers.admit_measurement_references(
                    scope=record.key.scope,
                    table=table,
                    projection=projection,
                )
                projected_rows = None
            if required_subjects is not None:
                projected_tables.append((record, table, projected_rows))
            for (
                image_number,
                original_metadata,
                acquisition,
                file_values,
            ) in _source_metadata_measurement_rows(
                table,
                image_numbers_by_slice,
                add_image_metadata=add_image_metadata,
                add_image_file_names=add_image_file_names,
            ):
                source_metadata_by_image_number.setdefault(
                    image_number,
                    [],
                ).append((original_metadata, acquisition))
                if file_values:
                    accumulator.add_declared_rows(
                        MeasurementSparseColumnarRows.from_rows(
                            ({slice_axis.value: image_number, **file_values},),
                            fields=(
                                FieldSpec(slice_axis.value, int),
                                *(
                                    FieldSpec(name, str, required=False)
                                    for name in file_values
                                ),
                            ),
                        ),
                        CELLPROFILER_MEASUREMENT_DIALECT,
                        default_subject="Image",
                        default_scope=MeasurementScope.SAMPLE,
                    )
    if experiment_tables is None:
        experiment_tables = CellProfilerModule.derive_experiment_measurement_tables(
            all_tables
        )
    for table in experiment_tables:
        accumulator.add_declared_rows(
            table.rows,
            CELLPROFILER_MEASUREMENT_DIALECT,
            default_subject=_measurement_subject_name(table),
            default_scope=table.subject.scope,
            object_id_field=table.subject.object_id_field,
            qualifier_field_names=CELLPROFILER_MEASUREMENT_DIALECT.row_qualifier_field_names(),
        )
    source_metadata_rows = tuple(
        {
            MeasurementRowAxisField.SLICE_INDEX.value: image_number,
            **{
                f"Metadata_{field_name}": value
                for field_name, value in consensus.items()
            },
        }
        for image_number, metadata_rows in source_metadata_by_image_number.items()
        for consensus in (_source_metadata_consensus(metadata_rows),)
        if consensus is not None
    )
    if source_metadata_rows:
        metadata_field_names = tuple(
            dict.fromkeys(
                field_name
                for row in source_metadata_rows
                for field_name in row
                if field_name != MeasurementRowAxisField.SLICE_INDEX.value
            )
        )
        accumulator.add_declared_rows(
            MeasurementSparseColumnarRows.from_rows(
                source_metadata_rows,
                fields=(
                    FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                    *(
                        FieldSpec(field_name, str, required=False)
                        for field_name in metadata_field_names
                    ),
                ),
            ),
            CELLPROFILER_MEASUREMENT_DIALECT,
            default_subject="Image",
            default_scope=MeasurementScope.SAMPLE,
        )
    tables = OrderedDict(
        (subject, _cellprofiler_rows(rows))
        for subject, rows in accumulator.columnar_rows_by_subject().items()
    )
    object_subjects = accumulator.object_subjects()
    if required_subjects is not None:
        image_rows = tables.get("Image")
        additional_subjects = (
            frozenset()
            if image_rows is None
            else SpreadsheetFileSelection.reference_mean_subjects(
                image_rows, object_subjects
            ).difference(required_subjects)
        )
        if additional_subjects:
            accumulator.required_subjects = frozenset(additional_subjects)
            for record, table, projected_rows in projected_tables:
                default_subject = _measurement_subject_name(table)
                if not accumulator.admits_declared_rows(
                    table.rows,
                    default_subject=default_subject,
                    default_scope=table.subject.scope,
                ):
                    continue
                if projected_rows is None:
                    projected_rows = image_numbers.project_measurement_rows(
                        scope=record.key.scope,
                        table=table,
                    )
                accumulator.add_declared_rows(
                    projected_rows,
                    CELLPROFILER_MEASUREMENT_DIALECT,
                    default_subject=default_subject,
                    default_scope=table.subject.scope,
                    object_id_field=table.subject.object_id_field,
                    qualifier_field_names=CELLPROFILER_MEASUREMENT_DIALECT.row_qualifier_field_names(),
                )
            tables.update(
                (subject, _cellprofiler_rows(rows))
                for subject, rows in accumulator.columnar_rows_by_subject(
                    subjects=frozenset(additional_subjects)
                ).items()
            )
    return tables, object_subjects


def _source_metadata_consensus(
    rows: Sequence[tuple[Mapping[str, object], Mapping[str, object]]],
) -> Mapping[str, object] | None:
    """Fold each existing source role without treating absent extraction as data.

    Original fields previously participated only when extraction existed.
    Preserve that rule while independently folding requested acquisition facts;
    original spelling/values remain authoritative when namespaces overlap.
    """
    original = source_component_metadata_consensus(
        tuple(row[0] for row in rows if row[0])
    )
    acquisition = source_component_metadata_consensus(tuple(row[1] for row in rows))
    if original is None and acquisition is None:
        return None
    return {**(acquisition or {}), **(original or {})}


def _source_metadata_measurement_rows(
    table: MeasurementTable,
    image_numbers_by_slice: Mapping[int, int],
    *,
    add_image_metadata: bool,
    add_image_file_names: bool,
) -> tuple[
    tuple[int, Mapping[str, object], Mapping[str, object], Mapping[str, str]], ...
]:
    """Project producer-owned source metadata into CellProfiler Image rows."""

    rows: list[
        tuple[int, Mapping[str, object], Mapping[str, object], Mapping[str, str]]
    ] = []
    dialect = CellProfilerDatabaseColumnDialect()
    image_subject = MeasurementSubject(
        MeasurementScope.SAMPLE, CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE)
    )
    for slice_index in image_numbers_by_slice:
        provenance = table.source_provenance.for_source_plane(slice_index)
        component_metadata = provenance.source_component_metadata
        metadata = (
            {}
            if component_metadata is None
            else dialect.source_metadata_items(component_metadata)
        )
        acquisition: dict[str, object] = {}
        if add_image_metadata:
            if component_metadata is not None:
                acquisition.update(
                    dialect.source_acquisition_values(component_metadata)
                )
            source_path = provenance.for_provenance_source_metadata_measurement_rows()
            if source_path is not None:
                acquisition.update(dialect.source_file_location_values(source_path))
        file_values: dict[str, str] = {}
        for name in (
            provenance.represented_source_image_names if add_image_file_names else ()
        ):
            named_source = provenance.for_source_image(name)
            named_source.for_named_source_source_metadata_measurement_rows(file_values, image_subject, dialect, name)
        if metadata or acquisition or file_values:
            rows.append(
                (image_numbers_by_slice[slice_index], metadata, acquisition, file_values)
            )
    return tuple(rows)


def _relationship_rows(
    artifact_batch: RuntimeArtifactBatch,
    image_numbers: CellProfilerImageSetNumbering,
) -> ColumnarRows:
    rows: list[Mapping[str, object]] = []
    for record in _records_in_contract_order(
        artifact_batch,
        RelationshipsArtifactType,
    ):
        relationship = cast(ObjectRelationship, record.data)
        image_numbers_by_slice = image_numbers.for_source_slices(
            scope=record.key.scope,
            provenance=relationship.source_provenance,
            slice_indices=relationship.payload.slice_indices,
            owner=relationship.name,
        )
        rows.extend(
            MeasurementRowsAxisProjection.from_rows(
                relationship.row_mappings()
            ).remap_runtime_slice_indices(image_numbers_by_slice)
        )
    names = tuple(dict.fromkeys(name for row in rows for name in row))
    # Relationship rows are separate edges, not sparse fragments to coalesce.
    return _cellprofiler_rows(
        MeasurementSparseColumnarRows(
            {
                name: tuple(row.get(name, MEASUREMENT_SPARSE_CELL) for row in rows)
                for name in names
            },
            fields=tuple(FieldSpec(name, required=False) for name in names),
        )
    )


def _cellprofiler_rows(rows: ColumnarRows) -> ColumnarRows:
    """Project declared image coordinates once while retaining sparse columns."""
    slice_field = MeasurementRowAxisField.SLICE_INDEX.value
    image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
    if slice_field not in rows.columns:
        return rows
    source_values = rows.column_values(slice_field)
    values = np.empty(len(source_values), dtype=object)
    for index, value in enumerate(source_values):
        if is_structural_missing_measurement_cell(value):
            values[index] = value
            continue
        number = measurement_axis_integer_value(
            value, MeasurementRowAxisField.SLICE_INDEX
        )
        if number is None:
            raise ValueError(
                "CellProfiler spreadsheet export requires an integer "
                f"{slice_field!r}, got {value!r}."
            )
        values[index] = number
    return MeasurementSparseColumnarRows(
        {
            image_field if name == slice_field else name: (
                values if name == slice_field else rows.column_values(name)
            )
            for name in rows.columns
        },
        fields=tuple(
            replace(field, name=image_field) if field.name == slice_field else field
            for field in rows.fields
        ),
        object_row_identity=rows.object_row_identity,
    )


def _records_in_contract_order(
    artifact_batch: RuntimeArtifactBatch,
    artifact_type: type[ArtifactType],
) -> tuple[StoredRuntimeValue, ...]:
    return tuple(
        record
        for spec in artifact_batch.specs_of_type(artifact_type)
        for records in artifact_batch.records(spec.ref()).values()
        for record in records
    )


def _measurement_subject_name(table: MeasurementTable) -> str:
    subject = table.subject
    if subject is None:
        return table.name
    if subject.scope.is_sample:
        return CELLPROFILER_MEASUREMENT_DIALECT.scope_name(MeasurementScope.SAMPLE)
    if subject.scope.is_run:
        return SpreadsheetFileSelection.experiment_subject_name
    if subject.scope.is_object:
        return subject.for_subject_measurement_subject_name(table)
    return subject.name or table.name


def _with_requested_aggregates(
    tables: OrderedDict[str, ColumnarRows],
    *,
    object_subjects: tuple[str, ...],
    mean: bool,
    median: bool,
    standard_deviation: bool,
    source_tables: OrderedDict[str, ColumnarRows] | None = None,
) -> OrderedDict[str, ColumnarRows]:
    source_tables = tables if source_tables is None else source_tables
    source_image = source_tables.get("Image")
    reference_means = frozenset(
        name
        for name in (() if source_image is None else source_image.columns)
        if CellProfilerMeasurementDialect.row_identity_contract.is_aggregate_sample_number_reference(name)
    )
    if not (mean or median or standard_deviation or reference_means):
        return tables
    image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
    image = tables.get("Image")
    image_numbers = (
        ()
        if image is None or image_field not in image.columns
        else image.column_values(image_field)
    )
    image_indexes = {
        value: index
        for index, value in enumerate(image_numbers)
        if not is_structural_missing_measurement_cell(value)
    }
    columns = (
        {}
        if image is None
        else {
            name: ColumnarRows.column_array(image.column_values(name)).astype(
                object, copy=True
            )
            for name in image.columns
        }
    )
    fields = [] if image is None else list(image.fields)
    for subject in object_subjects:
        rows = source_tables.get(subject)
        selected_rows = tables.get(subject)
        if rows is None:
            continue
        if image_field not in rows.columns:
            raise ValueError(
                f"Object measurement aggregation requires image_number in every {subject!r} row."
            )
        feature_names = frozenset(
            feature
            for feature in rows.columns
            if (
                (mean or median or standard_deviation)
                and selected_rows is not None
                and feature in selected_rows.columns
            )
            or f"Mean_{subject}_{feature}" in reference_means
        )
        if not feature_names:
            continue
        groups: OrderedDict[object, list[int]] = OrderedDict()
        for index, number in enumerate(rows.column_values(image_field)):
            if is_structural_missing_measurement_cell(number):
                raise ValueError(
                    f"Object measurement aggregation requires image_number in every {subject!r} row."
                )
            groups.setdefault(number, []).append(index)
        for number, indexes in groups.items():
            image_index = image_indexes.get(number)
            if image_index is None:
                raise ValueError(
                    "Object measurement aggregation requires a producer-declared "
                    f"Image measurement row for {image_field}={number!r}."
                )
            for feature, values in _numeric_features(
                rows,
                np.asarray(indexes, dtype=np.intp),
                feature_names=feature_names,
            ):
                for prefix, enabled, calculate in (
                    ("Mean", mean, statistics.fmean),
                    ("Median", median, statistics.median),
                    ("StDev", standard_deviation, statistics.pstdev),
                ):
                    name = f"{prefix}_{subject}_{feature}"
                    reference_mean = prefix == "Mean" and name in reference_means
                    if reference_mean:
                        # Preserve selection: recompute only retained declared means.
                        if name not in columns:
                            continue
                    elif (
                        not enabled
                        or selected_rows is None
                        or feature not in selected_rows.columns
                    ):
                        continue
                    if name not in columns:
                        columns[name] = np.full(
                            len(image_numbers),
                            MEASUREMENT_SPARSE_CELL,
                            dtype=object,
                        )
                        fields.append(FieldSpec(name, required=False))
                    # Retain the existing statistics owner and float-cell semantics.
                    columns[name][image_index] = calculate(
                        float(value) for value in values
                    )
    updated = OrderedDict(tables)
    updated["Image"] = MeasurementSparseColumnarRows(columns, fields=tuple(fields))
    return updated


def _numeric_features(
    rows: ColumnarRows,
    indexes: np.ndarray,
    *,
    feature_names: frozenset[str],
) -> tuple[tuple[str, np.ndarray], ...]:
    """Derive numerical columns in first-present-cell order for one image."""
    axis_fields = frozenset(
        (
            *MeasurementRowAxisField.field_names(),
            CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
        )
    )
    features = []
    for position, name in enumerate(rows.columns):
        if name in axis_fields or name not in feature_names:
            continue
        values = ColumnarRows.column_array(rows.column_values(name))[indexes]
        if values.dtype.hasobject:
            present = np.fromiter(
                (not is_structural_missing_measurement_cell(value) for value in values),
                dtype=bool,
                count=len(values),
            )
            locations = np.flatnonzero(present)
            if not len(locations):
                continue
            first = int(locations[0])
            values = values[present]
            if not all(
                isinstance(value, Real) and not isinstance(value, bool)
                for value in values
            ):
                continue
        else:
            if not len(values) or values.dtype.kind not in "iuf":
                continue
            first = 0
        features.append((first, position, name, values))
    return tuple(
        (name, values)
        for _first, _position, name, values in sorted(
            features, key=lambda value: value[:2]
        )
    )


def _with_image_columns_on_objects(
    tables: OrderedDict[str, ColumnarRows],
    *,
    object_subjects: tuple[str, ...],
    image_rows: ColumnarRows,
    add_metadata: bool,
    add_file_names: bool,
) -> OrderedDict[str, ColumnarRows]:
    if not (add_metadata or add_file_names):
        return tables
    # Image metadata is small; retain its existing naming policy, without rebuilding
    # complete object row dictionaries just to project the selected columns.
    image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
    image_columns_by_number = {
        row[image_field]: _image_columns_for_objects(
            row,
            add_metadata=add_metadata,
            add_file_names=add_file_names,
        )
        for row in image_rows.iter_row_mappings()
        if image_field in row
    }
    updated = OrderedDict(tables)
    for subject in object_subjects:
        rows = tables.get(subject)
        if rows is None:
            continue
        columns = {
            name: ColumnarRows.column_array(rows.column_values(name)).copy()
            for name in rows.columns
        }
        fields = list(rows.fields)
        for index, number in enumerate(rows.column_values(image_field)):
            additions = image_columns_by_number.get(number, {})
            for name, value in additions.items():
                if name not in columns:
                    columns[name] = np.full(
                        rows.row_count(), MEASUREMENT_SPARSE_CELL, dtype=object
                    )
                    fields.append(FieldSpec(name, required=False))
                if is_structural_missing_measurement_cell(columns[name][index]):
                    columns[name][index] = value
        updated[subject] = MeasurementSparseColumnarRows(
            columns, fields=tuple(fields), object_row_identity=rows.object_row_identity
        )
    return updated


def _image_columns_for_objects(
    image_row: Mapping[str, object],
    *,
    add_metadata: bool,
    add_file_names: bool,
) -> Mapping[str, object]:
    result = {}
    for field_name, value in image_row.items():
        normalized = normalize_runtime_identifier(field_name)
        selected = (
            add_metadata and normalized.startswith(("metadata_", "image_metadata_"))
        ) or (
            add_file_names
            and normalized.startswith(
                (
                    "file_name_",
                    "path_name_",
                    "filename_",
                    "pathname_",
                    "url_",
                    "image_file_name_",
                    "image_path_name_",
                    "image_filename_",
                    "image_pathname_",
                    "image_url_",
                )
            )
        )
        if not selected:
            continue
        output_name = (
            field_name
            if normalized.startswith(("metadata_", "image_"))
            else f"Image_{field_name}"
        )
        result.setdefault(output_name, value)
    return result
