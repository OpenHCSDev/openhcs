from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass, replace
from pathlib import Path
from typing import cast

import numpy as np
from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactBatch
from arraypipe.artifacts.payload_kinds import RelationshipsArtifactType
from arraypipe.callable.callable_declarations import DatasetExecutionScope
from arraypipe.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from arraypipe.callable.runtime_batch_executors import (
    RuntimeBatchExecutionDomain,
    runtime_batch_executor,
    runtime_callable_defaults,
)
from arraypipe.context.processing_context import ExecutingContext
from arraypipe.materialization.csv_outputs import (
    ColumnarCsvOutput,
    RenderedColumnarCsvOutput,
)
from arraypipe.measurements.measurement_row_values import MEASUREMENT_SPARSE_CELL
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.object_labels.runtime_relationships import (
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.field_spec import FieldSpec
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    RuntimeKwargsRecord,
)
from arraypipe.pipeline.function_contracts import (
    execution_scope,
    runtime_bound_parameters,
)

from openhcs.interop.cellprofiler.image_set_numbering import CellProfilerImageSetNumbering
from openhcs.interop.cellprofiler.measurement_dialect import CellProfilerMeasurementDialect
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_option_types import (
    SpreadsheetColumnSelection,
    SpreadsheetDelimiter,
    SpreadsheetNanRepresentation,
)
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_options import SpreadsheetFileSelection

import re
from collections.abc import Mapping
from pathlib import PurePosixPath
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
)
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from openhcs.processing.backends.cellprofiler.io_and_display.spreadsheet_options import (
    _coerce_enum,
)
import statistics
from numbers import Real
from arraypipe.measurements.measurement_row_values import (
    is_structural_missing_measurement_cell,
)

from collections.abc import Sequence
from arraypipe.artifact_store.runtime_artifact_records import StoredRuntimeValue
from arraypipe.measurements.measurement_row_materialization import MeasurementRowsAxisProjection
from arraypipe.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
    measurement_axis_integer_value,
)
from arraypipe.measurements.wide_measurement_accumulator import WideMeasurementRowAccumulator
from arraypipe.source.source_image_identity import source_component_metadata_consensus
from arraypipe.artifacts.kinds import ArtifactType
from openhcs.interop.cellprofiler.database_column_dialect import CellProfilerDatabaseColumnDialect
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)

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

_METADATA_TEMPLATE = re.compile(r"\{(?P<name>[A-Za-z_][A-Za-z0-9_]*)\}")

def prepare_spreadsheet_bundle(
    artifact_batch: RuntimeArtifactBatch,
    *,
    delimiter: SpreadsheetDelimiter = SpreadsheetDelimiter.COMMA,
    add_image_metadata: bool = False,
    add_image_file_names: bool = False,
    select_measurements: bool = False,
    selected_columns: tuple[SpreadsheetColumnSelection, ...] = (),
    calculate_aggregate_means: bool = False,
    calculate_aggregate_medians: bool = False,
    calculate_aggregate_standard_deviations: bool = False,
    output_directory: str = "",
    export_all_measurement_types: bool = True,
    file_selections: tuple[SpreadsheetFileSelection, ...] = (),
    nan_representation: SpreadsheetNanRepresentation = (
        SpreadsheetNanRepresentation.NAN
    ),
    add_filename_prefix: bool = True,
    filename_prefix: str = "MyExpt_",
    context: ExecutingContext | None = None,
    image_numbers: CellProfilerImageSetNumbering | None = None,
    experiment_tables: tuple[MeasurementTable, ...] | None = None,
) -> dict[str, ColumnarCsvOutput]:
    """Prepare exactly the measurement records selected by ``artifact_batch``."""

    if not isinstance(artifact_batch, RuntimeArtifactBatch):
        raise TypeError("artifact_batch must be RuntimeArtifactBatch.")
    delimiter = _coerce_enum(SpreadsheetDelimiter, delimiter)
    nan_representation = _coerce_enum(
        SpreadsheetNanRepresentation,
        nan_representation,
    )
    selected_columns = tuple(selected_columns)
    if any(
        False
        for selection in selected_columns
    ):
        raise TypeError(
            "selected_columns must contain SpreadsheetColumnSelection values."
        )
    file_selections = tuple(file_selections)
    if any(
        False
        for selection in file_selections
    ):
        raise TypeError("file_selections must contain SpreadsheetFileSelection values.")

    if image_numbers is None:
        image_numbers = CellProfilerImageSetNumbering(
            artifact_batch.source_image_set_identity_policy
        )
    if not SpreadsheetFileSelection.admits_subject(
        SpreadsheetFileSelection.experiment_subject_name,
        export_all_measurement_types=bool(export_all_measurement_types),
        file_selections=file_selections,
    ):
        experiment_tables = ()
    tables, object_subjects = _measurement_tables(
        artifact_batch,
        image_numbers,
        add_image_metadata=add_image_metadata,
        add_image_file_names=add_image_file_names,
        experiment_tables=experiment_tables,
        required_subjects=SpreadsheetFileSelection.measurement_subjects(
            export_all_measurement_types=bool(export_all_measurement_types),
            file_selections=file_selections,
            calculates_aggregates=bool(
                calculate_aggregate_means
                or calculate_aggregate_medians
                or calculate_aggregate_standard_deviations
            ),
        ),
    )
    if SpreadsheetFileSelection.admits_subject(
        SpreadsheetFileSelection.relationship_subject_name,
        export_all_measurement_types=bool(export_all_measurement_types),
        file_selections=file_selections,
    ):
        relationship_rows = _relationship_rows(artifact_batch, image_numbers)
        if relationship_rows:
            tables[SpreadsheetFileSelection.relationship_subject_name] = (
                relationship_rows
            )
    source_image_rows = tables.get(
        "Image", MeasurementSparseColumnarRows({}, fields=())
    )

    source_tables = tables
    tables = _selected_table_columns(
        tables,
        selected_columns=selected_columns,
        enabled=bool(select_measurements),
    )
    tables = _with_requested_aggregates(
        tables,
        object_subjects=object_subjects,
        mean=bool(calculate_aggregate_means),
        median=bool(calculate_aggregate_medians),
        standard_deviation=bool(calculate_aggregate_standard_deviations),
        source_tables=source_tables,
    )
    tables = _with_image_columns_on_objects(
        tables,
        object_subjects=object_subjects,
        image_rows=source_image_rows,
        add_metadata=bool(add_image_metadata),
        add_file_names=bool(add_image_file_names),
    )

    selections = (
        _automatic_file_selections(tables, delimiter)
        if export_all_measurement_types
        else file_selections
    )
    prefix = filename_prefix if add_filename_prefix else ""
    bundle: dict[str, ColumnarCsvOutput] = {}
    for selection in selections:
        selected_tables = tuple(
            (subject, tables[subject])
            for subject in selection.subjects
            if subject in tables
        )
        if not selected_tables:
            continue
        rows = selection.combined_rows(selected_tables)
        path_template = _bundle_path_template(
            output_directory=output_directory,
            prefix=prefix,
            file_name=selection.file_name,
        )
        for relative_path, selected_rows in _rows_by_resolved_path(
            path_template,
            rows,
            image_rows=source_image_rows,
        ):
            if relative_path in bundle:
                raise ValueError(
                    f"Spreadsheet export produced duplicate path {relative_path!r}."
                )
            bundle[relative_path] = selection.prepare_csv(
                selected_rows,
                active_subjects=tuple(subject for subject, _ in selected_tables),
                delimiter=delimiter,
                nan_representation=nan_representation,
            )
    if context is not None:
        image_numbers.observe_export_paths(context, tuple(bundle))
    return bundle

def _selected_table_columns(
    tables: OrderedDict[str, ColumnarRows],
    *,
    selected_columns: tuple[SpreadsheetColumnSelection, ...],
    enabled: bool,
) -> OrderedDict[str, ColumnarRows]:
    if not enabled:
        return tables
    axis_fields = (
        *MeasurementRowAxisField.field_names(),
        CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
    )
    selected = OrderedDict()
    for subject, rows in tables.items():
        fields = tuple(
            field
            for field in rows.fields
            if subject == SpreadsheetFileSelection.relationship_subject_name
            or field.name in axis_fields
            or any(
                selection.matches(subject, field.name) for selection in selected_columns
            )
        )
        selected[subject] = MeasurementSparseColumnarRows(
            {field.name: rows.column_values(field.name) for field in fields},
            fields=fields,
            object_row_identity=rows.object_row_identity,
        )
    return selected

def _automatic_file_selections(
    tables: Mapping[str, ColumnarRows],
    delimiter: SpreadsheetDelimiter,
) -> tuple[SpreadsheetFileSelection, ...]:
    return tuple(
        SpreadsheetFileSelection.for_subject(subject, delimiter) for subject in tables
    )

def _bundle_path_template(
    *,
    output_directory: str,
    prefix: str,
    file_name: str,
) -> str:
    relative_directory = output_directory.strip().replace("\\", "/").strip("/")
    path = PurePosixPath(relative_directory) / f"{prefix}{file_name}"
    return str(path)

def _rows_by_resolved_path(
    path_template: str,
    rows: ColumnarRows,
    *,
    image_rows: ColumnarRows,
) -> tuple[tuple[str, ColumnarRows], ...]:
    tokens = tuple(
        match.group("name") for match in _METADATA_TEMPLATE.finditer(path_template)
    )
    if not tokens:
        return ((path_template, rows),)
    image_field = CellProfilerMeasurementDialect.row_identity_contract.sample_number_field
    image_row_mappings = tuple(image_rows.iter_row_mappings())
    image_rows_by_number = {
        row[image_field]: row for row in image_row_mappings if image_field in row
    }
    grouped: OrderedDict[str, list[int]] = OrderedDict()
    for index, row in enumerate(rows.iter_row_mappings()):
        metadata_row = dict(image_rows_by_number.get(row.get(image_field), {}))
        metadata_row.update(row)
        replacements = {}
        for token in tokens:
            value = _optional_metadata_value(metadata_row, token)
            if value is None:
                plate_values = tuple(
                    dict.fromkeys(
                        candidate
                        for image_row in image_row_mappings
                        for candidate in (_optional_metadata_value(image_row, token),)
                        if candidate is not None
                    )
                )
                if len(plate_values) != 1:
                    raise ValueError(
                        "Spreadsheet path template cannot resolve metadata field "
                        f"{token!r} for an unscoped row; plate values are "
                        f"{plate_values!r}."
                    )
                value = plate_values[0]
            replacements[token] = value
        relative_path = path_template.format_map(replacements)
        grouped.setdefault(relative_path, []).append(index)
    return tuple(
        (
            path,
            MeasurementSparseColumnarRows(
                {
                    name: ColumnarRows.column_array(rows.column_values(name))[
                        np.asarray(indexes, dtype=np.intp)
                    ]
                    for name in rows.columns
                },
                fields=rows.fields,
                object_row_identity=rows.object_row_identity,
            ),
        )
        for path, indexes in grouped.items()
    )

def _optional_metadata_value(
    row: Mapping[str, object],
    token: str,
) -> str | None:
    candidates = {
        normalize_runtime_identifier(token),
        normalize_runtime_identifier(f"Metadata_{token}"),
        normalize_runtime_identifier(f"Image_Metadata_{token}"),
    }
    for field_name, value in row.items():
        if normalize_runtime_identifier(field_name) in candidates:
            return str(value)
    return None



@dataclass(frozen=True, slots=True)
class SpreadsheetPartitionInvocation:
    """One existing worker invocation with globally admitted image numbering."""

    artifact_batch: RuntimeArtifactBatch
    kwargs: dict[str, object]
    image_numbers: CellProfilerImageSetNumbering
    partition_fields: tuple[str, ...] = (
        CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
    )
    csv_fields: tuple[FieldSpec, ...] = ()


def _prepare_spreadsheet_partition(
    request: SpreadsheetPartitionInvocation,
) -> dict[str, RenderedColumnarCsvOutput]:
    bundle = prepare_spreadsheet_bundle(
        request.artifact_batch,
        image_numbers=request.image_numbers,
        experiment_tables=(),
        **request.kwargs,
    )
    if request.csv_fields:
        bundle = {
            path: replace(
                output,
                content=MeasurementSparseColumnarRows(
                    {
                        field.name: (
                            output.content.column_values(field.name)
                            if field.name in output.content.columns
                            else np.full(
                                len(output.content),
                                MEASUREMENT_SPARSE_CELL,
                                dtype=object,
                            )
                        )
                        for field in request.csv_fields
                    },
                    fields=request.csv_fields,
                ),
                options=replace(
                    output.options,
                    fields=[field.name for field in request.csv_fields],
                ),
            )
            for path, output in bundle.items()
        }
    return {path: output.realized_for_composition(partition_fields=request.partition_fields)
        for path, output in bundle.items()}


@dataclass(frozen=True)
class _PartitionedSpreadsheetKwargs(RuntimeKwargsRecord):
    output_directory: str | Path
    add_filename_prefix: bool
    file_selections: tuple[object, ...]
    filename_prefix: str | None = None
    export_all_measurement_types: bool | None = None
    delimiter: str | None = None

    def require_filename_prefix(self) -> str:
        if self.filename_prefix is None:
            raise KeyError("filename_prefix")
        return self.filename_prefix

    def require_export_all_measurement_types(self) -> bool:
        if self.export_all_measurement_types is None:
            raise KeyError("export_all_measurement_types")
        return self.export_all_measurement_types

    def require_delimiter(self) -> str:
        if self.delimiter is None:
            raise KeyError("delimiter")
        return self.delimiter


def _partitioned_spreadsheet_export(
    request: RuntimeArtifactPartitionBatchRequest,
) -> dict[str, ColumnarCsvOutput | RenderedColumnarCsvOutput]:
    """Use existing lanes only where exact source domains separate the export."""
    batch = request.artifact_batch
    kwargs = {**runtime_callable_defaults(request.func), **request.kwargs}
    kwargs.pop(ExecutingContext.require_parameter_name(), None)
    _decoded_kwargs = _PartitionedSpreadsheetKwargs.from_mapping(kwargs)
    path_templates = (
        str(_decoded_kwargs.output_directory),
        str(_decoded_kwargs.require_filename_prefix()) if _decoded_kwargs.add_filename_prefix else "",
        *(selection.file_name for selection in _decoded_kwargs.file_selections),
    )
    uses_metadata_path = any(
        _METADATA_TEMPLATE.search(value) for value in path_templates
    )
    if len(batch.records_by_axis) < 2:
        return prepare_spreadsheet_bundle(
            batch, context=request.runtime_context, **kwargs
        )
    image_numbers = CellProfilerImageSetNumbering(
        batch.source_image_set_identity_policy
    )
    all_tables = []
    numbers_by_axis: OrderedDict[str, list[int]] = OrderedDict()
    schemas_by_spec = {}
    declarations_by_axis = {}
    homogeneous = True
    for spec, record_tables in _record_measurement_tables(batch):
        for record, table in record_tables:
            all_tables.append(table)
            numbers = image_numbers.for_source_slices(
                scope=record.key.scope,
                provenance=table.source_provenance,
                slice_indices=image_numbers.source_slices_for_measurement_table(table),
                owner=table.name,
            )
            axis_numbers = numbers_by_axis.setdefault(record.key.scope.axis_id, [])
            axis_numbers.extend(
                number for number in numbers.values() if number not in axis_numbers
            )
            schema = table.rows.fields
            declaration = (spec.ref(), table.runtime_semantic_id)
            declarations_by_axis.setdefault(record.key.scope.axis_id, []).append(
                declaration
            )
            previous = schemas_by_spec.setdefault(declaration, schema)
            homogeneous = homogeneous and previous == schema
    if _decoded_kwargs.require_export_all_measurement_types():
        uses_metadata_path = uses_metadata_path or any(
            _METADATA_TEMPLATE.search(_measurement_subject_name(table))
            for table in all_tables
        )
    declaration_sets = tuple(tuple(values) for values in declarations_by_axis.values())
    homogeneous = homogeneous and all(
        declarations == declaration_sets[0] for declarations in declaration_sets
    )
    experiment_tables = (
        CellProfilerModule.derive_experiment_measurement_tables(all_tables)
        if SpreadsheetFileSelection.admits_subject(
            SpreadsheetFileSelection.experiment_subject_name,
            export_all_measurement_types=bool(_decoded_kwargs.require_export_all_measurement_types()),
            file_selections=_decoded_kwargs.file_selections,
        )
        else ()
    )
    relationship_subject = SpreadsheetFileSelection.relationship_subject_name
    automatic_files = bool(_decoded_kwargs.require_export_all_measurement_types())
    relationship_selections = (
        (
            SpreadsheetFileSelection.for_subject(
                relationship_subject, _decoded_kwargs.require_delimiter()
            ),
        )
        if automatic_files
        else tuple(
            selection
            for selection in _decoded_kwargs.file_selections
            if relationship_subject in selection.subjects
        )
    )
    relationships_partitionable = all(
        selection.subjects == (relationship_subject,)
        for selection in relationship_selections
    )
    relationship_invocations = []
    relationship_field_groups = []
    relationship_domains = set()
    relationship_fields = (
        *ObjectRelationshipDeclaration.exported_field_names,
        CellProfilerMeasurementDialect.row_identity_contract.sample_number_field,
    )
    if relationship_selections and relationships_partitionable:
        relationship_kwargs = {
            **kwargs,
            "export_all_measurement_types": False,
            "file_selections": relationship_selections,
        }
        # Retain the original spec-major/axis-major edge order. Declarations
        # separate producers sharing an image; source numbering separates axes.
        for spec in batch.specs_of_type(RelationshipsArtifactType):
            for axis_id, records in batch.records(spec.ref()).items():
                if not any(record.data.payload.source_ids for record in records):
                    continue
                declared_domains = set()
                for record in records:
                    relationship = cast(ObjectRelationship, record.data)
                    if not relationship.payload.source_ids:
                        continue
                    relationship_field_groups.append(
                        tuple(
                            FieldSpec(name, required=False)
                            for name in relationship.relationship_columns()
                        )
                    )
                    axis_numbers = numbers_by_axis.get(axis_id)
                    if axis_numbers is None or not relationship.payload.slice_indices:
                        relationships_partitionable = False
                        continue
                    numbers = image_numbers.for_source_slices(
                        scope=record.key.scope,
                        provenance=relationship.source_provenance,
                        slice_indices=tuple(
                            dict.fromkeys(relationship.payload.slice_indices)
                        ),
                        owner=relationship.name,
                    )
                    if any(number not in axis_numbers for number in numbers.values()):
                        relationships_partitionable = False
                    declaration = tuple(
                        relationship.declaration.exported_columns().values()
                    )
                    declared_domains.update(
                        (*declaration, number) for number in numbers.values()
                    )
                if relationship_domains.intersection(declared_domains):
                    relationships_partitionable = False
                relationship_domains.update(declared_domains)
                relationship_invocations.append(
                    SpreadsheetPartitionInvocation(
                        RuntimeArtifactBatch(
                            (spec,),
                            {axis_id: records},
                            batch.source_image_set_identity_policy,
                            batch.source_binding_plan,
                        ),
                        relationship_kwargs,
                        image_numbers,
                        relationship_fields,
                    )
                )
    if relationship_invocations:
        fields = FieldSpec.merge_exact(relationship_field_groups)
        canonical_rows = _cellprofiler_rows(
            MeasurementSparseColumnarRows(
                {field.name: () for field in fields},
                fields=fields,
            )
        )
        relationship_invocations = [
            replace(invocation, csv_fields=canonical_rows.fields)
            for invocation in relationship_invocations
        ]
    # Existing source-numbering traversal can interleave axes. Byte bodies may
    # be concatenated only when axis partitions preserve that admitted order.
    flattened_numbers = tuple(
        number for values in numbers_by_axis.values() for number in values
    )
    ordered_domains = flattened_numbers == tuple(range(1, len(flattened_numbers) + 1))
    partition_structure_ok = (
        len(numbers_by_axis) >= 2
        and relationships_partitionable
        and homogeneous
    )
    table_partition_ok = (
        not experiment_tables and ordered_domains and not uses_metadata_path
    )
    if not partition_structure_ok or not table_partition_ok:
        return prepare_spreadsheet_bundle(
            batch,
            image_numbers=image_numbers,
            experiment_tables=experiment_tables,
            context=request.runtime_context,
            **kwargs,
        )
    local_selections = tuple(
        selection
        for selection in _decoded_kwargs.file_selections
        if relationship_subject not in selection.subjects
    )
    local_kwargs = {**kwargs, "file_selections": local_selections}
    local_specs = tuple(
        spec
        for spec in batch.input_specs
        if not issubclass(spec.artifact_type, RelationshipsArtifactType)
    )
    invocations = (
        tuple(
            SpreadsheetPartitionInvocation(
                RuntimeArtifactBatch(
                    local_specs,
                    {
                        axis_id: tuple(
                            record
                            for record in batch.records_by_axis[axis_id]
                            if not issubclass(
                                record.key.artifact_type, RelationshipsArtifactType
                            )
                        )
                    },
                    batch.source_image_set_identity_policy,
                    batch.source_binding_plan,
                ),
                local_kwargs,
                image_numbers,
            )
            for axis_id in numbers_by_axis
        )
        if automatic_files or local_selections
        else ()
    ) + tuple(relationship_invocations)
    parts = request.map_partition_invocations(
        _prepare_spreadsheet_partition, invocations
    )
    by_path: OrderedDict[str, list[RenderedColumnarCsvOutput]] = OrderedDict()
    partition_fields_by_path = {}
    for invocation, part in zip(invocations, parts, strict=True):
        for path, output in part.items():
            previous = partition_fields_by_path.setdefault(
                path, invocation.partition_fields
            )
            if previous != invocation.partition_fields:
                raise ValueError(
                    "Spreadsheet partitions declare conflicting file domains."
                )
            by_path.setdefault(path, []).append(output)
    bundle = {
        path: RenderedColumnarCsvOutput.compose(
            outputs,
            partition_fields=partition_fields_by_path[path],
        )
        for path, outputs in by_path.items()
    }
    request.for_request_partitioned_spreadsheet_export(image_numbers, bundle)
    return bundle


@runtime_batch_executor(
    RuntimeBatchExecutionDomain.ARTIFACT_PARTITIONS,
    _partitioned_spreadsheet_export,
)
@execution_scope(DatasetExecutionScope())
@runtime_bound_parameters(RuntimeArtifactBatch)
def export_to_spreadsheet(
    *,
    delimiter: SpreadsheetDelimiter = SpreadsheetDelimiter.COMMA,
    add_image_metadata: bool = False,
    add_image_file_names: bool = False,
    select_measurements: bool = False,
    selected_columns: tuple[SpreadsheetColumnSelection, ...] = (),
    calculate_aggregate_means: bool = False,
    calculate_aggregate_medians: bool = False,
    calculate_aggregate_standard_deviations: bool = False,
    output_directory: str = "",
    export_all_measurement_types: bool = True,
    file_selections: tuple[SpreadsheetFileSelection, ...] = (),
    nan_representation: SpreadsheetNanRepresentation = (
        SpreadsheetNanRepresentation.NAN
    ),
    add_filename_prefix: bool = True,
    filename_prefix: str = "MyExpt_",
    artifact_batch: RuntimeArtifactBatch,
    context: ExecutingContext | None = None,
) -> dict[str, ColumnarCsvOutput]:
    """Render one plate's exact contract-selected spreadsheet file bundle.

    Args:
        add_image_metadata: Copy Image metadata into object rows, projecting
            declared acquisition components from sourced measurement tables
            when requested. Absent coordinates are not synthesized.
        add_image_file_names: Project named source paths and filenames from
            measurement provenance and copy them into object rows. Source
            image pixels are not reloaded. Existing Image features are retained
            regardless of these flags.
        file_selections: Explicit output files and their measurement subjects
            when automatic export of all measurement types is disabled.
    """

    return prepare_spreadsheet_bundle(
        artifact_batch,
        context=context,
        delimiter=delimiter,
        add_image_metadata=add_image_metadata,
        add_image_file_names=add_image_file_names,
        select_measurements=select_measurements,
        selected_columns=selected_columns,
        calculate_aggregate_means=calculate_aggregate_means,
        calculate_aggregate_medians=calculate_aggregate_medians,
        calculate_aggregate_standard_deviations=(
            calculate_aggregate_standard_deviations
        ),
        output_directory=output_directory,
        export_all_measurement_types=export_all_measurement_types,
        file_selections=file_selections,
        nan_representation=nan_representation,
        add_filename_prefix=add_filename_prefix,
        filename_prefix=filename_prefix,
    )
