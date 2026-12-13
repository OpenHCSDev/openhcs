from __future__ import annotations

import statistics
from collections import OrderedDict
from collections.abc import Mapping
from numbers import Real

import numpy as np
from arraypipe.measurements.measurement_row_values import (
    MEASUREMENT_SPARSE_CELL,
    is_structural_missing_measurement_cell,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from openhcs.interop.cellprofiler.measurement_dialect import CellProfilerMeasurementDialect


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
