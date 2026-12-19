from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.measurements.runtime_spatial_grid import (
    SpatialGridOrdering,
    SpatialGridOrigin,
)
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.payload.numba_runtime import njit
from openhcs.domains.microscopy.geometry import GridIndexFields


def label_centroid_extremes(
    labels: np.ndarray,
) -> tuple[int, float, float, float, float]:
    """Return object count and min/max centroid coordinates for dense labels."""
    label_array = np.ascontiguousarray(labels, dtype=np.int32)
    if label_array.ndim != 2:
        raise ValueError(f"Automatic grid labels must be 2D, got {label_array.ndim}D.")
    return _label_centroid_extremes_numba(label_array)


@njit(cache=True)
def _label_centroid_extremes_numba(
    labels: np.ndarray,
) -> tuple[int, float, float, float, float]:
    max_label = 0
    height, width = labels.shape
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > max_label:
                max_label = label
    if max_label <= 0:
        return (0, 0.0, 0.0, 0.0, 0.0)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    y_sums = np.zeros(max_label + 1, dtype=np.float64)
    x_sums = np.zeros(max_label + 1, dtype=np.float64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            counts[label] += 1
            y_sums[label] += float(y)
            x_sums[label] += float(x)
    object_count = 0
    first_y = np.inf
    first_x = np.inf
    second_y = -np.inf
    second_x = -np.inf
    for label in range(1, max_label + 1):
        count = counts[label]
        if count == 0:
            continue
        object_count += 1
        centroid_y = y_sums[label] / count
        centroid_x = x_sums[label] / count
        if centroid_y < first_y:
            first_y = centroid_y
        if centroid_y > second_y:
            second_y = centroid_y
        if centroid_x < first_x:
            first_x = centroid_x
        if centroid_x > second_x:
            second_x = centroid_x
    if object_count == 0:
        return (0, 0.0, 0.0, 0.0, 0.0)
    return (object_count, first_y, first_x, second_y, second_x)


@dataclass(frozen=True, slots=True)
class GridSpotReference(GridIndexFields):
    """One user-selected spot in CellProfiler DefineGrid coordinates."""

    x: float
    y: float

    @classmethod
    def at(cls, x: float, y: float, row: int, column: int) -> GridSpotReference:
        """Construct a spot reference from pixel coordinates and grid indices."""
        return cls(x, y, row=row, column=column)


def _canonical_grid_row_col(
    row: int,
    column: int,
    *,
    rows: int,
    columns: int,
    origin: SpatialGridOrigin,
) -> tuple[int, int]:
    canonical_row = rows - row if origin.reverses_rows else row - 1
    canonical_col = columns - column if origin.reverses_columns else column - 1
    return (canonical_row, canonical_col)


def manual_spatial_grid(
    *,
    rows: int,
    columns: int,
    first_spot: GridSpotReference,
    second_spot: GridSpotReference,
    origin: SpatialGridOrigin,
    ordering: SpatialGridOrdering,
    image_shape_yx: tuple[int, int],
) -> SpatialGrid:
    """Build a CellProfiler DefineGrid SpatialGrid from two reference spots."""
    first_row, first_column = _canonical_grid_row_col(
        first_spot.row,
        first_spot.column,
        rows=rows,
        columns=columns,
        origin=origin,
    )
    second_row, second_column = _canonical_grid_row_col(
        second_spot.row,
        second_spot.column,
        rows=rows,
        columns=columns,
        origin=origin,
    )
    x_spacing = (
        1.0
        if first_column == second_column
        else float(first_spot.x - second_spot.x) / float(first_column - second_column)
    )
    y_spacing = (
        1.0
        if first_row == second_row
        else float(first_spot.y - second_spot.y) / float(first_row - second_row)
    )
    x_origin = int(first_spot.x - first_column * x_spacing)
    y_origin = int(first_spot.y - first_row * y_spacing)
    return spatial_grid_from_spacing(
        rows=rows,
        columns=columns,
        x_spacing=abs(x_spacing),
        y_spacing=abs(y_spacing),
        x_origin=x_origin,
        y_origin=y_origin,
        origin=origin,
        ordering=ordering,
        image_shape_yx=image_shape_yx,
    )


def automatic_spatial_grid(
    *,
    rows: int,
    columns: int,
    labels: np.ndarray,
    origin: SpatialGridOrigin,
    ordering: SpatialGridOrdering,
    image_shape_yx: tuple[int, int],
) -> SpatialGrid:
    """Build a CellProfiler DefineGrid SpatialGrid from object centroid extrema."""
    object_count, first_y, first_x, second_y, second_x = label_centroid_extremes(
        object_label_dense_array(labels, dtype=np.int32)
    )
    if object_count < 2:
        raise ValueError("Need at least 2 objects to define grid automatically.")
    first_row, second_row = (rows, 1) if origin.reverses_rows else (1, rows)
    first_column, second_column = (
        (columns, 1) if origin.reverses_columns else (1, columns)
    )
    first_row_c, first_col_c = _canonical_grid_row_col(
        first_row, first_column, rows=rows, columns=columns, origin=origin
    )
    second_row_c, second_col_c = _canonical_grid_row_col(
        second_row, second_column, rows=rows, columns=columns, origin=origin
    )
    if first_col_c != second_col_c:
        x_spacing = float(first_x - second_x) / float(first_col_c - second_col_c)
    else:
        x_spacing = (second_x - first_x) / max(columns - 1, 1)
    if first_row_c != second_row_c:
        y_spacing = float(first_y - second_y) / float(first_row_c - second_row_c)
    else:
        y_spacing = (second_y - first_y) / max(rows - 1, 1)
    return spatial_grid_from_spacing(
        rows=rows,
        columns=columns,
        x_spacing=abs(x_spacing),
        y_spacing=abs(y_spacing),
        x_origin=int(np.floor(first_x - first_col_c * x_spacing)),
        y_origin=int(np.floor(first_y - first_row_c * y_spacing)),
        origin=origin,
        ordering=ordering,
        image_shape_yx=image_shape_yx,
    )


def spatial_grid_from_spacing(
    *,
    rows: int,
    columns: int,
    x_spacing: float,
    y_spacing: float,
    x_origin: float,
    y_origin: float,
    origin: SpatialGridOrigin,
    ordering: SpatialGridOrdering,
    image_shape_yx: tuple[int, int],
) -> SpatialGrid:
    """Build an OpenHCS SpatialGrid from CP DefineGrid spacing fields."""
    total_width = int(abs(x_spacing) * columns)
    total_height = int(abs(y_spacing) * rows)
    return SpatialGrid(
        name="grid_info",
        rows=rows,
        columns=columns,
        x_spacing=abs(x_spacing),
        y_spacing=abs(y_spacing),
        x_origin=int(x_origin),
        y_origin=int(y_origin),
        total_width=total_width,
        total_height=total_height,
        origin=origin,
        ordering=ordering,
        x_locations=tuple(
            (float(int(x_origin + index * abs(x_spacing))) for index in range(columns))
        ),
        y_locations=tuple(
            (float(int(y_origin + index * abs(y_spacing))) for index in range(rows))
        ),
        source_spatial_shape_yx=image_shape_yx,
    )
