from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.measurements.spatial_grid_schema import (
    SpatialGridOrdering,
    SpatialGridOrigin,
    SpatialGridShapeFields,
)
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.registry import KeyedAutoRegistry
from arraypipe.util.numba_runtime import njit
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


@dataclass(slots=True)
class SpatialGridDefinitionBase(
    SpatialGridShapeFields,
    KeyedAutoRegistry,
    registry_key="registry_key",
):
    """Shared CellProfiler DefineGrid coordinate policy."""

    image_shape_yx: tuple[int, int]

    @classmethod
    def registered_definition_types(
        cls,
    ) -> tuple[type[SpatialGridDefinitionBase], ...]:
        return tuple(cls.__registry__.values())

    def canonical_row_index(self, row: int) -> int:
        if self.origin.reverses_rows:
            return self.rows - row
        return row - 1

    def canonical_column_index(self, column: int) -> int:
        if self.origin.reverses_columns:
            return self.columns - column
        return column - 1

    def canonical_row_col(self, row: int, column: int) -> tuple[int, int]:
        return (self.canonical_row_index(row), self.canonical_column_index(column))


@dataclass(slots=True)
class SpatialGridManualDefinition(SpatialGridDefinitionBase):
    """Manual two-spot CellProfiler DefineGrid geometry policy."""

    registry_key = "manual"
    first_spot: GridSpotReference
    second_spot: GridSpotReference

    def spatial_grid(self) -> SpatialGrid:
        first_row, first_column = self.canonical_row_col(
            self.first_spot.row, self.first_spot.column
        )
        second_row, second_column = self.canonical_row_col(
            self.second_spot.row, self.second_spot.column
        )
        x_spacing = (
            1.0
            if first_column == second_column
            else float(self.first_spot.x - self.second_spot.x)
            / float(first_column - second_column)
        )
        y_spacing = (
            1.0
            if first_row == second_row
            else float(self.first_spot.y - self.second_spot.y)
            / float(first_row - second_row)
        )
        x_origin = int(self.first_spot.x - first_column * x_spacing)
        y_origin = int(self.first_spot.y - first_row * y_spacing)
        return spatial_grid_from_spacing(
            rows=self.rows,
            columns=self.columns,
            x_spacing=abs(x_spacing),
            y_spacing=abs(y_spacing),
            x_origin=x_origin,
            y_origin=y_origin,
            origin=self.origin,
            ordering=self.ordering,
            image_shape_yx=self.image_shape_yx,
        )


@dataclass(slots=True)
class SpatialGridAutomaticDefinition(SpatialGridDefinitionBase):
    """Automatic CellProfiler DefineGrid geometry policy from object extrema."""

    registry_key = "automatic"
    labels: np.ndarray

    def spatial_grid(self) -> SpatialGrid:
        object_count, first_y, first_x, second_y, second_x = label_centroid_extremes(
            object_label_dense_array(self.labels, dtype=np.int32)
        )
        if object_count < 2:
            raise ValueError("Need at least 2 objects to define grid automatically.")
        first_row, second_row = (
            (self.rows, 1) if self.origin.reverses_rows else (1, self.rows)
        )
        first_column, second_column = (
            (self.columns, 1) if self.origin.reverses_columns else (1, self.columns)
        )
        manual_definition = SpatialGridManualDefinition(
            rows=self.rows,
            columns=self.columns,
            first_spot=GridSpotReference.at(first_x, first_y, first_row, first_column),
            second_spot=GridSpotReference.at(
                second_x, second_y, second_row, second_column
            ),
            origin=self.origin,
            ordering=self.ordering,
            image_shape_yx=self.image_shape_yx,
        )
        first_row_c, first_col_c = manual_definition.canonical_row_col(
            first_row, first_column
        )
        second_row_c, second_col_c = manual_definition.canonical_row_col(
            second_row, second_column
        )
        if first_col_c != second_col_c:
            x_spacing = float(first_x - second_x) / float(first_col_c - second_col_c)
        else:
            x_spacing = (second_x - first_x) / max(self.columns - 1, 1)
        if first_row_c != second_row_c:
            y_spacing = float(first_y - second_y) / float(first_row_c - second_row_c)
        else:
            y_spacing = (second_y - first_y) / max(self.rows - 1, 1)
        return spatial_grid_from_spacing(
            rows=self.rows,
            columns=self.columns,
            x_spacing=abs(x_spacing),
            y_spacing=abs(y_spacing),
            x_origin=int(np.floor(first_x - first_col_c * x_spacing)),
            y_origin=int(np.floor(first_y - first_row_c * y_spacing)),
            origin=self.origin,
            ordering=self.ordering,
            image_shape_yx=self.image_shape_yx,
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
