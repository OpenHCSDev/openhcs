"""Grid geometric definitions, Numba kernels, and grid shape modes."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.measurements.runtime_spatial_grid import SpatialGridOrdering
from arraypipe.measurements.runtime_spatial_grid import SpatialGridSpacingFields
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelPayload
from arraypipe.payload.runtime_array_values import RuntimeArrayData

from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared.field_mixins import AnnotatedSliceObjectCountStatsMixin
from arraypipe.payload.numba_runtime import njit


@njit(cache=True)
def _fill_grid_numba(
    image_height: int,
    image_width: int,
    y_spacing: float,
    x_spacing: float,
    row_origin: int,
    col_origin: int,
    spot_table: np.ndarray,
) -> np.ndarray:
    labels = np.zeros((image_height, image_width), dtype=np.int32)
    grid_rows, grid_columns = spot_table.shape
    for grid_row in range(grid_rows):
        row_start = int(np.ceil(row_origin + grid_row * y_spacing))
        row_stop = int(np.ceil(row_origin + (grid_row + 1) * y_spacing))
        if row_start < 0:
            row_start = 0
        if row_stop > image_height:
            row_stop = image_height
        if row_start >= row_stop:
            continue
        for grid_col in range(grid_columns):
            col_start = int(np.ceil(col_origin + grid_col * x_spacing))
            col_stop = int(np.ceil(col_origin + (grid_col + 1) * x_spacing))
            if col_start < 0:
                col_start = 0
            if col_stop > image_width:
                col_stop = image_width
            if col_start >= col_stop:
                continue
            label_id = int(spot_table[grid_row, grid_col])
            for row in range(row_start, row_stop):
                for col in range(col_start, col_stop):
                    labels[row, col] = label_id
    return labels

def centers_of_labels(labels: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Calculate centers of mass for each label."""
    max_label = int(labels.max())
    if max_label == 0:
        return (np.array([]), np.array([]))
    centers_i, centers_j = _centers_of_labels_numba(
        np.asarray(labels, dtype=np.int32), max_label
    )
    return (centers_i, centers_j)

@njit(cache=True)
def _centers_of_labels_numba(
    labels: np.ndarray, max_label: int
) -> tuple[np.ndarray, np.ndarray]:
    sums_i = np.zeros(max_label + 1, dtype=np.float64)
    sums_j = np.zeros(max_label + 1, dtype=np.float64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    height, width = labels.shape
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id > 0 and label_id <= max_label:
                sums_i[label_id] += row
                sums_j[label_id] += col
                counts[label_id] += 1
    centers_i = np.empty(max_label, dtype=np.float64)
    centers_j = np.empty(max_label, dtype=np.float64)
    for label_id in range(1, max_label + 1):
        count = counts[label_id]
        if count == 0:
            centers_i[label_id - 1] = np.nan
            centers_j[label_id - 1] = np.nan
        else:
            centers_i[label_id - 1] = sums_i[label_id] / count
            centers_j[label_id - 1] = sums_j[label_id] / count
    return (centers_i, centers_j)

@njit(cache=True)
def _spot_center_lookup_numba(
    spot_table: np.ndarray,
    spot_center_i: np.ndarray,
    spot_center_j: np.ndarray,
    max_label: int,
) -> tuple[np.ndarray, np.ndarray]:
    center_i_by_label = np.empty(max_label + 1, dtype=np.float64)
    center_j_by_label = np.empty(max_label + 1, dtype=np.float64)
    for label_id in range(max_label + 1):
        center_i_by_label[label_id] = np.nan
        center_j_by_label[label_id] = np.nan
    rows, columns = spot_table.shape
    for row in range(rows):
        for col in range(columns):
            label_id = int(spot_table[row, col])
            if label_id <= 0 or label_id > max_label:
                continue
            center_i_by_label[label_id] = float(spot_center_i[row, col])
            center_j_by_label[label_id] = float(spot_center_j[row, col])
    return (center_i_by_label, center_j_by_label)

@njit(cache=True)
def _apply_circle_mask_numba(
    labels: np.ndarray,
    center_i_by_label: np.ndarray,
    center_j_by_label: np.ndarray,
    radius: float,
) -> np.ndarray:
    radius2 = (radius + 0.5) * (radius + 0.5)
    height, width = labels.shape
    max_label = len(center_i_by_label) - 1
    for row in range(height):
        for col in range(width):
            label_id = int(labels[row, col])
            if label_id <= 0 or label_id > max_label:
                labels[row, col] = 0
                continue
            center_i = center_i_by_label[label_id]
            center_j = center_j_by_label[label_id]
            if np.isnan(center_i) or np.isnan(center_j):
                labels[row, col] = 0
                continue
            delta_i = row - center_i
            delta_j = col - center_j
            if delta_i * delta_i + delta_j * delta_j > radius2:
                labels[row, col] = 0
    return labels

@njit(cache=True)
def _filter_labels_by_grid_numba(
    guide_labels: np.ndarray, label_center_grid_ids: np.ndarray, grid_labels: np.ndarray
) -> np.ndarray:
    filtered = np.zeros_like(guide_labels)
    guide_height, guide_width = guide_labels.shape
    grid_height, grid_width = grid_labels.shape
    for row in range(guide_height):
        for col in range(guide_width):
            guide_id = int(guide_labels[row, col])
            if guide_id <= 0 or guide_id >= len(label_center_grid_ids):
                continue
            if row >= grid_height or col >= grid_width:
                continue
            center_grid_id = int(label_center_grid_ids[guide_id])
            if center_grid_id > 0 and int(grid_labels[row, col]) == center_grid_id:
                filtered[row, col] = guide_id
    return filtered

@njit(cache=True)
def _mask_grid_labels_by_filtered_guides_numba(
    grid_labels: np.ndarray, filtered_guides: np.ndarray
) -> np.ndarray:
    labels = grid_labels.copy()
    height, width = labels.shape
    guide_height, guide_width = filtered_guides.shape
    for row in range(height):
        for col in range(width):
            if (
                row >= guide_height
                or col >= guide_width
                or filtered_guides[row, col] == 0
            ):
                labels[row, col] = 0
    return labels



class DiameterChoice(Enum):
    AUTOMATIC = "automatic"
    MANUAL = "manual"


@dataclass(frozen=True, slots=True, kw_only=True)
class GridShapeRequest:
    """Inputs needed to materialize one grid object shape strategy."""

    grid: GridDefinition
    guiding_labels: np.ndarray | None = None
    diameter_choice: DiameterChoice = DiameterChoice.MANUAL
    circle_diameter: int = 20
    filtered_guides: np.ndarray | None = None

    def labels(self, shape_choice: ShapeChoice) -> np.ndarray:
        """Materialize labels for the requested grid shape mode."""
        return shape_choice.labels(self)

    @property
    def required_guiding_labels(self) -> np.ndarray:
        if self.guiding_labels is None:
            raise ValueError("Grid shape strategy requires guiding labels.")
        return self.guiding_labels

    @property
    def required_filtered_guides(self) -> np.ndarray:
        if self.filtered_guides is None:
            raise ValueError("Grid shape strategy requires filtered guiding labels.")
        return self.filtered_guides

    def circle_radius(self) -> float:
        """Return manual or area-derived circle radius for grid object modes."""
        if self.diameter_choice is DiameterChoice.MANUAL:
            return self.circle_diameter / 2.0
        filtered_guides = self.required_filtered_guides
        areas = np.bincount(filtered_guides[filtered_guides != 0].flatten())
        if len(areas) > 0 and np.any(areas != 0):
            median_area = np.median(areas[areas != 0])
            return max(1, np.sqrt(median_area / np.pi))
        return self.circle_diameter / 2.0

    def rectangle_labels(self) -> np.ndarray:
        return self.grid.filled_labels()

    def forced_circle_labels(self) -> np.ndarray:
        return self.grid.forced_circle_labels(self.circle_diameter / 2.0)

    def natural_circle_labels(self) -> np.ndarray:
        guiding_labels = self.required_guiding_labels
        filtered_guides = self.required_filtered_guides
        labels = self.grid.filled_labels()
        labels[filtered_guides[0 : labels.shape[0], 0 : labels.shape[1]] == 0] = 0
        centers_i, centers_j = centers_of_labels(labels)
        nmissing = np.max(self.grid.spot_table) - len(centers_i)
        if nmissing > 0:
            centers_i = np.hstack((centers_i, [np.nan] * nmissing))
            centers_j = np.hstack((centers_j, [np.nan] * nmissing))
        spot_centers_i = centers_i[self.grid.spot_table - 1]
        spot_centers_j = centers_j[self.grid.spot_table - 1]
        return self.grid.circle_labels(
            center_i=spot_centers_i,
            center_j=spot_centers_j,
            radius=self.circle_radius(),
            guiding_labels=guiding_labels,
        )

    def natural_labels(self) -> np.ndarray:
        return self.grid.labels_from_filtered_guides(self.required_filtered_guides)


class ShapeChoice(Enum):
    requires_guides: bool
    _labels_fn: Callable[[GridShapeRequest], np.ndarray]

    def __new__(
        cls,
        value: str,
        requires_guides: bool,
        labels_fn: Callable[[GridShapeRequest], np.ndarray],
    ) -> ShapeChoice:
        member = object.__new__(cls)
        member._value_ = value
        member.requires_guides = requires_guides
        member._labels_fn = labels_fn
        return member

    RECTANGLE = ("rectangle_forced_location", False, GridShapeRequest.rectangle_labels)
    CIRCLE_FORCED = ("circle_forced_location", False, GridShapeRequest.forced_circle_labels)
    CIRCLE_NATURAL = ("circle_natural_location", True, GridShapeRequest.natural_circle_labels)
    NATURAL = ("natural_shape_and_location", True, GridShapeRequest.natural_labels)

    def labels(self, request: GridShapeRequest) -> np.ndarray:
        """Return dense labels for this grid shape mode."""
        return self._labels_fn(request)


@dataclass(slots=True, kw_only=True)
class GridRuntimeDefinitionRequest(SpatialGridSpacingFields):
    """Runtime grid geometry fields shared by grid-definition builders."""

    image_shape: tuple[int, int]
    grid: SpatialGrid | None
    grid_rows: int
    grid_columns: int
    x_origin: float
    y_origin: float
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS

    def spatial_grid(self) -> SpatialGrid:
        if self.grid is not None:
            return self.grid
        return SpatialGrid(
            name="grid",
            rows=self.grid_rows,
            columns=self.grid_columns,
            x_spacing=self.x_spacing,
            y_spacing=self.y_spacing,
            x_origin=self.x_origin,
            y_origin=self.y_origin,
            ordering=self.ordering,
            source_spatial_shape_yx=tuple((int(value) for value in self.image_shape)),
        )


@dataclass(slots=True, kw_only=True)
class GridDefinition(SpatialGridSpacingFields):
    """Executable grid geometry derived from OpenHCS spatial-grid artifacts."""

    rows: int
    columns: int
    x_location_of_lowest_x_spot: float
    y_location_of_lowest_y_spot: float
    x_locations: np.ndarray
    y_locations: np.ndarray
    spot_table: np.ndarray
    image_height: int
    image_width: int

    @classmethod
    def from_runtime(
        cls,
        *,
        image_shape: tuple[int, int],
        grid: SpatialGrid | None,
        grid_rows: int,
        grid_columns: int,
        x_spacing: float,
        y_spacing: float,
        x_origin: float,
        y_origin: float,
        ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
    ) -> GridDefinition:
        """Build executable grid geometry from a runtime grid or direct kwargs."""
        return cls.from_runtime_request(
            GridRuntimeDefinitionRequest(
                image_shape=image_shape,
                grid=grid,
                grid_rows=grid_rows,
                grid_columns=grid_columns,
                x_spacing=x_spacing,
                y_spacing=y_spacing,
                x_origin=x_origin,
                y_origin=y_origin,
                ordering=ordering,
            )
        )

    @classmethod
    def from_runtime_request(
        cls, request: GridRuntimeDefinitionRequest
    ) -> GridDefinition:
        """Build executable grid geometry from one runtime request record."""
        spatial_grid = request.spatial_grid()
        height, width = (
            spatial_grid.for_spatial_grid_from_runtime_request(request)
        )
        return cls(
            rows=spatial_grid.rows,
            columns=spatial_grid.columns,
            x_spacing=spatial_grid.column_axis.spacing,
            y_spacing=spatial_grid.row_axis.spacing,
            x_location_of_lowest_x_spot=spatial_grid.column_axis.origin,
            y_location_of_lowest_y_spot=spatial_grid.row_axis.origin,
            x_locations=np.asarray(spatial_grid.x_locations, dtype=np.float64),
            y_locations=np.asarray(spatial_grid.y_locations, dtype=np.float64),
            spot_table=np.asarray(spatial_grid.spot_table, dtype=np.int32),
            image_height=height,
            image_width=width,
            ordering=spatial_grid.ordering,
        )

    def filled_labels(self) -> np.ndarray:
        """Fill a labels matrix by labeling each rectangle in the grid."""
        i_min = int(self.y_location_of_lowest_y_spot - self.y_spacing / 2)
        j_min = int(self.x_location_of_lowest_x_spot - self.x_spacing / 2)
        return _fill_grid_numba(
            int(self.image_height),
            int(self.image_width),
            float(self.y_spacing),
            float(self.x_spacing),
            i_min,
            j_min,
            np.asarray(self.spot_table, dtype=np.int32),
        )

    def labels_for_shape(self, shape: tuple[int, int]) -> np.ndarray:
        """Return grid labels aligned to the requested output shape."""
        labels = self.filled_labels()
        if labels.shape == shape:
            return labels
        result = np.zeros(
            [max(labels.shape[i], shape[i]) for i in range(2)], dtype=np.int32
        )
        result[0 : labels.shape[0], 0 : labels.shape[1]] = labels
        return result

    def circle_labels(
        self,
        *,
        center_i: np.ndarray,
        center_j: np.ndarray,
        radius: float,
        guiding_labels: np.ndarray | None = None,
    ) -> np.ndarray:
        """Return labels constrained to circles centered on grid spot IDs."""
        labels = (
            self.labels_for_shape(guiding_labels.shape)
            if guiding_labels is not None
            else self.filled_labels()
        )
        center_i_by_label, center_j_by_label = _spot_center_lookup_numba(
            np.asarray(self.spot_table, dtype=np.int32),
            np.asarray(center_i, dtype=np.float64),
            np.asarray(center_j, dtype=np.float64),
            int(self.spot_table.max()),
        )
        return _apply_circle_mask_numba(
            np.asarray(labels, dtype=np.int32),
            center_i_by_label,
            center_j_by_label,
            float(radius),
        )

    def forced_circle_labels(self, radius: float) -> np.ndarray:
        """Return circular labels centered in each grid cell."""
        row_indices, col_indices = np.mgrid[0 : self.rows, 0 : self.columns]
        return self.circle_labels(
            center_i=(
                self.y_locations[row_indices, col_indices]
                if self.y_locations.ndim == 2
                else self.y_locations[row_indices]
            ),
            center_j=(
                self.x_locations[row_indices, col_indices]
                if self.x_locations.ndim == 2
                else self.x_locations[col_indices]
            ),
            radius=radius,
        )

    def boundary_masked_grid_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return grid labels masked at CP guide-acceptance cell boundaries."""
        masked_labels = labels.copy()
        y_border = int(np.ceil(self.y_spacing / 10))
        x_border = int(np.ceil(self.x_spacing / 10))
        if y_border > 0:
            ymask = labels[y_border:, :] != labels[:-y_border, :]
            masked_labels[y_border:, :][ymask] = 0
            masked_labels[:-y_border, :][ymask] = 0
        if x_border > 0:
            xmask = labels[:, x_border:] != labels[:, :-x_border]
            masked_labels[:, x_border:][xmask] = 0
            masked_labels[:, :-x_border][xmask] = 0
        return masked_labels

    def filtered_guides(self, guide_labels: np.ndarray) -> np.ndarray:
        """Return accepted guide-label pixels after CP grid-edge filtering."""
        grid_labels = self.filled_labels()
        masked_grid = self.boundary_masked_grid_labels(grid_labels)
        guide_array = np.asarray(guide_labels, dtype=np.int32)
        max_guide = int(np.max(guide_array))
        if max_guide == 0:
            center_grid_ids = np.zeros(1, dtype=np.int32)
        else:
            centers = np.zeros((2, max_guide + 1), dtype=np.float64)
            centers[0, 1:], centers[1, 1:] = _centers_of_labels_numba(
                guide_array, max_guide
            )
            bad_centers = (
                ~np.isfinite(centers[0, :])
                | ~np.isfinite(centers[1, :])
                | (centers[0, :] >= masked_grid.shape[0])
                | (centers[1, :] >= masked_grid.shape[1])
            )
            rounded = np.zeros_like(centers, dtype=int)
            valid = ~bad_centers
            rounded[:, valid] = np.round(centers[:, valid]).astype(int)
            center_grid_ids = np.asarray(
                masked_grid[rounded[0, :], rounded[1, :]], dtype=np.int32
            )
            center_grid_ids[bad_centers] = 0
        return _filter_labels_by_grid_numba(guide_array, center_grid_ids, grid_labels)

    def labels_from_filtered_guides(self, filtered_guides: np.ndarray) -> np.ndarray:
        """Return grid-object IDs masked by accepted guide-object pixels."""
        return _mask_grid_labels_by_filtered_guides_numba(
            self.labels_for_shape(filtered_guides.shape),
            np.asarray(filtered_guides, dtype=np.int32),
        )

    def labels_as_grid_ids(self, labels: np.ndarray) -> np.ndarray:
        """Project any positive grid-object mask onto authoritative grid IDs."""
        label_array = np.asarray(labels, dtype=np.int32)
        grid_labels = self.labels_for_shape(label_array.shape)
        return _mask_grid_labels_by_filtered_guides_numba(grid_labels, label_array)


@dataclass(frozen=True, slots=True)
class GridObjectStats(AnnotatedSliceObjectCountStatsMixin, MeasurementFeatureRecord):
    grid_rows: int
    grid_columns: int
    shape_type: str


def identify_objects_in_grid_runtime(
    *,
    image: RuntimeArrayData,
    grid_definition: GridRuntimeDefinitionRequest,
    shape_choice: ShapeChoice,
    diameter_choice: DiameterChoice,
    circle_diameter: int,
    guiding_labels: np.ndarray | None = None,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelPayload]:
    """Execute CellProfiler IdentifyObjectsInGrid semantics for runtime inputs."""
    grid = GridDefinition.from_runtime_request(grid_definition)
    filtered_guides = (
        None if guiding_labels is None else grid.filtered_guides(guiding_labels)
    )
    labels = GridShapeRequest(
        grid=grid,
        guiding_labels=guiding_labels,
        filtered_guides=filtered_guides,
        diameter_choice=diameter_choice,
        circle_diameter=circle_diameter,
    ).labels(shape_choice)
    if shape_choice is not ShapeChoice.NATURAL:
        labels = grid.labels_as_grid_ids(labels)
    object_count = grid.rows * grid.columns
    declared_object_extent = max(object_count, int(labels.max()) if labels.size else 0)
    stats = GridObjectStats(
        slice_index=0,
        object_count=object_count,
        grid_rows=grid.rows,
        grid_columns=grid.columns,
        shape_type=shape_choice.value,
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=GridObjectStats),
        SourceImageObjectLabelBuildRequest(
            image=image,
            labels=labels.astype(np.int32, copy=False),
            declared_object_count=declared_object_extent,
            declared_object_ids=tuple(range(1, declared_object_extent + 1)),
        ).payload(),
    )


@numpy(contract=Pure2DContract)
def draw_grid_overlay(
    image: np.ndarray,
    grid_rows: int = 8,
    grid_columns: int = 12,
    x_spacing: float = 50.0,
    y_spacing: float = 50.0,
    x_origin: float = 25.0,
    y_origin: float = 25.0,
    line_width: int = 1,
) -> np.ndarray:
    """Draw grid lines on an image plane."""
    result = image.copy().astype(np.float32)
    height, width = result.shape
    if result.max() > 1.0:
        result = result / result.max()
    line_left_x = int(x_origin - x_spacing / 2)
    line_top_y = int(y_origin - y_spacing / 2)
    for index in range(grid_columns + 1):
        x = int(line_left_x + index * x_spacing)
        if 0 <= x < width:
            y_start = max(0, line_top_y)
            y_end = min(height, int(line_top_y + grid_rows * y_spacing))
            for dx in range(-line_width // 2, line_width // 2 + 1):
                if 0 <= x + dx < width:
                    result[y_start:y_end, x + dx] = 1.0
    for index in range(grid_rows + 1):
        y = int(line_top_y + index * y_spacing)
        if 0 <= y < height:
            x_start = max(0, line_left_x)
            x_end = min(width, int(line_left_x + grid_columns * x_spacing))
            for dy in range(-line_width // 2, line_width // 2 + 1):
                if 0 <= y + dy < height:
                    result[y + dy, x_start:x_end] = 1.0
    return result
