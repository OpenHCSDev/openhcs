"""Grid geometric definitions, Numba kernels, and grid shape strategies."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.measurements.spatial_grid_schema import (
    SpatialGridOrdering,
    SpatialGridSpacingFields,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelPayload
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.registry import KeyedAutoRegistry
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared.field_mixins import AnnotatedSliceObjectCountStatsMixin
from openhcs.processing.backends.cellprofiler.segmentation.grid_numba_kernels import (
    _apply_circle_mask_numba,
    _centers_of_labels_numba,
    _fill_grid_numba,
    _filter_labels_by_grid_numba,
    _mask_grid_labels_by_filtered_guides_numba,
    _spot_center_lookup_numba,
    centers_of_labels,
)


class ShapeChoice(Enum):
    RECTANGLE = "rectangle_forced_location"
    CIRCLE_FORCED = "circle_forced_location"
    CIRCLE_NATURAL = "circle_natural_location"
    NATURAL = "natural_shape_and_location"


class DiameterChoice(Enum):
    AUTOMATIC = "automatic"
    MANUAL = "manual"


@dataclass(slots=True, kw_only=True)
class GridRuntimeDefinitionRequest(SpatialGridSpacingFields):
    """Runtime grid geometry fields shared by grid-definition builders."""

    image_shape: tuple[int, int]
    grid: SpatialGrid | None
    grid_rows: int
    grid_columns: int
    x_origin: float
    y_origin: float

    @classmethod
    def from_options(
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
    ) -> GridRuntimeDefinitionRequest:
        """Build a runtime grid-definition request from explicit spacing and origin."""
        return cls(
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
            GridRuntimeDefinitionRequest.from_options(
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

    def guide_filter(self, guide_labels: np.ndarray) -> GridGuideFilter:
        """Bind CP guide-edge filtering operations to one guide-label plane."""
        return GridGuideFilter(grid=self, guide_labels=guide_labels)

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
class GridGuideFilter:
    """Grid-edge guide-label filtering bound to one guide-label plane."""

    grid: GridDefinition
    guide_labels: np.ndarray

    def center_grid_ids(
        self, *, grid_labels: np.ndarray | None = None
    ) -> np.ndarray:
        """Map each guide label ID to the grid object ID containing its center."""
        labels = self.grid.filled_labels() if grid_labels is None else grid_labels
        return self._grid_ids_for_labels(
            grid_labels=self.grid.boundary_masked_grid_labels(labels)
        )

    def _grid_ids_for_labels(self, *, grid_labels: np.ndarray) -> np.ndarray:
        """Map each guide label center into the supplied grid-label plane."""
        labels = grid_labels
        max_guide = int(np.max(self.guide_labels))
        label_center_grid_ids = np.zeros(max_guide + 1, dtype=np.int32)
        if max_guide == 0:
            return label_center_grid_ids
        centers = np.zeros((2, max_guide + 1), dtype=np.float64)
        centers_i, centers_j = _centers_of_labels_numba(
            np.asarray(self.guide_labels, dtype=np.int32), max_guide
        )
        centers[0, 1:] = centers_i
        centers[1, 1:] = centers_j
        bad_centers = (
            ~np.isfinite(centers[0, :])
            | ~np.isfinite(centers[1, :])
            | (centers[0, :] >= labels.shape[0])
            | (centers[1, :] >= labels.shape[1])
        )
        rounded_centers = np.zeros_like(centers, dtype=int)
        valid_centers = ~bad_centers
        rounded_centers[:, valid_centers] = np.round(centers[:, valid_centers]).astype(
            int
        )
        label_center_grid_ids = labels[rounded_centers[0, :], rounded_centers[1, :]]
        label_center_grid_ids[bad_centers] = 0
        return np.asarray(label_center_grid_ids, dtype=np.int32)

    def filtered_guides(self) -> np.ndarray:
        """Return accepted guide-label pixels after CP grid-edge filtering."""
        grid_labels = self.grid.filled_labels()
        return _filter_labels_by_grid_numba(
            np.asarray(self.guide_labels, dtype=np.int32),
            self.center_grid_ids(grid_labels=grid_labels),
            grid_labels,
        )


@dataclass(frozen=True, slots=True)
class GridObjectStats(AnnotatedSliceObjectCountStatsMixin, MeasurementFeatureRecord):
    grid_rows: int
    grid_columns: int
    shape_type: str


@dataclass(frozen=True, slots=True, kw_only=True)
class GridShapeContext(KeyedAutoRegistry, registry_key="registry_key"):
    """Shared grid-shape execution state carried through nominal requests."""

    grid: GridDefinition
    guiding_labels: np.ndarray | None = None
    diameter_choice: DiameterChoice = DiameterChoice.MANUAL
    circle_diameter: int = 20

    @classmethod
    def registered_context_types(cls) -> tuple[type[GridShapeContext], ...]:
        return tuple(cls.__registry__.values())


@dataclass(frozen=True, slots=True, kw_only=True)
class GridShapeRequest(GridShapeContext):
    """Inputs needed to materialize one grid object shape strategy."""

    registry_key = "shape_request"
    filtered_guides: np.ndarray | None = None

    def labels(self, shape_choice: ShapeChoice) -> np.ndarray:
        """Materialize labels through the registered strategy family."""
        strategy = GridShapeStrategy.for_enum_member(shape_choice)
        return strategy.labels(self)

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


@dataclass(frozen=True, slots=True, kw_only=True)
class IdentifyObjectsInGridRequest(GridShapeContext):
    """Executable request for CellProfiler IdentifyObjectsInGrid semantics."""

    registry_key = "identify_objects"
    image: RuntimeArrayData
    shape_choice: ShapeChoice

    @classmethod
    def from_runtime(
        cls,
        *,
        image: RuntimeArrayData,
        grid_definition: GridRuntimeDefinitionRequest,
        shape_choice: ShapeChoice,
        diameter_choice: DiameterChoice,
        circle_diameter: int,
        guiding_labels: np.ndarray | None = None,
    ) -> IdentifyObjectsInGridRequest:
        """Bind CP/runtime inputs into one nominal executable request."""
        return cls(
            image=image,
            grid=GridDefinition.from_runtime_request(grid_definition),
            shape_choice=shape_choice,
            diameter_choice=diameter_choice,
            circle_diameter=circle_diameter,
            guiding_labels=guiding_labels,
        )

    @property
    def object_count(self) -> int:
        return self.grid.rows * self.grid.columns

    @property
    def filtered_guides(self) -> np.ndarray | None:
        if self.guiding_labels is None:
            return None
        return self.grid.guide_filter(self.guiding_labels).filtered_guides()

    def stats(self) -> GridObjectStats:
        return GridObjectStats(
            slice_index=0,
            object_count=self.object_count,
            grid_rows=self.grid.rows,
            grid_columns=self.grid.columns,
            shape_type=self.shape_choice.value,
        )

    def execute(
        self,
    ) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelPayload]:
        labels = GridShapeRequest(
            grid=self.grid,
            guiding_labels=self.guiding_labels,
            filtered_guides=self.filtered_guides,
            diameter_choice=self.diameter_choice,
            circle_diameter=self.circle_diameter,
        ).labels(self.shape_choice)
        if self.shape_choice is not ShapeChoice.NATURAL:
            labels = self.grid.labels_as_grid_ids(labels)
        declared_object_extent = max(
            self.object_count, int(labels.max()) if labels.size else 0
        )
        return (
            self.image,
            DataclassMeasurementColumnarRows(
                (self.stats(),),
                row_type=GridObjectStats,
            ),
            SourceImageObjectLabelBuildRequest(
                image=self.image,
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


class GridShapeStrategy(
    EnumKeyedStrategyMixin[ShapeChoice],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal strategy for materializing grid object labels."""

    __enum_member_attr__ = "shape_choice"
    shape_choice: ClassVar[ShapeChoice | None] = None
    requires_guides: ClassVar[bool] = False

    @abstractmethod
    def labels(self, request: GridShapeRequest) -> np.ndarray:
        """Return dense labels for one grid shape mode."""


class RectangleGridShapeStrategy(GridShapeStrategy):
    """Fill each grid rectangle with its object label."""

    shape_choice = ShapeChoice.RECTANGLE

    def labels(self, request: GridShapeRequest) -> np.ndarray:
        return request.grid.filled_labels()


class ForcedCircleGridShapeStrategy(GridShapeStrategy):
    """Draw fixed-diameter circles at grid centers."""

    shape_choice = ShapeChoice.CIRCLE_FORCED

    def labels(self, request: GridShapeRequest) -> np.ndarray:
        return request.grid.forced_circle_labels(request.circle_diameter / 2.0)


class NaturalCircleGridShapeStrategy(GridShapeStrategy):
    """Draw automatic circles using accepted guide objects for centers/area."""

    shape_choice = ShapeChoice.CIRCLE_NATURAL
    requires_guides = True

    def labels(self, request: GridShapeRequest) -> np.ndarray:
        guiding_labels = request.required_guiding_labels
        filtered_guides = request.required_filtered_guides
        labels = request.grid.filled_labels()
        labels[filtered_guides[0 : labels.shape[0], 0 : labels.shape[1]] == 0] = 0
        centers_i, centers_j = centers_of_labels(labels)
        nmissing = np.max(request.grid.spot_table) - len(centers_i)
        if nmissing > 0:
            centers_i = np.hstack((centers_i, [np.nan] * nmissing))
            centers_j = np.hstack((centers_j, [np.nan] * nmissing))
        spot_centers_i = centers_i[request.grid.spot_table - 1]
        spot_centers_j = centers_j[request.grid.spot_table - 1]
        return request.grid.circle_labels(
            center_i=spot_centers_i,
            center_j=spot_centers_j,
            radius=request.circle_radius(),
            guiding_labels=guiding_labels,
        )


class NaturalGridShapeStrategy(GridShapeStrategy):
    """Preserve accepted guide-object shapes and relabel by center grid cell."""

    shape_choice = ShapeChoice.NATURAL
    requires_guides = True

    def labels(self, request: GridShapeRequest) -> np.ndarray:
        return request.grid.labels_from_filtered_guides(
            request.required_filtered_guides
        )
