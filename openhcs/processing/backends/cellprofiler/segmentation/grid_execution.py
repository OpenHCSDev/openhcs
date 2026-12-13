from __future__ import annotations

import re
from enum import Enum

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_spatial_grid import SpatialGrid
from arraypipe.measurements.spatial_grid_schema import (
    SpatialGridOrdering,
    SpatialGridOrigin,
)
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import special_inputs
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.segmentation.grid_shapes import (
    DiameterChoice,
    GridRuntimeDefinitionRequest,
    GridShapeStrategy,
    IdentifyObjectsInGridRequest,
    ShapeChoice,
)
from openhcs.processing.backends.cellprofiler.segmentation.grid_spatial_definitions import (
    GridSpotReference,
    SpatialGridAutomaticDefinition,
    SpatialGridManualDefinition,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation


class DefineGridCycleScope(str, Enum):
    """Closed DefineGrid execution scopes from CellProfiler."""

    EACH_CYCLE = "each_cycle"
    ONCE = "once"

    @classmethod
    def from_setting(
        cls, value: object, *, default: DefineGridCycleScope = EACH_CYCLE
    ) -> DefineGridCycleScope:
        if value is None:
            return default
        if isinstance(value, cls):
            return value
        if isinstance(value, Enum):
            value = value.value
        normalized = re.sub("[^a-z0-9]+", "_", str(value).strip().lower()).strip("_")
        if normalized == "each":
            return cls.EACH_CYCLE
        return cls(normalized)


@numpy(contract=Pure2DContract)
def define_grid_manual(
    image: np.ndarray,
    grid_rows: int = 8,
    grid_columns: int = 12,
    first_spot_x: int = 100,
    first_spot_y: int = 100,
    first_spot_row: int = 1,
    first_spot_col: int = 1,
    second_spot_x: int = 200,
    second_spot_y: int = 200,
    second_spot_row: int = 8,
    second_spot_col: int = 12,
    origin: SpatialGridOrigin = SpatialGridOrigin.TOP_LEFT,
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
    cycle_scope: DefineGridCycleScope = DefineGridCycleScope.EACH_CYCLE,
) -> tuple[np.ndarray, SpatialGrid]:
    """Define a CellProfiler grid manually from two spot references.

    Args:
        first_spot_x: Horizontal pixel coordinate of the first reference spot.
        first_spot_y: Vertical pixel coordinate of the first reference spot.
        second_spot_x: Horizontal pixel coordinate of the second reference spot.
        second_spot_y: Vertical pixel coordinate of the second reference spot.
    """
    if not isinstance(cycle_scope, DefineGridCycleScope):
        raise TypeError(
            "define_grid_manual cycle_scope must be DefineGridCycleScope, "
            f"got {type(cycle_scope).__name__}."
        )
    grid = SpatialGridManualDefinition(
        rows=grid_rows,
        columns=grid_columns,
        first_spot=GridSpotReference.at(
            first_spot_x,
            first_spot_y,
            first_spot_row,
            first_spot_col,
        ),
        second_spot=GridSpotReference.at(
            second_spot_x,
            second_spot_y,
            second_spot_row,
            second_spot_col,
        ),
        origin=origin,
        ordering=ordering,
        image_shape_yx=tuple((int(value) for value in image.shape[-2:])),
    ).spatial_grid()
    return (image, grid)


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def define_grid_automatic(
    image: np.ndarray,
    labels: ObjectLabelValue,
    grid_rows: int = 8,
    grid_columns: int = 12,
    origin: SpatialGridOrigin = SpatialGridOrigin.TOP_LEFT,
    ordering: SpatialGridOrdering = SpatialGridOrdering.BY_ROWS,
    cycle_scope: DefineGridCycleScope = DefineGridCycleScope.EACH_CYCLE,
) -> tuple[np.ndarray, SpatialGrid]:
    """Define a CellProfiler grid from object-label centroid extrema.

    Args:
        labels: Object-label plane whose centroid extrema establish the grid;
            at least two labeled objects are required.
    """
    if not isinstance(cycle_scope, DefineGridCycleScope):
        raise TypeError(
            "define_grid_automatic cycle_scope must be DefineGridCycleScope, "
            f"got {type(cycle_scope).__name__}."
        )
    grid = SpatialGridAutomaticDefinition(
        rows=grid_rows,
        columns=grid_columns,
        labels=object_label_dense_array(labels, dtype=np.int32),
        origin=origin,
        ordering=ordering,
        image_shape_yx=tuple((int(value) for value in image.shape[-2:])),
    ).spatial_grid()
    return (image, grid)


@numpy(contract=Pure2DContract)
@special_inputs("topology_inputs")
def identify_objects_in_grid(
    image: ImagePayload,
    topology_inputs: tuple[SpatialGrid | ObjectLabelValue, ...],
    grid_rows: int = 8,
    grid_columns: int = 12,
    x_spacing: float = 100.0,
    y_spacing: float = 100.0,
    x_origin: float = 50.0,
    y_origin: float = 50.0,
    shape_choice: ShapeChoice = ShapeChoice.RECTANGLE,
    diameter_choice: DiameterChoice = DiameterChoice.MANUAL,
    circle_diameter: int = 20,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelPayload]:
    """Identify objects within each section of a grid pattern.

    Args:
        topology_inputs: The authoritative ``SpatialGrid`` followed, for natural
            shapes only, by the guiding object-label value.
        grid_rows: Compatibility row-count fallback; the supplied ``SpatialGrid``
            takes precedence.
        grid_columns: Compatibility column-count fallback; the supplied
            ``SpatialGrid`` takes precedence.
        x_spacing: Compatibility horizontal spot spacing in pixels; the supplied
            ``SpatialGrid`` takes precedence.
        y_spacing: Compatibility vertical spot spacing in pixels; the supplied
            ``SpatialGrid`` takes precedence.
        x_origin: Compatibility horizontal center coordinate of the first spot;
            the supplied ``SpatialGrid`` takes precedence.
        y_origin: Compatibility vertical center coordinate of the first spot;
            the supplied ``SpatialGrid`` takes precedence.
    """
    shape_strategy = GridShapeStrategy.for_enum_member(shape_choice)
    expected_input_count = 2 if shape_strategy.requires_guides else 1
    if len(topology_inputs) != expected_input_count:
        required_inputs = (
            "a spatial grid and one guiding object-label value"
            if shape_strategy.requires_guides
            else "a spatial grid"
        )
        raise ValueError(
            f"IdentifyObjectsInGrid shape {shape_choice!r} requires exactly "
            f"{expected_input_count} topology input(s): {required_inputs}; got "
            f"{len(topology_inputs)}."
        )
    grid = topology_inputs[0]
    if not isinstance(grid, SpatialGrid):
        raise TypeError(
            "IdentifyObjectsInGrid topology input 0 must be SpatialGrid, "
            f"got {type(grid).__name__}."
        )
    guiding_labels = (
        object_label_dense_array(topology_inputs[1], dtype=np.int32)
        if shape_strategy.requires_guides
        else None
    )
    return IdentifyObjectsInGridRequest.from_runtime(
        image=image,
        grid_definition=GridRuntimeDefinitionRequest.from_options(
            image_shape=image.shape,
            grid=grid,
            grid_rows=grid_rows,
            grid_columns=grid_columns,
            x_spacing=x_spacing,
            y_spacing=y_spacing,
            x_origin=x_origin,
            y_origin=y_origin,
        ),
        shape_choice=shape_choice,
        diameter_choice=diameter_choice,
        circle_diameter=circle_diameter,
        guiding_labels=guiding_labels,
    ).execute()


class GridKernelPreparation(
    CellProfilerCallableKernelPreparation, metaclass=AutoRegisterMeta
):
    """Own persistent grid-definition and grid-object kernel readiness."""

    def execute(self) -> None:
        """Compile grid-label kernels before timed execution."""
        image = np.zeros((64, 64), dtype=np.float32)
        grid = SpatialGrid(
            name="Grid",
            rows=4,
            columns=4,
            x_spacing=16.0,
            y_spacing=16.0,
            x_origin=8.0,
            y_origin=8.0,
        )
        guide_labels = np.zeros((64, 64), dtype=np.int32)
        guide_labels[8:18, 8:18] = 1
        guide_labels[24:34, 24:34] = 2
        guide_payload = SourceImageObjectLabelBuildRequest(
            image=image,
            labels=guide_labels,
            declared_object_count=2,
            declared_object_ids=(1, 2),
        ).payload()
        for writable in (True, False):
            guide_labels.setflags(write=writable)
            define_grid_automatic.__wrapped__(image, labels=guide_payload)
            for shape_choice in ShapeChoice:
                strategy = GridShapeStrategy.for_enum_member(shape_choice)
                topology_inputs = (
                    (grid, guide_payload) if strategy.requires_guides else (grid,)
                )
                identify_objects_in_grid.__wrapped__(
                    image,
                    topology_inputs=topology_inputs,
                    shape_choice=shape_choice,
                )


def prepare_grid_kernels() -> None:
    """Prepare the kernels through their declared registry obligation."""
    GridKernelPreparation().prepare()


define_grid_automatic.__arraypipe_prepare__ = prepare_grid_kernels


identify_objects_in_grid.__arraypipe_prepare__ = prepare_grid_kernels
