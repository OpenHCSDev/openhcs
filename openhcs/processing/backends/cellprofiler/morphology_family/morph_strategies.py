from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum

from arraybridge.types import MemoryType
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import PresentObjectLabelIdsDomainDeclaration
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.payload.array_shapes import (
    trailing_spatial_factors,
    trailing_spatial_target_shape,
)

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin

import numpy as np
from scipy.ndimage import (
    binary_dilation,
    binary_erosion,
    distance_transform_edt,
    generate_binary_structure,
    maximum_filter,
    minimum_filter,
)
from skimage.morphology import remove_small_holes, skeletonize

from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_object_strategies import (
    SplitOrMergeIntensityMethod,
    SplitOrMergeMergeMethod,
    SplitOrMergeOperation,
    SplitOrMergeOutputObjectType,
    SplitOrMergeRequest,
    SplitOrMergeStats,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import (
    MORPH_CONVEX_HULL_OPERATION,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import positive_dense_label_count
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_label_filters_numba import (
    _expand_point_labels_defined_pixels_numba,
    _labels_are_points_numba,
    _shrink_to_point_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.numba_binary_morphology_kernels import (
    _binary_shrink_2d_numba,
    _binary_shrink_table_stack,
)
from openhcs.processing.backends.cellprofiler.shared._backend import BackendProviderInput
from openhcs.interop.cellprofiler.settings_binder import parse_cellprofiler_float
from openhcs.interop.cellprofiler.setting_names import required_setting_value


class CellProfilerExpandShrinkOperation(Enum):
    """Closed CellProfiler UI operation dialect for ExpandOrShrinkObjects."""

    SHRINK_TO_POINT = "Shrink objects to a point"
    EXPAND_UNTIL_TOUCHING = "Expand objects until touching"
    ADD_DIVIDING_LINES = "Add partial dividing lines between objects"
    SHRINK_DEFINED_PIXELS = "Shrink objects by a specified number of pixels"
    SHRINK_BY_MEASUREMENT = "Shrink objects by a previous measurement"
    EXPAND_DEFINED_PIXELS = "Expand objects by a specified number of pixels"
    EXPAND_BY_MEASUREMENT = "Expand objects by a previous measurement"
    SKELETONIZE = "Skeletonize each object"
    DESPUR = "Remove spurs"


class ExpandShrinkMode(Enum):
    """Runtime mode literals consumed by ExpandOrShrinkObjects execution."""

    cellprofiler_operations: tuple[CellProfilerExpandShrinkOperation, ...]

    def __new__(
        cls,
        value: str,
        *cellprofiler_operations: CellProfilerExpandShrinkOperation,
    ) -> ExpandShrinkMode:
        member = object.__new__(cls)
        member._value_ = value
        member.cellprofiler_operations = cellprofiler_operations
        return member

    EXPAND_DEFINED_PIXELS = (
        "expand_defined_pixels",
        CellProfilerExpandShrinkOperation.EXPAND_DEFINED_PIXELS,
        CellProfilerExpandShrinkOperation.EXPAND_BY_MEASUREMENT,
    )
    EXPAND_INFINITE = (
        "expand_infinite",
        CellProfilerExpandShrinkOperation.EXPAND_UNTIL_TOUCHING,
    )
    SHRINK_DEFINED_PIXELS = (
        "shrink_defined_pixels",
        CellProfilerExpandShrinkOperation.SHRINK_DEFINED_PIXELS,
        CellProfilerExpandShrinkOperation.SHRINK_BY_MEASUREMENT,
    )
    SHRINK_TO_POINT = (
        "shrink_to_point",
        CellProfilerExpandShrinkOperation.SHRINK_TO_POINT,
    )
    ADD_DIVIDING_LINES = (
        "add_dividing_lines",
        CellProfilerExpandShrinkOperation.ADD_DIVIDING_LINES,
    )
    DESPUR = ("despur", CellProfilerExpandShrinkOperation.DESPUR)
    SKELETONIZE = ("skeletonize", CellProfilerExpandShrinkOperation.SKELETONIZE)

    @classmethod
    def for_cellprofiler_operation(
        cls, operation: CellProfilerExpandShrinkOperation | str
    ) -> ExpandShrinkMode:
        """Return the runtime mode declared for one CellProfiler operation."""
        resolved = coerce_cellprofiler_enum(
            CellProfilerExpandShrinkOperation, operation
        )
        matches = tuple(
            mode for mode in cls if resolved in mode.cellprofiler_operations
        )
        if len(matches) != 1:
            raise ValueError(
                f"Expected exactly one ExpandOrShrinkObjects mode for operation {resolved.value!r}; found {len(matches)}."
            )
        return matches[0]

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        """Return transformed labels for this operation mode."""
        if self is ExpandShrinkMode.EXPAND_DEFINED_PIXELS:
            return _expand_defined_pixels(labels, iterations)
        if self is ExpandShrinkMode.EXPAND_INFINITE:
            return _expand_until_touching(labels)
        if self is ExpandShrinkMode.SHRINK_DEFINED_PIXELS:
            return _shrink_defined_pixels(labels, iterations, fill_holes)
        if self is ExpandShrinkMode.SHRINK_TO_POINT:
            return _shrink_to_point(labels, fill_holes)
        if self is ExpandShrinkMode.ADD_DIVIDING_LINES:
            return _add_dividing_lines(labels)
        if self is ExpandShrinkMode.DESPUR:
            return _despur(labels, iterations)
        return _skeletonize_labels(labels)


class ResizeObjectsMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler ResizeObjects size policy."""

    DIMENSIONS = ("dimensions", "to_size", "manual")
    FACTOR = ("factor", "by_factor")

    def __new__(cls, value: str, *cellprofiler_literals: str):
        member = object.__new__(cls)
        member._value_ = value
        member.cellprofiler_literals = cellprofiler_literals
        return member

    def changes_stack_depth(self, module, owner_cls):
        if self is ResizeObjectsMethod.DIMENSIONS:
            return True
        return parse_cellprofiler_float(required_setting_value(module, owner_cls.factor_z_setting)) != 1.0


class FillMode(Enum):
    HOLES = "holes"
    CONVEX_HULL = MORPH_CONVEX_HULL_OPERATION

    def fill(self, request: FillObjectsRequest) -> np.ndarray:
        """Return labels transformed by this fill mode."""
        filled_labels = np.zeros_like(request.label_array)
        region_props = (
            LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
                request.label_array
            )
        )
        if self is FillMode.HOLES:
            max_hole_area = np.pi * (request.diameter / 2.0) ** 2
            for label_id in region_props.label:
                label_int = int(label_id)
                obj_mask = request.label_array == label_int
                filled_mask = remove_small_holes(
                    obj_mask, area_threshold=int(max_hole_area), connectivity=1
                )
                filled_labels[filled_mask] = label_int
            return filled_labels
        morphology = MorphologyBackendStrategy.for_memory_type(
            MemoryType.NUMPY,
            backend_provider=request.morphology_backend_provider,
        )
        for index, label_id in enumerate(region_props.label):
            label_int = int(label_id)
            obj_mask = request.label_array == label_int
            minr = int(region_props.bbox_min_y[index])
            minc = int(region_props.bbox_min_x[index])
            maxr = int(region_props.bbox_max_y[index])
            maxc = int(region_props.bbox_max_x[index])
            obj_crop = obj_mask[minr:maxr, minc:maxc]
            if obj_crop.sum() > 2:
                hull = morphology.convex_hull_image(obj_crop)
                filled_labels[minr:maxr, minc:maxc][hull] = label_int
            else:
                filled_labels[obj_mask] = label_int
        return filled_labels


@dataclass(frozen=True, kw_only=True)
class FillObjectsRequest:
    """Complete request for one FillObjects mode implementation."""

    image: np.ndarray
    diameter: float
    label_array: np.ndarray
    morphology_backend_provider: BackendProviderInput


def resize_objects_request_zoom_factors(
    labels: np.ndarray,
    *,
    method: ResizeObjectsMethod,
    factor_x: float,
    factor_y: float,
    factor_z: float,
    width: int,
    height: int,
    planes: int,
) -> tuple[float, ...]:
    """Return nearest-neighbor zoom factors for a ResizeObjects runtime request."""
    if method == ResizeObjectsMethod.DIMENSIONS:
        target_shape = resize_objects_target_shape(
            labels.shape, planes=planes, height=height, width=width
        )
        return tuple(np.divide(np.multiply(1.0, target_shape), labels.shape))
    return resize_objects_zoom_factors(
        labels.ndim,
        factor_z=factor_z,
        factor_y=factor_y,
        factor_x=factor_x,
    )


def _apply_label_planes(
    labels: np.ndarray, operation: Callable[[np.ndarray], np.ndarray]
) -> np.ndarray:
    output = np.empty_like(labels, dtype=np.int32)
    label_planes = labels.reshape((-1, *labels.shape[-2:]))
    output_planes = output.reshape((-1, *output.shape[-2:]))
    for plane_index in range(label_planes.shape[0]):
        output_planes[plane_index] = operation(label_planes[plane_index])
    return output


def _expand_defined_pixels(labels: np.ndarray, iterations: int) -> np.ndarray:
    """Expand labeled objects by a defined number of pixels."""
    if iterations <= 0:
        return labels.copy()
    labels_int = labels.astype(np.int32, copy=False)
    if labels_int.ndim > 2:
        return _apply_label_planes(
            labels_int, lambda plane: _expand_defined_pixels(plane, iterations)
        )
    if _labels_are_points_numba(np.ascontiguousarray(labels_int)):
        return _expand_point_labels_defined_pixels_numba(
            np.ascontiguousarray(labels_int), int(iterations)
        )
    result = labels_int.copy()
    background = labels_int == 0
    distances, indices = distance_transform_edt(background, return_indices=True)
    expand_mask = background & (distances <= iterations)
    result[expand_mask] = labels_int[
        indices[0][expand_mask], indices[1][expand_mask]
    ]
    return result


def _shrink_to_point(labels: np.ndarray, fill: bool) -> np.ndarray:
    """Shrink each labeled object to a single point at its centroid."""
    labels_int = labels.astype(np.int32, copy=False)
    if labels_int.ndim > 2:
        return _apply_label_planes(
            labels_int, lambda plane: _shrink_to_point(plane, fill)
        )
    if labels_int.size == 0 or int(labels_int.max()) <= 0:
        return np.zeros_like(labels_int)
    return _shrink_to_point_numba(np.ascontiguousarray(labels_int))


def _expand_until_touching(labels: np.ndarray) -> np.ndarray:
    """Expand labeled objects until they touch."""
    if labels.ndim > 2:
        return _apply_label_planes(labels, _expand_until_touching)
    if labels.max() == 0:
        return labels.copy()
    mask = labels > 0
    _distances, indices = distance_transform_edt(~mask, return_indices=True)
    return labels[indices[0], indices[1]]


def _shrink_defined_pixels(
    labels: np.ndarray, iterations: int, fill: bool
) -> np.ndarray:
    """Topology-preservingly shrink labels by a defined iteration count."""
    if iterations <= 0:
        return labels.copy()
    original = labels.astype(np.int32, copy=False)
    if original.ndim > 2:
        return _apply_label_planes(
            original, lambda plane: _shrink_defined_pixels(plane, iterations, fill)
        )
    working = _cellprofiler_fill_labeled_holes_2d(original) if fill else original
    shrunken = _binary_shrink_2d_numba(
        np.ascontiguousarray(working),
        _binary_shrink_table_stack(),
        int(iterations),
    )
    return shrunken.astype(np.int32, copy=False)


def _add_dividing_lines(labels: np.ndarray) -> np.ndarray:
    """Add 1-pixel dividing lines between touching objects."""
    if labels.ndim > 2:
        return _apply_label_planes(labels, _add_dividing_lines)
    if labels.max() == 0:
        return labels.copy()
    result = labels.copy()
    max_filt = maximum_filter(labels, size=3)
    min_filt = minimum_filter(labels, size=3)
    boundary = (max_filt != min_filt) & (min_filt > 0)
    result[boundary] = 0
    return result


def _despur(labels: np.ndarray, iterations: int) -> np.ndarray:
    """Remove spurs from labeled objects."""
    if iterations <= 0:
        return labels.copy()
    if labels.ndim > 2:
        return _apply_label_planes(labels, lambda plane: _despur(plane, iterations))
    result = np.zeros_like(labels)
    struct = generate_binary_structure(2, 1)
    for label_id in range(1, labels.max() + 1):
        obj_mask = labels == label_id
        opened = binary_erosion(obj_mask, structure=struct, iterations=iterations)
        opened = binary_dilation(opened, structure=struct, iterations=iterations)
        result[opened] = label_id
    return result


def _skeletonize_labels(labels: np.ndarray) -> np.ndarray:
    """Reduce labeled objects to their skeletons."""
    if labels.ndim > 2:
        return _apply_label_planes(labels, _skeletonize_labels)
    result = np.zeros_like(labels)
    for label_id in range(1, labels.max() + 1):
        obj_mask = labels == label_id
        skeleton = skeletonize(obj_mask)
        result[skeleton] = label_id
    return result


def _execute_split_or_merge_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    *,
    operation: SplitOrMergeOperation,
    merge_method: SplitOrMergeMergeMethod,
    output_object_type: SplitOrMergeOutputObjectType,
    distance_threshold: int,
    use_guide_image: bool,
    minimum_intensity_fraction: float,
    intensity_method: SplitOrMergeIntensityMethod,
    morphology_backend_provider: BackendProviderInput,
    parent_array: np.ndarray | None = None,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Execute one exact SplitOrMergeObjects public ABI."""
    labels_array = object_label_dense_array(labels, dtype=np.int32)
    request = SplitOrMergeRequest(
        image=image,
        labels=labels_array,
        operation=operation,
        merge_method=merge_method,
        output_object_type=output_object_type,
        distance_threshold=distance_threshold,
        use_guide_image=use_guide_image,
        minimum_intensity_fraction=minimum_intensity_fraction,
        intensity_method=intensity_method,
        parent_labels=parent_array,
        morphology_backend_provider=morphology_backend_provider,
    )
    output_labels = request.operation.execute(request)
    stats = SplitOrMergeStats(
        slice_index=0,
        input_object_count=int(request.input_object_count),
        output_object_count=int(positive_dense_label_count(output_labels)),
        operation=request.operation.value,
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=SplitOrMergeStats),
        object_label_value_with_dense_labels(
            labels,
            output_labels.astype(np.int32, copy=False),
            domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
        ),
    )


def resize_objects_target_shape(
    shape: tuple[int, ...], *, planes: int, height: int, width: int
) -> tuple[int, ...]:
    spatial_shape = (planes, height, width) if len(shape) >= 3 else (height, width)
    return trailing_spatial_target_shape(shape, spatial_shape)


def resize_objects_zoom_factors(
    ndim: int, *, factor_z: float, factor_y: float, factor_x: float
) -> tuple[float, ...]:
    spatial_factors = (
        (factor_z, factor_y, factor_x) if ndim >= 3 else (factor_y, factor_x)
    )
    return trailing_spatial_factors(ndim, spatial_factors)
