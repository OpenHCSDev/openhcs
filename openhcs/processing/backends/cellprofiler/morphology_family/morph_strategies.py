from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum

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
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from metaclass_registry.strategies import EnumKeyedStrategyMixin, enum_key_from_class

from openhcs.domains.microscopy.geometry import SpatialExtentYXFields
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_object_strategies import (
    SplitOrMergeIntensityMethod,
    SplitOrMergeMergeMethod,
    SplitOrMergeOperation,
    SplitOrMergeOperationStrategy,
    SplitOrMergeOutputObjectType,
    SplitOrMergeRequest,
    SplitOrMergeStats,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import MORPH_CONVEX_HULL_OPERATION
from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import positive_dense_label_count
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_label_filters_numba import (
    _expand_point_labels_defined_pixels_numba,
    _labels_are_points_numba,
    _shrink_to_point_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.numba_kernel_primitives import (
    _binary_shrink_2d_numba,
    _binary_shrink_table_stack,
)
from openhcs.processing.backends.cellprofiler.shared._backend import BackendProviderInput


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

    EXPAND_DEFINED_PIXELS = "expand_defined_pixels"
    EXPAND_INFINITE = "expand_infinite"
    SHRINK_DEFINED_PIXELS = "shrink_defined_pixels"
    SHRINK_TO_POINT = "shrink_to_point"
    ADD_DIVIDING_LINES = "add_dividing_lines"
    DESPUR = "despur"
    SKELETONIZE = "skeletonize"


class ResizeObjectsMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler ResizeObjects size policy."""

    DIMENSIONS = ("dimensions", "to_size", "manual")
    FACTOR = ("factor", "by_factor")

    def __new__(cls, value: str, *cellprofiler_literals: str):
        member = object.__new__(cls)
        member._value_ = value
        member.cellprofiler_literals = cellprofiler_literals
        return member


class FillMode(Enum):
    HOLES = "holes"
    CONVEX_HULL = MORPH_CONVEX_HULL_OPERATION


@dataclass(frozen=True)
class FillObjectsRequest:
    """Complete request for one FillObjects mode implementation."""

    image: np.ndarray
    label_array: np.ndarray
    diameter: float
    morphology_backend_provider: BackendProviderInput


class FillObjectsModeStrategy(
    EnumKeyedStrategyMixin[FillMode], ABC, metaclass=AutoRegisterMeta
):
    """Nominal implementation for one FillObjects mode."""

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(enable_cache=False),
        key_attribute="strategy_label",
        key_extractor=enum_key_from_class,
        skip_if_no_key=True,
        discovery_package="openhcs.processing.backends.cellprofiler.morphology_family",
    )
    __enum_member_attr__ = "mode"
    mode: ClassVar[FillMode | None] = None

    @classmethod
    def for_mode(cls, mode: FillMode) -> FillObjectsModeStrategy:
        return cls.for_enum_member(mode)

    @abstractmethod
    def fill(self, request: FillObjectsRequest) -> np.ndarray:
        """Return labels transformed by this fill mode."""


class FillObjectHolesStrategy(FillObjectsModeStrategy):
    """Fill holes within each object below the configured area threshold."""

    mode = FillMode.HOLES

    def fill(self, request: FillObjectsRequest) -> np.ndarray:
        from skimage.morphology import remove_small_holes

        filled_labels = np.zeros_like(request.label_array)
        max_hole_area = np.pi * (request.diameter / 2.0) ** 2
        region_props = (
            LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
                request.label_array
            )
        )
        for label_id in region_props.label:
            label_int = int(label_id)
            obj_mask = request.label_array == label_int
            filled_mask = remove_small_holes(
                obj_mask, area_threshold=int(max_hole_area), connectivity=1
            )
            filled_labels[filled_mask] = label_int
        return filled_labels


@dataclass(frozen=True)
class ResizeObjectsRequest(SpatialExtentYXFields):
    """Runtime resize configuration independent of public module signature shape."""

    labels: np.ndarray
    method: ResizeObjectsMethod
    factor_x: float
    factor_y: float
    factor_z: float
    planes: int

    @classmethod
    def from_options(
        cls,
        labels: np.ndarray,
        *,
        method: ResizeObjectsMethod,
        factor_x: float,
        factor_y: float,
        factor_z: float,
        width: int,
        height: int,
        planes: int,
    ) -> ResizeObjectsRequest:
        return cls(
            labels=labels,
            method=method,
            factor_x=factor_x,
            factor_y=factor_y,
            factor_z=factor_z,
            width=width,
            height=height,
            planes=planes,
        )

    def target_shape(self) -> tuple[int, ...]:
        return resize_objects_target_shape(
            self.labels.shape, planes=self.planes, height=self.height, width=self.width
        )

    def zoom_factors(self) -> tuple[float, ...]:
        if self.method == ResizeObjectsMethod.DIMENSIONS:
            return tuple(
                np.divide(np.multiply(1.0, self.target_shape()), self.labels.shape)
            )
        return resize_objects_zoom_factors(
            self.labels.ndim,
            factor_z=self.factor_z,
            factor_y=self.factor_y,
            factor_x=self.factor_x,
        )


class ExpandShrinkOperationStrategy(
    EnumKeyedStrategyMixin[ExpandShrinkMode], ABC, metaclass=AutoRegisterMeta
):
    """Nominal CellProfiler ExpandOrShrinkObjects operation strategy."""

    __enum_member_attr__ = "mode"
    mode: ClassVar[ExpandShrinkMode | None] = None
    cellprofiler_operations: ClassVar[
        tuple[CellProfilerExpandShrinkOperation, ...]
    ] = ()

    @classmethod
    def for_mode(cls, mode: ExpandShrinkMode) -> ExpandShrinkOperationStrategy:
        return cls.for_enum_member(mode)

    @classmethod
    def mode_for_cellprofiler_operation(
        cls, operation: CellProfilerExpandShrinkOperation | str
    ) -> ExpandShrinkMode:
        """Return the runtime mode declared for one CellProfiler operation."""
        resolved = coerce_cellprofiler_enum(
            CellProfilerExpandShrinkOperation, operation
        )
        matches = tuple(
            (
                strategy_type.mode
                for strategy_type in cls.registered_strategy_types()
                if resolved in strategy_type.cellprofiler_operations
            )
        )
        if len(matches) != 1 or not isinstance(matches[0], ExpandShrinkMode):
            raise ValueError(
                f"Expected exactly one ExpandOrShrinkObjects mode for operation {resolved.value!r}; found {len(matches)}."
            )
        return matches[0]

    @abstractmethod
    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        """Return transformed labels for this operation mode."""

    @staticmethod
    def apply_label_planes(
        labels: np.ndarray, operation: Callable[[np.ndarray], np.ndarray]
    ) -> np.ndarray:
        output = np.empty_like(labels, dtype=np.int32)
        label_planes = labels.reshape((-1, *labels.shape[-2:]))
        output_planes = output.reshape((-1, *output.shape[-2:]))
        for plane_index in range(label_planes.shape[0]):
            output_planes[plane_index] = operation(label_planes[plane_index])
        return output


class ExpandDefinedPixelsStrategy(ExpandShrinkOperationStrategy):
    """Expand labeled objects by a fixed pixel radius."""

    mode = ExpandShrinkMode.EXPAND_DEFINED_PIXELS
    cellprofiler_operations = (
        CellProfilerExpandShrinkOperation.EXPAND_DEFINED_PIXELS,
        CellProfilerExpandShrinkOperation.EXPAND_BY_MEASUREMENT,
    )

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return self.expand_defined_pixels(labels, iterations)

    def expand_defined_pixels(self, labels: np.ndarray, iterations: int) -> np.ndarray:
        """Expand labeled objects by a defined number of pixels."""
        from scipy.ndimage import distance_transform_edt

        if iterations <= 0:
            return labels.copy()
        labels_int = labels.astype(np.int32, copy=False)
        if labels_int.ndim > 2:
            return self.apply_label_planes(
                labels_int, lambda plane: self.expand_defined_pixels(plane, iterations)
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


class ExpandInfiniteStrategy(ExpandShrinkOperationStrategy):
    """Expand labeled objects until all background is assigned."""

    mode = ExpandShrinkMode.EXPAND_INFINITE
    cellprofiler_operations = (CellProfilerExpandShrinkOperation.EXPAND_UNTIL_TOUCHING,)

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return _expand_until_touching(labels)


class ShrinkDefinedPixelsStrategy(ExpandShrinkOperationStrategy):
    """Shrink labeled objects by a fixed pixel radius."""

    mode = ExpandShrinkMode.SHRINK_DEFINED_PIXELS
    cellprofiler_operations = (
        CellProfilerExpandShrinkOperation.SHRINK_DEFINED_PIXELS,
        CellProfilerExpandShrinkOperation.SHRINK_BY_MEASUREMENT,
    )

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return _shrink_defined_pixels(labels, iterations, fill_holes)


class ShrinkToPointStrategy(ExpandShrinkOperationStrategy):
    """Shrink each object to its center point."""

    mode = ExpandShrinkMode.SHRINK_TO_POINT
    cellprofiler_operations = (CellProfilerExpandShrinkOperation.SHRINK_TO_POINT,)

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return self.shrink_to_point(labels, fill_holes)

    def shrink_to_point(self, labels: np.ndarray, fill: bool) -> np.ndarray:
        """Shrink each labeled object to a single point at its centroid."""
        labels_int = labels.astype(np.int32, copy=False)
        if labels_int.ndim > 2:
            return self.apply_label_planes(
                labels_int, lambda plane: self.shrink_to_point(plane, fill)
            )
        if labels_int.size == 0 or int(labels_int.max()) <= 0:
            return np.zeros_like(labels_int)
        return _shrink_to_point_numba(np.ascontiguousarray(labels_int))


class AddDividingLinesStrategy(ExpandShrinkOperationStrategy):
    """Remove touching object boundary pixels."""

    mode = ExpandShrinkMode.ADD_DIVIDING_LINES
    cellprofiler_operations = (CellProfilerExpandShrinkOperation.ADD_DIVIDING_LINES,)

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return _add_dividing_lines(labels)


class DespurStrategy(ExpandShrinkOperationStrategy):
    """Remove object spurs by repeated opening."""

    mode = ExpandShrinkMode.DESPUR
    cellprofiler_operations = (CellProfilerExpandShrinkOperation.DESPUR,)

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return _despur(labels, iterations)


class SkeletonizeStrategy(ExpandShrinkOperationStrategy):
    """Reduce each object to a skeleton."""

    mode = ExpandShrinkMode.SKELETONIZE
    cellprofiler_operations = (CellProfilerExpandShrinkOperation.SKELETONIZE,)

    def apply(
        self, labels: np.ndarray, *, iterations: int, fill_holes: bool
    ) -> np.ndarray:
        return _skeletonize_labels(labels)


def _expand_until_touching(labels: np.ndarray) -> np.ndarray:
    """Expand labeled objects until they touch."""
    from scipy.ndimage import distance_transform_edt

    if labels.ndim > 2:
        return ExpandShrinkOperationStrategy.apply_label_planes(
            labels, _expand_until_touching
        )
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
        return ExpandShrinkOperationStrategy.apply_label_planes(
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
    from scipy.ndimage import maximum_filter, minimum_filter

    if labels.ndim > 2:
        return ExpandShrinkOperationStrategy.apply_label_planes(
            labels, _add_dividing_lines
        )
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
    from scipy.ndimage import binary_dilation, binary_erosion, generate_binary_structure

    if iterations <= 0:
        return labels.copy()
    if labels.ndim > 2:
        return ExpandShrinkOperationStrategy.apply_label_planes(
            labels, lambda plane: _despur(plane, iterations)
        )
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
    from skimage.morphology import skeletonize

    if labels.ndim > 2:
        return ExpandShrinkOperationStrategy.apply_label_planes(
            labels, _skeletonize_labels
        )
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
    output_labels = SplitOrMergeOperationStrategy.for_operation(
        request.operation
    ).execute(request)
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
