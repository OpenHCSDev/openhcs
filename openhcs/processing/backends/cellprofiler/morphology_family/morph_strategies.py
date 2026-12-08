from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.constants.constants import MemoryType
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.object_labels.runtime_object_label_domains import (
    DenseObjectLabelConsecutiveRelabelingStrategy,
    PresentObjectLabelIdsDomainDeclaration,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from openhcs.core.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from openhcs.core.payload.image_shapes import (
    apply_over_trailing_spatial_axes,
    trailing_spatial_factors,
    trailing_spatial_target_shape,
)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.source.source_spatial_domain import SourceSpatialDomainAdapter
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_hole_filling import _cellprofiler_fill_labeled_holes_2d
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_label_filters_numba import (
    _expand_point_labels_defined_pixels_numba,
    _labels_are_points_numba,
    _shrink_to_point_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_backend import NumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.numba_kernels import (
    NumbaNumpyMorphologyBackendStrategy,
    _binary_shrink_2d_numba,
    _binary_shrink_table_stack,
)
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CentrosomeNumpyBackend,
    MethodKeyedStrategy,
    OpenCVNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    adapt_structuring_element_rank,
    build_structuring_element,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    branchpoints as _branchpoints,
    endpoints as _endpoints,
)


class CombineObjectsMethod(Enum):
    """Overlap policies exposed by CombineObjects settings."""

    MERGE = "merge"
    PRESERVE = "preserve"
    DISCARD = "discard"
    SEGMENT = "segment"


class MaskObjectsOverlapHandling(Enum):
    """CellProfiler MaskObjects overlap handling mode."""

    MASK = "keep_overlapping_region"
    KEEP = "keep"
    REMOVE = "remove"
    REMOVE_PERCENTAGE = "remove_depending_on_overlap"


class MaskObjectsNumberingChoice(Enum):
    """CellProfiler MaskObjects output label numbering mode."""

    RENUMBER = "renumber"
    RETAIN = "retain"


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


MORPH_CONVOLUTION_MODE = "constant"


MORPH_CONVEX_HULL_OPERATION = "convex_hull"


EIGHT_NEIGHBOR_KERNEL = np.array([[1, 1, 1], [1, 0, 1], [1, 1, 1]], dtype=np.uint8)


FOUR_CONNECTED_KERNEL = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]], dtype=np.uint8)


class MorphOperation(Enum):
    """CellProfiler Morph operation names."""

    BRANCHPOINTS = "branchpoints"
    BRIDGE = "bridge"
    CLEAN = "clean"
    CONVEX_HULL = MORPH_CONVEX_HULL_OPERATION
    DIAG = "diag"
    DISTANCE = "distance"
    ENDPOINTS = "endpoints"
    FILL = "fill"
    HBREAK = "hbreak"
    MAJORITY = "majority"
    OPENLINES = "openlines"
    REMOVE = "remove"
    SHRINK = "shrink"
    SKELPE = "skelpe"
    SPUR = "spur"
    THICKEN = "thicken"
    THIN = "thin"
    VBREAK = "vbreak"


class RepeatMode(Enum):
    """CellProfiler Morph repeat policies."""

    ONCE = "once"
    FOREVER = "forever"
    CUSTOM = "custom"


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
class PlaneStats:
    """Base summary row for operations reported per runtime plane."""

    slice_index: int


@dataclass(frozen=True, kw_only=True)
class ObjectRemovalStats(PlaneStats):
    """Shared object-removal count summary."""

    original_object_count: int
    objects_removed: int


@dataclass(frozen=True)
class ObjectCountTransitionStats(PlaneStats):
    """Shared input/output object-count transition summary."""

    input_object_count: int
    output_object_count: int


@dataclass(frozen=True)
class ResizeObjectsRequest:
    """Runtime resize configuration independent of public module signature shape."""

    labels: np.ndarray
    method: ResizeObjectsMethod
    factor_x: float
    factor_y: float
    factor_z: float
    width: int
    height: int
    planes: int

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


@dataclass(frozen=True)
class MorphOperationRequest:
    """Execution context shared by registered Morph operation strategies."""

    image: np.ndarray
    iterations: int
    rescale_values: bool
    line_length: int
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
    memory_type: MemoryType = MemoryType.NUMPY


NeighborConvolutionTransition = Callable[[np.ndarray, np.ndarray], np.ndarray]


class MorphOperationStrategy(
    EnumKeyedStrategyMixin[MorphOperation], ABC, metaclass=AutoRegisterMeta
):
    """Registered implementation authority for CellProfiler Morph operations."""

    __enum_member_attr__ = "operation"
    operation: ClassVar[MorphOperation | None] = None

    @abstractmethod
    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        """Apply this operation to the runtime request."""


class RepeatModeStrategy(
    EnumKeyedStrategyMixin[RepeatMode], ABC, metaclass=AutoRegisterMeta
):
    """Registered iteration-count policy for CellProfiler Morph repeat modes."""

    __enum_member_attr__ = "repeat_mode"
    repeat_mode: ClassVar[RepeatMode | None] = None

    @abstractmethod
    def repeat_count(self, custom_repeats: int) -> int:
        """Return the concrete repeat count for this policy."""


class OnceRepeatModeStrategy(RepeatModeStrategy):
    """Run a Morph operation once."""

    repeat_mode = RepeatMode.ONCE

    def repeat_count(self, custom_repeats: int) -> int:
        del custom_repeats
        return 1


class ForeverRepeatModeStrategy(RepeatModeStrategy):
    """CellProfiler's bounded approximation of FOREVER repeat mode."""

    repeat_mode = RepeatMode.FOREVER

    def repeat_count(self, custom_repeats: int) -> int:
        del custom_repeats
        return 10000


class CustomRepeatModeStrategy(RepeatModeStrategy):
    """Run a Morph operation a declared number of times."""

    repeat_mode = RepeatMode.CUSTOM

    def repeat_count(self, custom_repeats: int) -> int:
        return custom_repeats


def _ensure_binary(image: np.ndarray) -> np.ndarray:
    if image.dtype != bool:
        return image != 0
    return image


class IterativeConvolutionMorphOperationStrategy(MorphOperationStrategy):
    """Template strategy for Morph operations driven by neighbor convolution."""

    kernel: ClassVar[np.ndarray | None] = None
    transition: ClassVar[NeighborConvolutionTransition | None] = None

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.operation is not None and (cls.kernel is None or cls.transition is None):
            raise TypeError(
                f"{cls.__name__} must declare kernel and transition for Morph"
            )

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        from scipy.ndimage import convolve

        kernel = type(self).kernel
        transition = type(self).transition
        if kernel is None or transition is None:
            raise TypeError(f"{type(self).__name__} cannot run convolutional Morph")
        result = _ensure_binary(request.image).astype(np.float32)
        for _ in range(request.iterations):
            neighbor_count = convolve(
                result.astype(np.uint8), kernel, mode=MORPH_CONVOLUTION_MODE, cval=0
            )
            result = transition(result, neighbor_count)
        return result


def _bridge(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import convolve

    result = _ensure_binary(image).astype(np.float32)
    patterns = [
        np.array([[1, 0, 0], [0, 0, 0], [0, 0, 1]]),
        np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        np.array([[0, 1, 0], [0, 0, 0], [0, 1, 0]]),
        np.array([[0, 0, 0], [1, 0, 1], [0, 0, 0]]),
    ]
    for _ in range(iterations):
        for pattern in patterns:
            match = convolve(result, pattern, mode=MORPH_CONVOLUTION_MODE, cval=0)
            result = np.where(match == 2, 1.0, result)
    return result


def _convex_hull(
    image: np.ndarray, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    binary = _ensure_binary(image)
    if not np.any(binary):
        return np.zeros_like(image, dtype=np.float32)
    return morphology.convex_hull_image(binary).astype(np.float32)


def _diag(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import binary_dilation

    result = _ensure_binary(image).astype(np.float32)
    struct = np.array([[1, 0, 1], [0, 1, 0], [1, 0, 1]], dtype=bool)
    for _ in range(iterations):
        dilated = binary_dilation(result > 0, structure=struct)
        result = np.maximum(result, dilated.astype(np.float32))
    return result


def _distance(image: np.ndarray, rescale: bool = True) -> np.ndarray:
    from scipy.ndimage import distance_transform_edt

    binary = _ensure_binary(image)
    dist = distance_transform_edt(binary)
    if rescale and dist.max() > 0:
        dist = dist / dist.max()
    return dist.astype(np.float32)


def _hbreak(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import convolve

    result = _ensure_binary(image).astype(np.float32)
    pattern = np.array([[1, 1, 1], [0, 1, 0], [1, 1, 1]], dtype=np.float32)
    for _ in range(iterations):
        match = convolve(result, pattern, mode=MORPH_CONVOLUTION_MODE, cval=0)
        result = np.where((match >= 6) & (result > 0), 0.0, result)
    return result


def _majority(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import convolve

    result = _ensure_binary(image).astype(np.float32)
    kernel = np.ones((3, 3), dtype=np.float32)
    for _ in range(iterations):
        neighbor_sum = convolve(result, kernel, mode=MORPH_CONVOLUTION_MODE, cval=0)
        result = (neighbor_sum >= 5).astype(np.float32)
    return result


class OpenLineStructuringElement(ABC, metaclass=AutoRegisterMeta):
    """Registered structuring-element authority for Morph OPENLINES angles."""

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(enable_cache=False),
        key_attribute="angle",
        skip_if_no_key=True,
        discovery_package="openhcs.processing.backends.cellprofiler.morphology_family",
    )
    angle: ClassVar[int | None] = None

    @classmethod
    def registered_elements(cls) -> tuple[OpenLineStructuringElement, ...]:
        return tuple((strategy_type() for strategy_type in cls.__registry__.values()))

    @abstractmethod
    def structure(self, line_length: int) -> np.ndarray:
        """Return this angle's line structuring element."""


def _openlines(image: np.ndarray, line_length: int = 3) -> np.ndarray:
    from scipy.ndimage import binary_dilation, binary_erosion

    binary = _ensure_binary(image)
    result = np.zeros_like(binary)
    for element in OpenLineStructuringElement.registered_elements():
        struct = element.structure(line_length)
        eroded = binary_erosion(binary, structure=struct)
        dilated = binary_dilation(eroded, structure=struct)
        result = result | dilated
    return result.astype(np.float32)


def _shrink(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from skimage.morphology import thin

    binary = _ensure_binary(image)
    return thin(binary, max_num_iter=iterations).astype(np.float32)


def _skelpe(image: np.ndarray) -> np.ndarray:
    from skimage.morphology import skeletonize

    binary = _ensure_binary(image)
    return skeletonize(binary).astype(np.float32)


def _thicken(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import binary_dilation

    result = _ensure_binary(image)
    for _ in range(iterations):
        result = binary_dilation(result)
    return result.astype(np.float32)


def _thin(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from skimage.morphology import thin

    binary = _ensure_binary(image)
    return thin(binary, max_num_iter=iterations).astype(np.float32)


def _vbreak(image: np.ndarray, iterations: int = 1) -> np.ndarray:
    from scipy.ndimage import convolve

    result = _ensure_binary(image).astype(np.float32)
    pattern = np.array([[1, 0, 1], [1, 1, 1], [1, 0, 1]], dtype=np.float32)
    for _ in range(iterations):
        match = convolve(result, pattern, mode=MORPH_CONVOLUTION_MODE, cval=0)
        result = np.where((match >= 6) & (result > 0), 0.0, result)
    return result


def convex_hull_morph_operation(request: MorphOperationRequest) -> np.ndarray:
    """Run Morph CONVEX_HULL through the configured morphology backend."""
    morphology = MorphologyBackendStrategy.for_memory_type(
        request.memory_type, backend_provider=request.backend_provider
    )
    return _convex_hull(request.image, morphology)


class BranchpointsMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.BRANCHPOINTS

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _branchpoints(request.image)


class BridgeMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.BRIDGE

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _bridge(request.image, request.iterations)


class CleanMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.CLEAN
    kernel = EIGHT_NEIGHBOR_KERNEL
    transition = staticmethod(
        lambda result, neighbor_count: np.where(neighbor_count == 0, 0.0, result)
    )


class ConvexHullMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.CONVEX_HULL

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return convex_hull_morph_operation(request)


class DiagMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.DIAG

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _diag(request.image, request.iterations)


class DistanceMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.DISTANCE

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _distance(request.image, request.rescale_values)


class EndpointsMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.ENDPOINTS

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _endpoints(request.image)


class FillMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.FILL
    kernel = EIGHT_NEIGHBOR_KERNEL
    transition = staticmethod(
        lambda result, neighbor_count: np.where(neighbor_count == 8, 1.0, result)
    )


class HBreakMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.HBREAK

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _hbreak(request.image, request.iterations)


class MajorityMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.MAJORITY

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _majority(request.image, request.iterations)


class OpenLinesMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.OPENLINES

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _openlines(request.image, request.line_length)


class RemoveMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.REMOVE
    kernel = FOUR_CONNECTED_KERNEL
    transition = staticmethod(
        lambda result, neighbor_count: np.where(neighbor_count == 4, 0.0, result)
    )


class ShrinkMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.SHRINK

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _shrink(request.image, request.iterations)


class SkelpeMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.SKELPE

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _skelpe(request.image)


class SpurMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.SPUR
    kernel = EIGHT_NEIGHBOR_KERNEL
    transition = staticmethod(
        lambda result, neighbor_count: np.where(
            (neighbor_count == 1) & (result > 0), 0.0, result
        )
    )


class ThickenMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.THICKEN

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _thicken(request.image, request.iterations)


class ThinMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.THIN

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _thin(request.image, request.iterations)


class VBreakMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.VBREAK

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _vbreak(request.image, request.iterations)


def _morph_image_pixels(
    image: np.ndarray,
    structuring_element: StructuringElement,
    size: int,
    operation: Callable[[np.ndarray, np.ndarray], np.ndarray],
) -> np.ndarray:
    pixels = np.asarray(image)
    footprint = build_structuring_element(structuring_element, size)
    footprint = adapt_structuring_element_rank(footprint, pixels.ndim)
    return operation(pixels, footprint)


def _morph_image_payload(
    image: RuntimeArrayData,
    structuring_element: StructuringElement,
    size: int,
    operation: Callable[[np.ndarray, np.ndarray], np.ndarray],
) -> np.ndarray:
    image = ImagePayload.of(image)
    pixel_data = image.data
    result = _morph_image_pixels(pixel_data, structuring_element, size, operation)
    return image.with_pixels(result.astype(pixel_data.dtype, copy=False),
        metadata=image.metadata.without_unit_interval_intensity_scale(),)


@dataclass(frozen=True)
class HoleRemovalDiameterPolicy:
    """CellProfiler RemoveHoles diameter threshold semantics."""

    diameter: float
    volumetric: bool = False

    @property
    def threshold(self) -> int:
        radius = self.diameter / 2.0
        if self.volumetric:
            threshold = 4.0 / 3.0 * np.pi * radius**3
        else:
            threshold = np.pi * radius**2
        return max(1, int(threshold))

    def binary_image(self, image: np.ndarray) -> np.ndarray:
        from skimage import img_as_bool

        if np.issubdtype(image.dtype, np.floating):
            return img_as_bool(image)
        if np.issubdtype(image.dtype, np.integer):
            return image > 0
        return image.astype(bool)

    def apply(self, image: np.ndarray) -> np.ndarray:
        import skimage.morphology

        result = skimage.morphology.remove_small_holes(
            self.binary_image(image), area_threshold=self.threshold
        )
        return result.astype(np.float32)


class CentrosomeNumpyMorphologyBackendStrategy(CentrosomeNumpyBackend, NumpyMorphologyBackendStrategy):
    """Compatibility provider backed by absorbed NumPy morphology semantics."""


class OpenCVNumpyMorphologyBackendStrategy(
    OpenCVNumpyBackend,
    NumbaNumpyMorphologyBackendStrategy,
):
    """OpenCV-accelerated NumPy morphology backend."""

    def grayscale_closing(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        return self._opencv_morphology(image, footprint, operation="closing")

    def grayscale_opening(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        return self._opencv_morphology(image, footprint, operation="opening")

    def _opencv_morphology(
        self, image: np.ndarray, footprint: np.ndarray, *, operation: str
    ) -> np.ndarray:
        import cv2

        image_array = np.asarray(image)
        footprint_array = np.asarray(footprint, dtype=np.uint8)
        if image_array.ndim > 2:
            footprint_2d = footprint_array.reshape(footprint_array.shape[-2:])
            return apply_over_trailing_spatial_axes(
                image_array,
                2,
                lambda plane: self._opencv_morphology(
                    plane,
                    footprint_2d,
                    operation=operation,
                ),
            )
        op = cv2.MORPH_OPEN if operation == "opening" else cv2.MORPH_CLOSE
        result = cv2.morphologyEx(
            np.ascontiguousarray(image_array),
            op,
            footprint_array,
            borderType=cv2.BORDER_REFLECT,
        )
        return np.asarray(result, dtype=image_array.dtype)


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


@dataclass(frozen=True, kw_only=True)
class MaskObjectsStats(ObjectRemovalStats):
    """MaskObjects count summary for one runtime plane."""

    remaining_object_count: int


@dataclass(frozen=True)
class MaskObjectsPlaneResult:
    """MaskObjects result for one runtime plane."""

    labels: np.ndarray
    stats: MaskObjectsStats
    relationships: DirectedObjectRelationshipPayload


class MaskObjectsOverlapHandlingStrategy(
    EnumKeyedStrategyMixin[MaskObjectsOverlapHandling], ABC, metaclass=AutoRegisterMeta
):
    """Apply one MaskObjects overlap-handling policy to a label plane."""

    __enum_member_attr__ = "overlap_handling"
    overlap_handling: ClassVar[MaskObjectsOverlapHandling | None] = None

    @classmethod
    def for_choice(
        cls, overlap_handling: MaskObjectsOverlapHandling
    ) -> MaskObjectsOverlapHandlingStrategy:
        return cls.for_enum_member(overlap_handling)

    @abstractmethod
    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        """Return labels after applying the overlap policy."""


class MaskObjectsMaskOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.MASK

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del label_image, nobjects, overlap_fraction
        return masked_labels * binary_mask.astype(masked_labels.dtype)


class MaskObjectsKeepOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.KEEP

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del overlap_fraction
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        keep = pixel_counts > 0
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsRemoveOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.REMOVE

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        del overlap_fraction
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        total_pixels = np.atleast_1d(
            ndi.sum(
                np.ones(label_image.shape, dtype=np.float64),
                label_image,
                object_indices,
            )
        )
        keep = pixel_counts == total_pixels
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsRemovePercentageOverlapStrategy(MaskObjectsOverlapHandlingStrategy):
    overlap_handling = MaskObjectsOverlapHandling.REMOVE_PERCENTAGE

    def apply(
        self,
        label_image: np.ndarray,
        masked_labels: np.ndarray,
        binary_mask: np.ndarray,
        *,
        nobjects: int,
        overlap_fraction: float,
    ) -> np.ndarray:
        import scipy.ndimage as ndi

        object_indices = np.arange(1, nobjects + 1, dtype=np.int32)
        pixel_counts = np.atleast_1d(
            ndi.sum(binary_mask.astype(np.float64), label_image, object_indices)
        )
        total_pixels = np.atleast_1d(
            ndi.sum(
                np.ones(label_image.shape, dtype=np.float64),
                label_image,
                object_indices,
            )
        )
        with np.errstate(divide="ignore", invalid="ignore"):
            fractions = np.where(total_pixels > 0, pixel_counts / total_pixels, 0)
        keep = fractions >= overlap_fraction
        keep_lookup = np.concatenate([[False], keep])
        masked_labels[~keep_lookup[label_image]] = 0
        return masked_labels


class MaskObjectsNumberingStrategy(
    EnumKeyedStrategyMixin[MaskObjectsNumberingChoice], ABC, metaclass=AutoRegisterMeta
):
    """Apply one MaskObjects label-numbering policy."""

    __enum_member_attr__ = "numbering"
    numbering: ClassVar[MaskObjectsNumberingChoice | None] = None

    @classmethod
    def for_choice(
        cls, numbering: MaskObjectsNumberingChoice
    ) -> MaskObjectsNumberingStrategy:
        return cls.for_enum_member(numbering)

    @abstractmethod
    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        """Return labels and remaining object count after numbering."""


class MaskObjectsRenumberStrategy(MaskObjectsNumberingStrategy):
    numbering = MaskObjectsNumberingChoice.RENUMBER

    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        unique_labels = np.unique(masked_labels[masked_labels != 0])
        if len(unique_labels) == 0:
            return (masked_labels, 0)
        indexer = np.zeros(nobjects + 1, dtype=np.int32)
        indexer[unique_labels] = np.arange(1, len(unique_labels) + 1, dtype=np.int32)
        return (indexer[masked_labels], len(unique_labels))


class MaskObjectsRetainNumberingStrategy(MaskObjectsNumberingStrategy):
    numbering = MaskObjectsNumberingChoice.RETAIN

    def apply(
        self, masked_labels: np.ndarray, *, nobjects: int
    ) -> tuple[np.ndarray, int]:
        del nobjects
        return (masked_labels, len(np.unique(masked_labels[masked_labels != 0])))


@dataclass(frozen=True)
class MaskObjectsPlaneOperation:
    """CellProfiler MaskObjects semantics for one aligned object-label plane."""

    overlap_handling: MaskObjectsOverlapHandling
    overlap_fraction: float
    numbering: MaskObjectsNumberingChoice
    invert_mask: bool
    relationship_backend: ObjectRelationshipBackendStrategy

    def apply(
        self, label_image: object, mask: object, *, slice_index: int = 0
    ) -> MaskObjectsPlaneResult:
        (label_image, mask), adapters = SourceSpatialDomainAdapter.aligned_values(
            (label_image, mask)
        )
        label_adapter = adapters[0]
        label_image = np.asarray(label_image, dtype=np.int32)
        mask = np.asarray(mask)
        binary_mask = mask > 0 if mask.max() > 1 else mask.astype(bool)
        if self.invert_mask:
            binary_mask = ~binary_mask
        masked_labels = label_image.copy()
        nobjects = int(np.max(label_image))
        if nobjects == 0:
            return MaskObjectsPlaneResult(
                labels=(
                    label_adapter.extract_source_array(
                        masked_labels,
                        spatial_axes_yx=label_adapter.spatial_axes_yx,
                    )
                ),
                stats=MaskObjectsStats(
                    slice_index=slice_index,
                    original_object_count=0,
                    remaining_object_count=0,
                    objects_removed=0,
                ),
                relationships=DirectedObjectRelationshipPayload(
                    source_ids=(), target_ids=()
                ),
            )
        masked_labels = MaskObjectsOverlapHandlingStrategy.for_choice(
            self.overlap_handling
        ).apply(
            label_image,
            masked_labels,
            binary_mask,
            nobjects=nobjects,
            overlap_fraction=self.overlap_fraction,
        )
        masked_labels, remaining_count = MaskObjectsNumberingStrategy.for_choice(
            self.numbering
        ).apply(masked_labels, nobjects=nobjects)
        return MaskObjectsPlaneResult(
            labels=(
                label_adapter.extract_source_array(
                    masked_labels,
                    spatial_axes_yx=label_adapter.spatial_axes_yx,
                )
            ),
            stats=MaskObjectsStats(
                slice_index=slice_index,
                original_object_count=nobjects,
                remaining_object_count=remaining_count,
                objects_removed=nobjects - remaining_count,
            ),
            relationships=self.relationship_backend.parent_child_payload_from_labels(
                label_image, masked_labels
            ),
        )


@dataclass(frozen=True)
class CombineObjectsStats:
    """CellProfiler CombineObjects summary row."""

    slice_index: int
    method: str
    input_objects_x: int
    input_objects_y: int
    output_objects: int


class CombineObjectsStrategy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[CombineObjectsMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal object-label combination strategy."""

    __registry_key__ = "method_label"

    @classmethod
    def for_method(cls, method: CombineObjectsMethod) -> CombineObjectsStrategy:
        return cls.for_enum_member(method)

    @abstractmethod
    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        """Return combined labels for this policy."""

    def result(
        self, labels_x: np.ndarray, labels_y: np.ndarray
    ) -> tuple[CombineObjectsStats, np.ndarray]:
        combined_labels = self.combine(labels_x, labels_y)
        method = type(self).method
        if method is None:
            raise TypeError(f"{type(self).__name__} must declare method.")
        return (
            CombineObjectsStats(
                slice_index=0,
                method=method.value,
                input_objects_x=positive_dense_label_count(labels_x),
                input_objects_y=positive_dense_label_count(labels_y),
                output_objects=positive_dense_label_count(combined_labels),
            ),
            combined_labels,
        )


class MergeCombineObjectsStrategy(CombineObjectsStrategy):
    """Merge overlapping objects from two label images into single objects."""

    method = CombineObjectsMethod.MERGE

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt
        from skimage.morphology import label as skimage_label

        initial = np.asarray(labels_x, dtype=np.int32).copy()
        incoming = np.asarray(labels_y, dtype=np.int32).copy()
        if initial.shape != incoming.shape:
            raise ValueError(
                "CombineObjects label inputs must have the same shape; got "
                f"{initial.shape!r} and {incoming.shape!r}."
            )
        if initial.ndim not in (2, 3):
            raise NotImplementedError(
                "CellProfiler CombineObjects merge supports 2-D and 3-D label "
                f"arrays, got {initial.ndim}-D."
            )

        incoming[incoming > 0] += int(initial.max())
        output = np.zeros_like(initial, dtype=np.int32)

        # Preserve objects that occur in only one set before resolving the
        # disputed domain. CellProfiler's Merge policy does not collapse the
        # binary union: pixels from an incoming object that overlaps multiple
        # initial objects are assigned to the nearest initial object.
        undisputed = np.logical_xor(initial > 0, incoming > 0)
        undisputed_initial = np.setdiff1d(
            np.unique(initial[initial > 0]),
            np.unique(initial[~undisputed]),
        )
        initial_mask = np.isin(initial, undisputed_initial)
        output[initial_mask] = initial[initial_mask]
        initial[initial_mask] = 0

        undisputed_incoming = np.setdiff1d(
            np.unique(incoming[incoming > 0]),
            np.unique(incoming[~undisputed]),
        )
        incoming_mask = np.isin(incoming, undisputed_incoming)
        output[incoming_mask] = incoming[incoming_mask]
        incoming[incoming_mask] = 0

        disputed_domain = np.logical_or(initial > 0, incoming > 0)
        if np.any(disputed_domain):
            _distance, nearest_initial_indices = distance_transform_edt(
                initial == 0,
                return_indices=True,
            )
            nearest_initial_labels = initial[tuple(nearest_initial_indices)]
            output[disputed_domain] = nearest_initial_labels[disputed_domain]

        # CellProfiler re-labels the categorical result after applying the
        # selected combination policy.
        return skimage_label(output).astype(np.int32, copy=False)


class PreserveCombineObjectsStrategy(CombineObjectsStrategy):
    """Preserve labels_x and add non-overlapping objects from labels_y."""

    method = CombineObjectsMethod.PRESERVE

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        result = labels_x.copy().astype(np.int32)
        max_label = labels_x.max()
        non_overlapping_mask = (labels_y > 0) & (labels_x == 0)
        if non_overlapping_mask.any():
            y_labels_in_mask = np.unique(labels_y[non_overlapping_mask])
            y_labels_in_mask = y_labels_in_mask[y_labels_in_mask > 0]
            for index, y_label in enumerate(y_labels_in_mask):
                y_object_mask = (labels_y == y_label) & non_overlapping_mask
                result[y_object_mask] = max_label + index + 1
        return result


class DiscardCombineObjectsStrategy(CombineObjectsStrategy):
    """Discard objects from labels_x that overlap labels_y."""

    method = CombineObjectsMethod.DISCARD

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import label as scipy_label

        overlap_mask = (labels_x > 0) & (labels_y > 0)
        overlapping_labels = np.unique(labels_x[overlap_mask])
        result = labels_x.copy().astype(np.int32)
        for label_id in overlapping_labels:
            if label_id > 0:
                result[labels_x == label_id] = 0
        if result.max() > 0:
            result, _ = scipy_label(result > 0)
        return result.astype(np.int32)


class SegmentCombineObjectsStrategy(CombineObjectsStrategy):
    """Segment labels_x using labels_y as watershed markers."""

    method = CombineObjectsMethod.SEGMENT

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt
        from skimage.segmentation import watershed

        binary_x = labels_x > 0
        if not binary_x.any():
            return np.zeros_like(labels_x, dtype=np.int32)
        distance = distance_transform_edt(binary_x)
        markers = labels_y.copy()
        markers[~binary_x] = 0
        if markers.max() == 0:
            return labels_x.astype(np.int32)
        return watershed(-distance, markers, mask=binary_x).astype(np.int32)


class SplitOrMergeOperation(Enum):
    """CellProfiler SplitOrMergeObjects top-level operation."""

    MERGE = "merge"
    SPLIT = "split"

    @property
    def is_merge(self) -> bool:
        return self is SplitOrMergeOperation.MERGE

    @property
    def is_split(self) -> bool:
        return self is SplitOrMergeOperation.SPLIT


class SplitOrMergeMergeMethod(Enum):
    """CellProfiler SplitOrMergeObjects merge selection."""

    DISTANCE = "distance"
    PER_PARENT = "per_parent"


class SplitOrMergeOutputObjectType(Enum):
    """CellProfiler SplitOrMergeObjects per-parent output mode."""

    DISCONNECTED = "disconnected"
    CONVEX_HULL = MORPH_CONVEX_HULL_OPERATION


class SplitOrMergeIntensityMethod(Enum):
    """CellProfiler SplitOrMergeObjects guide-image criterion."""

    CENTROIDS = "centroids"
    CLOSEST_POINT = "closest_point"


@dataclass(frozen=True)
class SplitOrMergeStats(ObjectCountTransitionStats):
    """CellProfiler SplitOrMergeObjects summary row."""

    operation: str


@dataclass(frozen=True)
class SplitOrMergeRequest:
    """Complete semantic request for SplitOrMergeObjects."""

    image: np.ndarray
    labels: np.ndarray
    operation: SplitOrMergeOperation
    merge_method: SplitOrMergeMergeMethod
    output_object_type: SplitOrMergeOutputObjectType
    distance_threshold: int
    use_guide_image: bool
    minimum_intensity_fraction: float
    intensity_method: SplitOrMergeIntensityMethod
    parent_labels: np.ndarray | None
    morphology_backend_provider: BackendProviderInput

    @property
    def input_object_count(self) -> int:
        return positive_dense_label_count(self.labels)

    def require_parent_labels(self) -> np.ndarray:
        """Return parent labels required for per-parent merging, failing loud if absent."""
        if self.parent_labels is None:
            raise ValueError(
                "parent_labels are required when merge_method is PER_PARENT"
            )
        return self.parent_labels


class SplitOrMergeOperationStrategy(
    EnumKeyedStrategyMixin[SplitOrMergeOperation], ABC, metaclass=AutoRegisterMeta
):
    """Nominal implementation for one SplitOrMergeObjects operation."""

    __enum_member_attr__ = "operation"
    operation: ClassVar[SplitOrMergeOperation]

    @classmethod
    def for_operation(
        cls, operation: SplitOrMergeOperation
    ) -> SplitOrMergeOperationStrategy:
        return cls.for_enum_member(operation)

    @abstractmethod
    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for the operation."""


class SplitObjectsStrategy(SplitOrMergeOperationStrategy):
    operation = SplitOrMergeOperation.SPLIT

    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        from scipy.ndimage import label as scipy_label

        output_labels, _ = scipy_label(
            request.labels > 0, structure=np.ones((3, 3), bool)
        )
        return output_labels


class MergeObjectsStrategy(SplitOrMergeOperationStrategy):
    operation = SplitOrMergeOperation.MERGE

    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        if not request.operation.is_merge:
            raise ValueError(
                f"MergeObjectsStrategy cannot execute {request.operation!r}."
            )
        return SplitOrMergeMergeMethodStrategy.for_method(request.merge_method).merge(
            request
        )


class SplitOrMergeMergeMethodStrategy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[SplitOrMergeMergeMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal implementation for one SplitOrMergeObjects merge method."""

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(enable_cache=False),
        key_attribute="strategy_label",
        skip_if_no_key=True,
        discovery_package="openhcs.processing.backends.cellprofiler.morphology_family",
    )
    method: ClassVar[SplitOrMergeMergeMethod]

    @classmethod
    def for_method(
        cls, method: SplitOrMergeMergeMethod
    ) -> SplitOrMergeMergeMethodStrategy:
        return cls.for_enum_member(method)

    @abstractmethod
    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for the merge method."""


class DistanceSplitOrMergeMergeMethodStrategy(SplitOrMergeMergeMethodStrategy):
    method = SplitOrMergeMergeMethod.DISTANCE

    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt, label as scipy_label

        mask = request.labels > 0
        if request.distance_threshold > 0:
            distance = distance_transform_edt(~mask)
            mask = distance < request.distance_threshold / 2.0 + 1
        output_labels, _ = scipy_label(mask, structure=np.ones((3, 3), bool))
        output_labels[request.labels == 0] = 0
        if request.use_guide_image:
            output_labels = SplitOrMergeGuideImageFilter().filter(
                request.labels,
                output_labels,
                request.image,
                request.minimum_intensity_fraction,
                request.intensity_method,
            )
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_labels(
            output_labels
        ).relabel(output_labels)


class SplitOrMergeGuideImageFilter:
    """Guide-image filtering policy for distance-based object merging."""

    def filter(
        self,
        original_labels: np.ndarray,
        merged_labels: np.ndarray,
        image: np.ndarray,
        minimum_intensity_fraction: float,
        intensity_method: SplitOrMergeIntensityMethod,
    ) -> np.ndarray:
        if intensity_method is not SplitOrMergeIntensityMethod.CLOSEST_POINT:
            return merged_labels.copy()
        from scipy.ndimage import distance_transform_edt, label as scipy_label

        _, indices = distance_transform_edt(original_labels == 0, return_indices=True)
        closest_i, closest_j = indices
        object_intensity = image[closest_i, closest_j] * minimum_intensity_fraction
        valid_mask = (original_labels > 0) | (image >= object_intensity)
        output_labels, _ = scipy_label(
            valid_mask & (merged_labels > 0), structure=np.ones((3, 3), bool)
        )
        output_labels[original_labels == 0] = 0
        return output_labels


class SplitOrMergeConvexHull:
    """Convex-hull fill policy for per-parent merged labels."""

    def labels(
        self, labels: np.ndarray, morphology: MorphologyBackendStrategy
    ) -> np.ndarray:
        output = np.zeros_like(labels)
        unique_labels = np.unique(labels)
        unique_labels = unique_labels[unique_labels > 0]
        for label_id in unique_labels:
            mask = labels == label_id
            coords = np.argwhere(mask)
            if len(coords) < 3:
                output[mask] = label_id
                continue
            min_row = int(coords[:, 0].min())
            max_row = int(coords[:, 0].max()) + 1
            min_col = int(coords[:, 1].min())
            max_col = int(coords[:, 1].max()) + 1
            hull = morphology.convex_hull_image(mask[min_row:max_row, min_col:max_col])
            output[min_row:max_row, min_col:max_col][hull] = label_id
        return output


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
    parent_labels: ObjectLabelValue | None,
    morphology_backend_provider: BackendProviderInput,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Execute one exact SplitOrMergeObjects public ABI."""
    labels_array = object_label_dense_array(labels, dtype=np.int32)
    parent_array = (
        None
        if parent_labels is None
        else object_label_dense_array(parent_labels, dtype=np.int32)
    )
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


def positive_dense_label_count(labels: np.ndarray) -> int:
    """Return the count of positive labels present in a dense label image."""
    return int(len(np.unique(labels)) - (1 if 0 in labels else 0))


class MidpointPreservationPolicy:
    """CellProfiler midpoint preservation for labels lost during erosion."""

    def preserve_missing_labels(
        self, labels: np.ndarray, eroded: np.ndarray, missing_labels: np.ndarray
    ) -> np.ndarray:
        for label_id in missing_labels:
            label_positions = np.argwhere(labels == label_id)
            if label_positions.size == 0:
                continue
            lower = label_positions.min(axis=0)
            upper = label_positions.max(axis=0) + 1
            expanded_lower = np.maximum(lower - 1, 0)
            expanded_upper = np.minimum(upper + 1, labels.shape)
            expanded_slices = tuple(
                (
                    slice(int(start), int(stop))
                    for start, stop in zip(expanded_lower, expanded_upper, strict=True)
                )
            )
            inner_slices = tuple(
                (
                    slice(int(start - expanded_start), int(stop - expanded_start))
                    for start, stop, expanded_start in zip(
                        lower, upper, expanded_lower, strict=True
                    )
                )
            )
            output_slices = tuple(
                (
                    slice(int(start), int(stop))
                    for start, stop in zip(lower, upper, strict=True)
                )
            )
            binary = labels[expanded_slices] == label_id
            midpoint = self.midpoint_distance(binary)[inner_slices]
            eroded_region = eroded[output_slices]
            eroded_region[midpoint == np.max(midpoint)] = label_id
        return eroded

    def midpoint_distance(self, binary: np.ndarray) -> np.ndarray:
        import scipy.ndimage

        return scipy.ndimage.distance_transform_edt(binary)

    @classmethod
    def for_footprint(cls, footprint: np.ndarray) -> MidpointPreservationPolicy:
        if SimpleDiskMidpointPreservationPolicy.matches(footprint):
            return SimpleDiskMidpointPreservationPolicy()
        return cls()


class SimpleDiskMidpointPreservationPolicy(MidpointPreservationPolicy):
    """CellProfiler's optimized disk-1 behavior restores entire missing labels."""

    @classmethod
    def matches(cls, footprint: np.ndarray) -> bool:
        import skimage.morphology

        return (
            footprint.ndim == 2
            and footprint.shape == (3, 3)
            and np.array_equal(footprint, skimage.morphology.disk(1))
        )

    def preserve_missing_labels(
        self, labels: np.ndarray, eroded: np.ndarray, missing_labels: np.ndarray
    ) -> np.ndarray:
        return eroded + labels * np.isin(labels, missing_labels)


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
