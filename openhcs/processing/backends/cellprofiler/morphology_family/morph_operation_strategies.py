from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.payload.array_shapes import apply_over_trailing_spatial_axes
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_scipy_backend import NumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.numba_kernels import NumbaNumpyMorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CentrosomeNumpyBackend,
    OpenCVNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    adapt_structuring_element_rank,
    build_structuring_element,
)
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
    branchpoints as _branchpoints,
    endpoints as _endpoints,
)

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
    kernels: ClassVar[tuple[np.ndarray, ...]] = ()

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.kernel is not None and not cls.kernels:
            cls.kernels = (cls.kernel,)
        if cls.operation is not None and not cls.kernels:
            raise TypeError(
                f"{cls.__name__} must declare kernel(s) for Morph"
            )

    @abstractmethod
    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        """Update binary float32 pixels from one convolution pass."""

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        from scipy.ndimage import convolve

        kernels = type(self).kernels
        if not kernels:
            raise TypeError(f"{type(self).__name__} cannot run convolutional Morph")
        result = _ensure_binary(request.image).astype(np.float32)
        for _ in range(request.iterations):
            for kernel in kernels:
                neighbor_count = convolve(
                    result, kernel, mode=MORPH_CONVOLUTION_MODE, cval=0
                )
                result = self.transition(result, neighbor_count)
        return result


class _BreakMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    """Shared iterative convolution transition for HBREAK and VBREAK."""

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where((neighbor_count >= 6) & (result > 0), 0.0, result)


class ThinningMorphOperationStrategy(MorphOperationStrategy):
    """Shared iterative morphological thinning base for SHRINK and THIN."""

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        from skimage.morphology import thin

        binary = _ensure_binary(request.image)
        return thin(binary, max_num_iter=request.iterations).astype(np.float32)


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


class BridgeMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.BRIDGE
    kernels = (
        np.array([[1, 0, 0], [0, 0, 0], [0, 0, 1]]),
        np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        np.array([[0, 1, 0], [0, 0, 0], [0, 1, 0]]),
        np.array([[0, 0, 0], [1, 0, 1], [0, 0, 0]]),
    )

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where(neighbor_count == 2, 1.0, result)


class CleanMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.CLEAN
    kernel = EIGHT_NEIGHBOR_KERNEL

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where(neighbor_count == 0, 0.0, result)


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

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where(neighbor_count == 8, 1.0, result)


class HBreakMorphOperationStrategy(_BreakMorphOperationStrategy):
    operation = MorphOperation.HBREAK
    kernel = np.array([[1, 1, 1], [0, 1, 0], [1, 1, 1]], dtype=np.float32)


class MajorityMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.MAJORITY
    kernel = np.ones((3, 3), dtype=np.float32)

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return (neighbor_count >= 5).astype(np.float32)


class OpenLinesMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.OPENLINES

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _openlines(request.image, request.line_length)


class RemoveMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.REMOVE
    kernel = FOUR_CONNECTED_KERNEL

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where(neighbor_count == 4, 0.0, result)


class ShrinkMorphOperationStrategy(ThinningMorphOperationStrategy):
    operation = MorphOperation.SHRINK


class SkelpeMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.SKELPE

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _skelpe(request.image)


class SpurMorphOperationStrategy(IterativeConvolutionMorphOperationStrategy):
    operation = MorphOperation.SPUR
    kernel = EIGHT_NEIGHBOR_KERNEL

    def transition(
        self, result: np.ndarray, neighbor_count: np.ndarray
    ) -> np.ndarray:
        return np.where((neighbor_count == 1) & (result > 0), 0.0, result)


class ThickenMorphOperationStrategy(MorphOperationStrategy):
    operation = MorphOperation.THICKEN

    def apply(self, request: MorphOperationRequest) -> np.ndarray:
        return _thicken(request.image, request.iterations)


class ThinMorphOperationStrategy(ThinningMorphOperationStrategy):
    operation = MorphOperation.THIN


class VBreakMorphOperationStrategy(_BreakMorphOperationStrategy):
    operation = MorphOperation.VBREAK
    kernel = np.array([[1, 0, 1], [1, 1, 1], [1, 0, 1]], dtype=np.float32)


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

    @classmethod
    def apply_to(
        cls,
        image: np.ndarray,
        *,
        diameter: float,
        volumetric: bool = False,
    ) -> np.ndarray:
        return cls(diameter=diameter, volumetric=volumetric).apply(image)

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
        import cv2

        return self._opencv_morphology(image, footprint, op=cv2.MORPH_CLOSE)

    def grayscale_opening(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        import cv2

        return self._opencv_morphology(image, footprint, op=cv2.MORPH_OPEN)

    def _opencv_morphology(
        self, image: np.ndarray, footprint: np.ndarray, *, op: int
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
                    op=op,
                ),
            )
        result = cv2.morphologyEx(
            np.ascontiguousarray(image_array),
            op,
            footprint_array,
            borderType=cv2.BORDER_REFLECT,
        )
        return np.asarray(result, dtype=image_array.dtype)
