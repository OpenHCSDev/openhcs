from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig

from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
    CellProfilerBackendStrategyMixin,
)

HolePredicate = Callable[[int, bool], bool]


ConnectivityStructureBuilder = Callable[[int], np.ndarray]


LabelBoundingBox = tuple[int, tuple[slice, ...]]


LabelBoundingBoxes = list[LabelBoundingBox]


class ConnectedComponentConnectivity(ABC, metaclass=AutoRegisterMeta):
    """Registered structuring-element policy for connected components."""

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(enable_cache=False),
        key_attribute="connectivity",
        skip_if_no_key=True,
        discovery_package="openhcs.processing.backends.cellprofiler.morphology_family",
    )
    connectivity: ClassVar[int | None] = None
    structure_builder: ClassVar[ConnectivityStructureBuilder | None] = None

    @classmethod
    def for_connectivity(cls, connectivity: int) -> ConnectedComponentConnectivity:
        strategy_type = cls.__registry__.get(connectivity)
        if strategy_type is None:
            raise ValueError(
                f"Unsupported connected-component connectivity: {connectivity}"
            )
        return strategy_type()

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        if cls.connectivity is not None and cls.structure_builder is None:
            raise TypeError(
                f"{cls.__name__} must declare structure_builder for connectivity"
            )

    def structure(self, ndim: int) -> np.ndarray:
        structure_builder = type(self).structure_builder
        if structure_builder is None:
            raise TypeError(f"{type(self).__name__} cannot build connectivity")
        return structure_builder(ndim)


class CellProfilerDeclumpMethod(Enum):
    """Typed declumping modes that affect morphology backend geometry."""

    INTENSITY = "intensity"
    SHAPE = "shape"


class MorphologyBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Nominal morphology operations keyed by OpenHCS memory type."""

    __registry_config__ = CellProfilerBackendStrategyMixin.package_registry_config(
        "openhcs.processing.backends.cellprofiler.morphology_family"
    )


    @classmethod
    def for_memory_type(
        cls,
        memory_type: MemoryType = MemoryType.NUMPY,
        *,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        prefer_centrosome: bool = False,
    ) -> MorphologyBackendStrategy:
        if prefer_centrosome:
            if backend_provider not in (
                DEFAULT_CELLPROFILER_BACKEND_SELECTION,
                CellProfilerBackendProvider.CENTROSOME,
            ):
                raise ValueError(
                    f"prefer_centrosome=True conflicts with explicit backend_provider={backend_provider!r}"
                )
            backend_provider = CellProfilerBackendProvider.CENTROSOME
        return super().for_memory_type(memory_type, backend_provider=backend_provider)

    @classmethod
    def for_callable(
        cls,
        func: object,
        *,
        backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
        prefer_centrosome: bool = False,
    ) -> MorphologyBackendStrategy:
        if prefer_centrosome:
            if backend_provider not in (
                DEFAULT_CELLPROFILER_BACKEND_SELECTION,
                CellProfilerBackendProvider.CENTROSOME,
            ):
                raise ValueError(
                    f"prefer_centrosome=True conflicts with explicit backend_provider={backend_provider!r}"
                )
            backend_provider = CellProfilerBackendProvider.CENTROSOME
        return super().for_callable(func, backend_provider=backend_provider)

    @abstractmethod
    def connected_components(
        self, mask: np.ndarray, *, connectivity: int = 2
    ) -> tuple[np.ndarray, int]:
        """Label foreground components in a binary 2-D mask."""

    @abstractmethod
    def label_equal_values(self, values: np.ndarray) -> np.ndarray:
        """Label equal nonzero values with full trailing spatial connectivity."""

    @abstractmethod
    def disk_footprint(self, radius: float) -> np.ndarray:
        """Return a 2-D disk footprint."""

    @abstractmethod
    def declumping_suppression_footprint(
        self,
        suppress_size: float,
        *,
        min_diameter: float,
        declump_method: CellProfilerDeclumpMethod,
    ) -> np.ndarray:
        """Return the local-maxima suppression footprint for declumping."""

    @abstractmethod
    def grayscale_opening(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        """Return grayscale morphological opening for a 2-D image."""

    @abstractmethod
    def grayscale_closing(self, image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
        """Return grayscale morphological closing for a 2-D image."""

    @abstractmethod
    def erode_labeled_objects(
        self, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        """Erode labeled objects while preserving label identities."""

    @abstractmethod
    def block_labels(
        self, image_shape: tuple[int, int], block_size: int
    ) -> tuple[np.ndarray, np.ndarray]:
        """Partition a 2-D plane into square block labels."""

    @abstractmethod
    def blockwise_minimum(
        self, image: np.ndarray, block_size: int
    ) -> np.ndarray:
        """Broadcast the unmasked minimum of each CellProfiler block to its pixels."""

    @abstractmethod
    def blockwise_minimum_masked(
        self, image: np.ndarray, mask: np.ndarray, block_size: int
    ) -> np.ndarray:
        """Broadcast the masked minimum of each CellProfiler block to its pixels."""

    @abstractmethod
    def fix_labeled_result(self, values: np.ndarray) -> np.ndarray:
        """Normalize scipy.ndimage labeled reductions to an ndarray."""

    @abstractmethod
    def fill_labeled_holes(
        self,
        labels: np.ndarray,
        *,
        mask: np.ndarray | None = None,
        size_predicate: HolePredicate | None = None,
    ) -> np.ndarray:
        """Fill enclosed background components."""

    @abstractmethod
    def fill_labeled_holes_below_size(
        self, labels: np.ndarray, maximum_hole_size: int
    ) -> np.ndarray:
        """Fill enclosed background components smaller than a size limit."""

    @abstractmethod
    def local_maxima_by_label(
        self, image: np.ndarray, labels: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        """Find local maxima independently within each positive label."""

    @abstractmethod
    def smooth_image_for_declumping(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod = CellProfilerDeclumpMethod.SHAPE,
        suppress_size: float | None = None,
        min_diameter: float | None = None,
    ) -> np.ndarray:
        """Smooth an image using CP's mask-corrected declumping convention."""

    def declumping_smoothing_kernel(
        self,
        filter_size: float,
        *,
        declump_method: CellProfilerDeclumpMethod = CellProfilerDeclumpMethod.SHAPE,
        suppress_size: float | None = None,
        min_diameter: float | None = None,
    ) -> np.ndarray:
        """Return the CP Gaussian kernel used for declumping smoothing."""
        if filter_size == 0:
            return np.empty((0,), dtype=np.float64)
        sigma_divisor = _declumping_smoothing_sigma_divisor(
            declump_method=declump_method,
            suppress_size=suppress_size,
            min_diameter=min_diameter,
        )
        sigma = float(filter_size) / sigma_divisor
        half_width = max(int(float(filter_size) / 2.0), 1)
        offsets = np.arange(-half_width, half_width + 1, dtype=np.float64)
        kernel = (
            1.0 / np.sqrt(2.0 * np.pi) / sigma * np.exp(-0.5 * offsets**2 / sigma**2)
        )
        return np.ascontiguousarray(kernel, dtype=np.float64)

    @abstractmethod
    def convex_hull_image(self, mask: np.ndarray) -> np.ndarray:
        """Return the binary convex hull of a 2-D mask."""

    @abstractmethod
    def declumping_seed_points(
        self,
        image: np.ndarray,
        labels: np.ndarray,
        footprint: np.ndarray,
        image_resize_factor: float,
    ) -> np.ndarray:
        """Find CellProfiler-compatible declumping seed points."""

    @abstractmethod
    def shrink_components_to_seed_points(self, mask: np.ndarray) -> np.ndarray:
        """Represent each connected component by one seed point."""

    @abstractmethod
    def relabel_sequential(self, labels: np.ndarray) -> tuple[np.ndarray, int]:
        """Compact positive labels to 1..N."""


def _declumping_smoothing_sigma_divisor(
    *,
    declump_method: CellProfilerDeclumpMethod,
    suppress_size: float | None,
    min_diameter: float | None,
) -> float:
    return 2.35


class BinaryShrinkPatternAlgebra:
    """Owns the 3x3 bit-pattern algebra used by binary shrink lookup tables."""

    @staticmethod
    def pattern_center(index: int) -> bool:
        return bool(index & 16)

    @classmethod
    def component_count(cls, index: int) -> int:
        pattern = cls.pattern_of(index)
        visited = np.zeros((3, 3), dtype=bool)
        components = 0
        for row in range(3):
            for col in range(3):
                if not pattern[row, col] or visited[row, col]:
                    continue
                components += 1
                stack: list[tuple[int, int]] = [(row, col)]
                visited[row, col] = True
                while stack:
                    current_row, current_col = stack.pop()
                    for delta_row, delta_col in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                        next_row = current_row + delta_row
                        next_col = current_col + delta_col
                        if not (0 <= next_row < 3 and 0 <= next_col < 3):
                            continue
                        if (
                            visited[next_row, next_col]
                            or not pattern[next_row, next_col]
                        ):
                            continue
                        visited[next_row, next_col] = True
                        stack.append((next_row, next_col))
        return components

    @staticmethod
    def pattern_of(index: int) -> np.ndarray:
        pattern = np.zeros((3, 3), dtype=bool)
        bit = 1
        for row in range(3):
            for col in range(3):
                pattern[row, col] = bool(index & bit)
                bit <<= 1
        return pattern

    @staticmethod
    def index_of(pattern: np.ndarray) -> int:
        index = 0
        bit = 1
        for row in range(3):
            for col in range(3):
                if pattern[row, col]:
                    index += bit
                bit <<= 1
        return index

    @staticmethod
    def make_table(value: bool, pattern: np.ndarray, care: np.ndarray) -> np.ndarray:
        table = np.empty(512, dtype=np.bool_)
        for index in range(512):
            matches = True
            bit = 1
            for row in range(3):
                for col in range(3):
                    if care[row, col] and bool(index & bit) != bool(pattern[row, col]):
                        matches = False
                        break
                    bit <<= 1
                if not matches:
                    break
            table[index] = value if matches else not value
        return table


@dataclass(frozen=True)
class FootprintOffsetDimensionPolicy:
    """Allowed footprint dimensionality and failure message for offset tables."""

    supported_dimensions: tuple[int, ...]
    message: str

    def validate(self, footprint: np.ndarray) -> None:
        if footprint.ndim not in self.supported_dimensions:
            raise NotImplementedError(self.message)


FOOTPRINT_OFFSET_2D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2,),
    message="CellProfiler-compatible morphology currently supports 2-D footprints.",
)


FOOTPRINT_OFFSET_2D_OR_3D_POLICY = FootprintOffsetDimensionPolicy(
    supported_dimensions=(2, 3),
    message="CellProfiler-compatible morphology currently supports 2-D and 3-D footprints.",
)


@dataclass(frozen=True)
class FootprintOffsetTable:
    """Centered footprint geometry for native and Numba morphology kernels."""

    offsets: np.ndarray

    @classmethod
    def from_footprint(
        cls, footprint: np.ndarray, *, dimension_policy: FootprintOffsetDimensionPolicy
    ) -> FootprintOffsetTable:
        footprint_array = np.asarray(footprint, dtype=bool)
        dimension_policy.validate(footprint_array)
        center = np.asarray(footprint_array.shape, dtype=np.int64) // 2
        coords = np.argwhere(footprint_array).astype(np.int64)
        return cls(np.ascontiguousarray(coords - center))

    @property
    def y_offsets(self) -> np.ndarray:
        return self.offsets[:, 0]

    @property
    def x_offsets(self) -> np.ndarray:
        return self.offsets[:, 1]

    def horizontal_spans(self) -> tuple[tuple[int, int, int], ...]:
        """Group adjacent offsets into exact inclusive horizontal intervals."""
        spans: list[tuple[int, int, int]] = []
        for y, x in self.offsets:
            y, x = int(y), int(x)
            if spans and spans[-1][0] == y and spans[-1][2] + 1 == x:
                row, first, _ = spans[-1]
                spans[-1] = (row, first, x)
            else:
                spans.append((y, x, x))
        return tuple(spans)

    def grayscale_extremum(
        self, image: np.ndarray, *, maximum: bool
    ) -> np.ndarray:
        """Reduce the exact union of spans, sharing each horizontal window."""
        from scipy.ndimage import maximum_filter1d, minimum_filter1d

        spans = self.horizontal_spans()
        left = max(0, -min(first for _, first, _ in spans))
        right = max(0, max(last for _, _, last in spans))
        padding = [(0, 0)] * image.ndim
        padding[-1] = (left, right)
        # All selected windows lie within this native half-sample reflected
        # extension, including interval centers outside the original image.
        padded = np.pad(image, padding, mode="symmetric")
        filter_operation = maximum_filter1d if maximum else minimum_filter1d
        lengths = sorted({last - first + 1 for _, first, last in spans})
        horizontal = np.empty_like(padded)
        height, width = image.shape[-2:]
        combine = np.maximum if maximum else np.minimum
        output = None
        for length in lengths:
            filter_operation(
                padded, size=length, axis=-1, mode="reflect", output=horizontal
            )
            for row_offset, first, last in spans:
                if last - first + 1 != length:
                    continue
                rows = (np.arange(height) + row_offset) % (2 * height)
                rows = np.where(rows < height, rows, 2 * height - rows - 1)
                center = left + first + length // 2
                values = np.take(
                    horizontal[..., center : center + width], rows, axis=-2
                )
                if output is None:
                    output = values
                else:
                    combine(output, values, out=output)
        return output
