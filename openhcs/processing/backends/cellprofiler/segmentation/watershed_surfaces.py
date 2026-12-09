from __future__ import annotations

import logging
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.core.payload.runtime_profile import RuntimeProfileLogger
from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.segmentation.watershed_distance_markers import CellProfiler4DistanceMarkerBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.watershed_inputs import (
    WatershedInputs,
    watershed_xy_downsample_factors,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedMethod,
    WatershedParameters,
)


logger = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class WatershedSegmentationSurface:
    watershed_input_image: np.ndarray
    seed_image: np.ndarray | None
    distance_image: np.ndarray | None
    markers: np.ndarray

    def labels(
        self,
        mask: np.ndarray,
        *,
        connectivity: int | np.ndarray = 1,
        compactness: float = 0.0,
        watershed_line: bool = False,
    ) -> np.ndarray:
        """Flood this surface, preserving the native ordering of equal costs."""
        from skimage.segmentation import watershed
        from skimage.morphology._util import (
            _offsets_to_raveled_neighbors,
            _validate_connectivity,
        )

        image = np.asarray(self.watershed_input_image)
        markers = np.asarray(self.markers)
        mask_array = np.asarray(mask, dtype=bool)
        eligible = (
            compactness == 0.0
            and not watershed_line
            and image.ndim > 0
            and image.dtype.kind in "biuf"
            and np.can_cast(image.dtype, np.float64, casting="safe")
            and markers.dtype.kind in "iu"
            and markers.dtype.isnative
            and image.shape == markers.shape == mask_array.shape
        )
        if eligible:
            values = image[mask_array]
            eligible = not values.size or (
                np.isfinite(values).all() and np.all(values == values[0])
            )
        if eligible:
            masked_markers = markers * mask_array
            if not np.can_cast(markers.dtype, np.int32, casting="safe"):
                label_range = np.iinfo(np.int32)
                eligible = (
                    masked_markers.min(initial=0) >= label_range.min
                    and masked_markers.max(initial=0) <= label_range.max
                )
        if eligible:
            mask_count = int(np.count_nonzero(mask_array))
            seed_count = int(np.count_nonzero(masked_markers))
            eligible = mask_count - seed_count + 1 <= np.iinfo(np.int32).max
        if not eligible:
            return watershed(
                self.watershed_input_image,
                self.markers,
                mask=mask,
                connectivity=connectivity,
                compactness=compactness,
                watershed_line=watershed_line,
            )
        structure, center = _validate_connectivity(image.ndim, connectivity, None)
        pad_width = [(int(p), int(p)) for p in center]
        output = np.pad(masked_markers.astype(np.int32, copy=False), pad_width)
        padded_mask = np.pad(mask_array, pad_width).ravel()
        offsets = _offsets_to_raveled_neighbors(output.shape, structure, center=center)
        seeds = np.flatnonzero(output)
        _constant_surface_watershed_numba(
            output.ravel(), padded_mask, offsets, seeds, mask_count
        )
        crop = tuple(slice(int(p), int(p) + n) for p, n in zip(center, image.shape))
        return output[crop].astype(markers.dtype, order="C", copy=True)


def watershed_resize_labels(
    labels: np.ndarray,
    output_shape: tuple[int, ...],
) -> np.ndarray:
    """Resize labels exactly while avoiding redundant integer conversions."""
    from skimage.transform import resize

    resized = resize(
        labels,
        output_shape,
        mode="edge",
        order=0,
        preserve_range=True,
    )
    if not np.issubdtype(resized.dtype, np.integer):
        np.rint(resized, out=resized)
    return resized.astype(np.uint16, copy=False)


def watershed_profile_enabled() -> bool:
    return RuntimeProfileLogger.enabled()


def log_watershed_profile(label: str, seconds: float, **fields: object) -> None:
    RuntimeProfileLogger.log(logger, label, seconds, **fields)


@dataclass(frozen=True)
class WatershedProfiler:
    """Bound profiler for CellProfiler watershed execution phases."""

    def record(self, label: str, started_at: float, **fields: object) -> None:
        log_watershed_profile(label, time.perf_counter() - started_at, **fields)

    def record_factor(
        self, label: str, started_at: float, factor: int, **fields: object
    ) -> None:
        self.record(label, started_at, factor=factor, **fields)

    def record_method(
        self, label: str, started_at: float, method: WatershedMethod, **fields: object
    ) -> None:
        self.record(label, started_at, method=method.value, **fields)


@dataclass(frozen=True, slots=True)
class WatershedFactorProfiler:
    """Profiler projection for a watershed phase family sharing one factor."""

    profiler: WatershedProfiler
    factor: int
    ndim: int

    def record(self, label: str, started_at: float, **fields: object) -> None:
        self.profiler.record(label, started_at, factor=self.factor, **fields)

    def record_downsample(self, label: str, started_at: float) -> None:
        self.record(label, started_at, ndim=self.ndim)


class CellProfiler4InitialWatershedStrategy(
    EnumKeyedStrategyMixin[WatershedMethod], ABC, metaclass=AutoRegisterMeta
):
    """Build the CP4 module's initial watershed labels before advanced refinement."""


    @abstractmethod
    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return the initial labels and the image-domain mask source."""


class CellProfiler4DistanceInitialWatershedStrategy(
    CellProfiler4InitialWatershedStrategy
):
    strategy_key = WatershedMethod.DISTANCE

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        image = inputs.image
        import mahotas
        import scipy.ndimage
        import skimage.filters
        import skimage.transform

        profiler = WatershedProfiler()
        factor_profiler = WatershedFactorProfiler(
            profiler=profiler, factor=parameters.downsample, ndim=image.ndim
        )
        total_started_at = time.perf_counter()
        input_shape = image.shape
        factor = parameters.downsample
        x_data = image
        if factor > 1:
            phase_started_at = time.perf_counter()
            factors = watershed_xy_downsample_factors(image.ndim, factor)
            x_data = skimage.transform.downscale_local_mean(x_data, factors)
            factor_profiler.record_downsample(
                "watershed_cp4_distance_downsample", phase_started_at
            )
        phase_started_at = time.perf_counter()
        threshold = skimage.filters.threshold_otsu(x_data)
        x_data = x_data > threshold
        factor_profiler.record("watershed_cp4_distance_threshold", phase_started_at)
        phase_started_at = time.perf_counter()
        distance = scipy.ndimage.distance_transform_edt(x_data)
        factor_profiler.record("watershed_cp4_distance_edt", phase_started_at)
        phase_started_at = time.perf_counter()
        distance = mahotas.stretch(distance)
        surface = distance.max() - distance
        factor_profiler.record("watershed_cp4_distance_surface", phase_started_at)
        phase_started_at = time.perf_counter()
        peak_footprint = np.ones((parameters.footprint,) * image.ndim)
        seed_connectivity = np.ones((16,) * image.ndim)
        seed_markers, marker_count, _peaks = (
            CellProfiler4DistanceMarkerBackendStrategy.for_memory_type(
                MemoryType.NUMPY
            ).distance_markers(distance, peak_footprint, seed_connectivity)
        )
        factor_profiler.record(
            "watershed_cp4_distance_markers", phase_started_at, seeds=marker_count
        )
        phase_started_at = time.perf_counter()
        y_data = mahotas.cwatershed(surface, seed_markers)
        y_data *= x_data
        factor_profiler.record("watershed_cp4_distance_cwatershed", phase_started_at)
        if factor > 1:
            phase_started_at = time.perf_counter()
            y_data = watershed_resize_labels(y_data, input_shape)
            x_data = image > threshold
            factor_profiler.record("watershed_cp4_distance_upsample", phase_started_at)
        factor_profiler.record("watershed_cp4_distance_initial_total", total_started_at)
        return (y_data, x_data)


class CellProfiler4MarkerInitialWatershedStrategy(
    CellProfiler4InitialWatershedStrategy
):
    strategy_key = WatershedMethod.MARKERS

    def labels(
        self,
        inputs: WatershedInputs,
        parameters: WatershedParameters,
    ) -> tuple[np.ndarray, np.ndarray]:
        markers_array = inputs.required_markers(
            "CellProfiler 4 marker watershed requires markers."
        )
        if parameters.compactness != 0.0:
            raise NotImplementedError(
                "CellProfiler 4 marker watershed compactness requires legacy compact watershed semantics."
            )
        if parameters.watershed_line:
            raise NotImplementedError(
                "CellProfiler 4 marker watershed lines require legacy watershed-line semantics."
            )
        image = inputs.image
        image_array = np.asarray(image)
        mask_array = inputs.mask
        if (
            np.issubdtype(markers_array.dtype, np.integer)
            and markers_array.shape == image_array.shape == mask_array.shape
            and not np.any(mask_array)
        ):
            return (
                np.zeros(markers_array.shape, dtype=markers_array.dtype),
                image,
            )
        y_data = WatershedSegmentationSurface(
            image_array, None, None, markers_array
        ).labels(
            mask_array,
            connectivity=parameters.connectivity,
            compactness=parameters.compactness,
            watershed_line=parameters.watershed_line,
        )
        return (y_data, image)


@njit(cache=True, nogil=True)
def _constant_surface_watershed_numba(
    output: np.ndarray,
    mask: np.ndarray,
    offsets: np.ndarray,
    seeds: np.ndarray,
    capacity: int,
) -> None:
    """Keep native seed ties, then flood the unique positive ages in FIFO order."""
    nodes = np.empty(capacity, np.intp)
    ages = np.empty(capacity, np.int64)
    queue = np.empty(capacity - seeds.size, np.intp)
    size = seeds.size
    for index in range(size):
        nodes[index] = seeds[index]
        ages[index] = 0
    tail = 0
    # Nonseed admissions must remain in the heap until every age-zero seed
    # has popped: they affect last-slot root replacement and equal-seed ties.
    for seed_number in range(seeds.size):
        node = nodes[0]
        size -= 1
        if size:
            nodes[0] = nodes[size]
            ages[0] = ages[size]
            parent = 0
            while True:
                left = parent * 2 + 1
                if left >= size:
                    break
                smallest = parent
                if ages[left] < ages[parent]:
                    smallest = left
                right = left + 1
                if right < size and ages[right] < ages[smallest]:
                    smallest = right
                if smallest == parent:
                    break
                nodes[parent], nodes[smallest] = nodes[smallest], nodes[parent]
                ages[parent], ages[smallest] = ages[smallest], ages[parent]
                parent = smallest
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            age = tail + 2
            tail += 1
            child = size
            nodes[child] = neighbor
            ages[child] = age
            size += 1
            while child > 0:
                parent = (child + 1) // 2 - 1
                if ages[child] >= ages[parent]:
                    break
                nodes[parent], nodes[child] = nodes[child], nodes[parent]
                ages[parent], ages[child] = ages[child], ages[parent]
                child = parent
    # Native positive ages are unique and increase at admission. Its remaining
    # heap therefore pops in the same order as this queue, including new nodes.
    head = 0
    while head < tail:
        node = queue[head]
        head += 1
        for offset in offsets:
            neighbor = node + offset
            if not mask[neighbor] or output[neighbor] != 0:
                continue
            output[neighbor] = output[node]
            queue[tail] = neighbor
            tail += 1
