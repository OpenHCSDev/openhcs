from __future__ import annotations

import logging
import time
from dataclasses import dataclass

import numpy as np
from arraybridge.types import MemoryType
from arraypipe.payload.runtime_profile import RuntimePhaseProfiler, RuntimeProfileLogger
from arraypipe.util.numba_runtime import njit

from abc import abstractmethod
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.segmentation.watershed_legacy_backend import NDIMAGE_CONSTANT_MODE
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
import scipy.ndimage
from openhcs.processing.backends.cellprofiler.segmentation.watershed_inputs import (
    WatershedInputs,
    watershed_xy_downsample_factors,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed_types import (
    WatershedInvocationRequest,
)
from skimage.transform import resize
from skimage.segmentation import watershed
from skimage.morphology._util import _offsets_to_raveled_neighbors
from skimage.morphology._util import _validate_connectivity
import skimage.filters
import skimage.transform


class CellProfiler4DistanceMarkerBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Build CellProfiler 4 distance-watershed markers through a typed backend."""


    @abstractmethod
    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:
        """Return seed markers, marker count, and the regional-maxima mask."""

class MahotasCellProfiler4DistanceMarkerBackendStrategy(
    NativeNumpyBackend, CellProfiler4DistanceMarkerBackendStrategy
):
    """Reference CellProfiler 4 marker backend."""
    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:
        import mahotas

        peaks = mahotas.regmax(distance, peak_footprint)
        seed_markers, marker_count = mahotas.label(peaks, seed_connectivity)
        return (seed_markers, int(marker_count), peaks)

class NumbaCellProfiler4DistanceMarkerBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfiler4DistanceMarkerBackendStrategy,
):
    """Exact numba backend for CellProfiler 4 regional-maxima markers."""

    def distance_markers(
        self,
        distance: np.ndarray,
        peak_footprint: np.ndarray,
        seed_connectivity: np.ndarray,
    ) -> tuple[np.ndarray, int, np.ndarray]:

        distance_array = np.ascontiguousarray(distance)
        peak_footprint_array = np.asarray(peak_footprint, dtype=bool)
        if distance_array.ndim != 3 or peak_footprint_array.ndim != 3:
            return MahotasCellProfiler4DistanceMarkerBackendStrategy().distance_markers(
                distance_array, peak_footprint_array, seed_connectivity
            )
        local_maxima = (
            distance_array
            == scipy.ndimage.maximum_filter(
                distance_array,
                footprint=peak_footprint_array,
                mode=NDIMAGE_CONSTANT_MODE,
                cval=0,
            )
        ) & (distance_array > 0)
        peaks = _cellprofiler4_regional_maxima_from_candidates_3d_numba(
            distance_array,
            np.ascontiguousarray(local_maxima),
            _footprint_offsets_3d(peak_footprint_array),
        )
        sparse_markers = _sparse_connected_peak_markers_3d(peaks, seed_connectivity)
        if sparse_markers is not None:
            seed_markers, marker_count = sparse_markers
            return (seed_markers, marker_count, peaks)
        import mahotas

        seed_markers, marker_count = mahotas.label(peaks, seed_connectivity)
        return (seed_markers, int(marker_count), peaks)

    def prepare_backend(self) -> None:
        distance = np.zeros((8, 16, 16), dtype=np.uint8)
        distance[2:6, 4:12, 4:12] = 1
        distance[3:5, 6:10, 6:10] = 2
        footprint = np.ones((4, 4, 4), dtype=bool)
        connectivity = np.ones((4, 4, 4), dtype=bool)
        self.distance_markers(distance, footprint, connectivity)

def _sparse_connected_peak_markers_3d(
    peaks: np.ndarray, seed_connectivity: np.ndarray
) -> tuple[np.ndarray, int] | None:
    """Label sparse 3-D peak masks under dense CellProfiler seed connectivity."""
    peaks_array = np.ascontiguousarray(peaks, dtype=bool)
    connectivity_array = np.asarray(seed_connectivity, dtype=bool)
    if peaks_array.ndim != 3 or connectivity_array.ndim != 3:
        return None
    if not bool(np.all(connectivity_array)):
        return None
    coords = np.ascontiguousarray(np.argwhere(peaks_array), dtype=np.int64)
    return _sparse_connected_peak_markers_3d_numba(
        coords,
        int(peaks_array.shape[0]),
        int(peaks_array.shape[1]),
        int(peaks_array.shape[2]),
        int(connectivity_array.shape[0]) // 2,
        int(connectivity_array.shape[1]) // 2,
        int(connectivity_array.shape[2]) // 2,
    )

@njit(cache=True)
def _sparse_connected_peak_markers_3d_numba(
    coords: np.ndarray,
    z_count: int,
    y_count: int,
    x_count: int,
    radius_z: int,
    radius_y: int,
    radius_x: int,
) -> tuple[np.ndarray, int]:
    labels = np.zeros((z_count, y_count, x_count), dtype=np.int32)
    point_count = coords.shape[0]
    if point_count == 0:
        return (labels, 0)
    parents = np.empty(point_count, dtype=np.int64)
    for index in range(point_count):
        parents[index] = index
    for left in range(point_count):
        left_root = _sparse_peak_find_root(parents, left)
        left_z = coords[left, 0]
        left_y = coords[left, 1]
        left_x = coords[left, 2]
        for right in range(left + 1, point_count):
            delta_z = left_z - coords[right, 0]
            if delta_z < 0:
                delta_z = -delta_z
            if delta_z > radius_z:
                continue
            delta_y = left_y - coords[right, 1]
            if delta_y < 0:
                delta_y = -delta_y
            if delta_y > radius_y:
                continue
            delta_x = left_x - coords[right, 2]
            if delta_x < 0:
                delta_x = -delta_x
            if delta_x > radius_x:
                continue
            right_root = _sparse_peak_find_root(parents, right)
            if left_root != right_root:
                parents[right_root] = left_root
    root_labels = np.zeros(point_count, dtype=np.int32)
    label_count = 0
    for index in range(point_count):
        root = _sparse_peak_find_root(parents, index)
        label = root_labels[root]
        if label == 0:
            label_count += 1
            label = label_count
            root_labels[root] = label
        labels[coords[index, 0], coords[index, 1], coords[index, 2]] = label
    return (labels, label_count)

@njit(cache=True)
def _sparse_peak_find_root(parents: np.ndarray, index: int) -> int:
    root = index
    while parents[root] != root:
        root = parents[root]
    while parents[index] != index:
        parent = parents[index]
        parents[index] = root
        index = parent
    return root

def _footprint_offsets_3d(footprint: np.ndarray) -> np.ndarray:
    center = np.asarray(footprint.shape, dtype=np.int64) // 2
    offsets = np.argwhere(footprint).astype(np.int64) - center
    return np.ascontiguousarray(offsets[np.any(offsets != 0, axis=1)])

@njit(cache=True)
def _cellprofiler4_regional_maxima_from_candidates_3d_numba(
    image: np.ndarray, candidates: np.ndarray, offsets: np.ndarray
) -> np.ndarray:
    z_size, y_size, x_size = image.shape
    voxel_count = image.size
    visited = np.zeros(voxel_count, np.uint8)
    output = np.zeros(image.shape, np.bool_)
    stack = np.empty(voxel_count, np.int64)
    component = np.empty(voxel_count, np.int64)
    plane_size = y_size * x_size
    for start_index in range(voxel_count):
        z_start = start_index // plane_size
        start_remainder = start_index - z_start * plane_size
        y_start = start_remainder // x_size
        x_start = start_remainder - y_start * x_size
        if not candidates[z_start, y_start, x_start] or visited[start_index]:
            continue
        value = image[z_start, y_start, x_start]
        visited[start_index] = 1
        stack_size = 1
        stack[0] = start_index
        component_size = 0
        has_higher_neighbor = False
        while stack_size > 0:
            stack_size -= 1
            index = stack[stack_size]
            component[component_size] = index
            component_size += 1
            z_index = index // plane_size
            remainder = index - z_index * plane_size
            y_index = remainder // x_size
            x_index = remainder - y_index * x_size
            for offset_index in range(offsets.shape[0]):
                z_neighbor = z_index + offsets[offset_index, 0]
                y_neighbor = y_index + offsets[offset_index, 1]
                x_neighbor = x_index + offsets[offset_index, 2]
                if (
                    z_neighbor < 0
                    or y_neighbor < 0
                    or x_neighbor < 0
                    or (z_neighbor >= z_size)
                    or (y_neighbor >= y_size)
                    or (x_neighbor >= x_size)
                ):
                    continue
                neighbor_value = image[z_neighbor, y_neighbor, x_neighbor]
                if neighbor_value > value:
                    has_higher_neighbor = True
                elif neighbor_value == value:
                    neighbor_index = (
                        z_neighbor * plane_size + y_neighbor * x_size + x_neighbor
                    )
                    if not visited[neighbor_index]:
                        visited[neighbor_index] = 1
                        stack[stack_size] = neighbor_index
                        stack_size += 1
        if not has_higher_neighbor:
            for component_index in range(component_size):
                index = component[component_index]
                z_index = index // plane_size
                remainder = index - z_index * plane_size
                y_index = remainder // x_size
                x_index = remainder - y_index * x_size
                output[z_index, y_index, x_index] = True
    return output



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


def log_watershed_profile(label: str, seconds: float, **fields: object) -> None:
    RuntimeProfileLogger.log(logger, label, seconds, **fields)


@dataclass(frozen=True)
class WatershedProfiler(RuntimePhaseProfiler):
    """Bound profiler for CellProfiler watershed execution phases."""

    def record(self, label: str, started_at: float, **fields: object) -> None:
        log_watershed_profile(label, time.perf_counter() - started_at, **fields)


def cp4_distance_initial_watershed_labels(
    inputs: WatershedInputs,
    parameters: WatershedInvocationRequest,
) -> tuple[np.ndarray, np.ndarray]:
    """Build CP4 distance-method initial watershed labels before refinement."""
    image = inputs.image
    import mahotas

    profiler = WatershedProfiler()
    total_started_at = time.perf_counter()
    input_shape = image.shape
    factor = parameters.downsample
    x_data = image
    if factor > 1:
        phase_started_at = time.perf_counter()
        factors = watershed_xy_downsample_factors(image.ndim, factor)
        x_data = skimage.transform.downscale_local_mean(x_data, factors)
        profiler.record(
            "watershed_cp4_distance_downsample",
            phase_started_at,
            factor=factor,
            ndim=image.ndim,
        )
    phase_started_at = time.perf_counter()
    threshold = skimage.filters.threshold_otsu(x_data)
    x_data = x_data > threshold
    profiler.record("watershed_cp4_distance_threshold", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    distance = scipy.ndimage.distance_transform_edt(x_data)
    profiler.record("watershed_cp4_distance_edt", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    distance = mahotas.stretch(distance)
    surface = distance.max() - distance
    profiler.record("watershed_cp4_distance_surface", phase_started_at, factor=factor)
    phase_started_at = time.perf_counter()
    peak_footprint = np.ones((parameters.footprint,) * image.ndim)
    seed_connectivity = np.ones((16,) * image.ndim)
    seed_markers, marker_count, _peaks = (
        CellProfiler4DistanceMarkerBackendStrategy.for_memory_type(
            MemoryType.NUMPY
        ).distance_markers(distance, peak_footprint, seed_connectivity)
    )
    profiler.record(
        "watershed_cp4_distance_markers",
        phase_started_at,
        factor=factor,
        seeds=marker_count,
    )
    phase_started_at = time.perf_counter()
    y_data = mahotas.cwatershed(surface, seed_markers)
    y_data *= x_data
    profiler.record("watershed_cp4_distance_cwatershed", phase_started_at, factor=factor)
    if factor > 1:
        phase_started_at = time.perf_counter()
        y_data = watershed_resize_labels(y_data, input_shape)
        x_data = image > threshold
        profiler.record("watershed_cp4_distance_upsample", phase_started_at, factor=factor)
    profiler.record("watershed_cp4_distance_initial_total", total_started_at, factor=factor)
    return (y_data, x_data)


def cp4_marker_initial_watershed_labels(
    inputs: WatershedInputs,
    parameters: WatershedInvocationRequest,
) -> tuple[np.ndarray, np.ndarray]:
    """Build CP4 marker-method initial watershed labels before refinement."""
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
    if not np.any(mask_array) and np.issubdtype(markers_array.dtype, np.integer):
        if markers_array.shape == image_array.shape == mask_array.shape:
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
