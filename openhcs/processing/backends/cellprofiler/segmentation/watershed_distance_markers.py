from __future__ import annotations

from abc import abstractmethod

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.segmentation.watershed_legacy_backend import NDIMAGE_CONSTANT_MODE
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)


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
        import scipy.ndimage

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
