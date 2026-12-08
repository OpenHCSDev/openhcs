"""Numba-accelerated neighbor topology backend strategies and kernels."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.constants.constants import MemoryType
from openhcs.core.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from openhcs.processing.backends.cellprofiler.segmentation.neighbors_numba_kernels import (
    _closest_neighbors_numba,
    _footprint_offsets,
    _measure_neighbor_topology_numba,
    _perimeter_counts_numba,
    _variant_numbers_for_final_labels_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)


def variant_numbers_for_final_labels(
    final_labels: np.ndarray,
    variant_labels: np.ndarray,
    *,
    neighbor_backend: NeighborTopologyBackendStrategy | None = None,
) -> np.ndarray:
    """Map each final object ID to the corresponding variant object ID."""
    backend = neighbor_backend or neighbor_topology_backend()
    return backend.variant_numbers_for_final_labels(final_labels, variant_labels)


@dataclass(frozen=True, slots=True)
class NeighborTopologyArrays:
    """Per-variant-object neighbor topology measurements and directed edges."""

    neighbor_count: np.ndarray
    touching_pixel_count: np.ndarray
    source_variant_numbers: np.ndarray
    target_variant_numbers: np.ndarray

    def relationship_payload(
        self,
        object_numbers: np.ndarray,
        neighbor_numbers: np.ndarray,
        *,
        slice_index: int,
    ) -> DirectedObjectRelationshipPayload:
        """Map variant-label adjacency back to final object numbering."""

        source_variant_count = max(
            (
                int(self.source_variant_numbers.max())
                if self.source_variant_numbers.size
                else 0
            ),
            int(object_numbers.max()) if object_numbers.size else 0,
        )
        target_variant_count = max(
            (
                int(self.target_variant_numbers.max())
                if self.target_variant_numbers.size
                else 0
            ),
            int(neighbor_numbers.max()) if neighbor_numbers.size else 0,
        )
        source_by_variant = np.zeros(source_variant_count + 1, dtype=np.int64)
        target_by_variant = np.zeros(target_variant_count + 1, dtype=np.int64)
        for final_number, variant_number in enumerate(object_numbers, start=1):
            if 0 < variant_number < source_by_variant.size:
                source_by_variant[int(variant_number)] = final_number
        for final_number, variant_number in enumerate(neighbor_numbers, start=1):
            if 0 < variant_number < target_by_variant.size:
                target_by_variant[int(variant_number)] = final_number
        source_ids = source_by_variant[self.source_variant_numbers]
        target_ids = target_by_variant[self.target_variant_numbers]
        valid_pairs = (source_ids > 0) & (target_ids > 0)
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(int(source_id) for source_id in source_ids[valid_pairs]),
            target_ids=tuple(int(target_id) for target_id in target_ids[valid_pairs]),
            slice_indices=(int(slice_index),) * int(np.count_nonzero(valid_pairs)),
            slice_count=int(slice_index) + 1,
        )


@dataclass(frozen=True, slots=True)
class NeighborClosestArrays:
    """Dense nearest-neighbor vectors and final object IDs."""

    first_x_vector: np.ndarray
    first_y_vector: np.ndarray
    second_x_vector: np.ndarray
    second_y_vector: np.ndarray
    angle_between_neighbors: np.ndarray
    final_first_object_number: np.ndarray
    final_second_object_number: np.ndarray


class NeighborTopologyBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Neighbor topology operations keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def measure_topology(
        self,
        working_labels: np.ndarray,
        neighbor_working_labels: np.ndarray,
        perimeter_outlines: np.ndarray,
        object_numbers: np.ndarray,
        *,
        distance: int,
        neighbors_are_same_objects: bool,
        footprint: np.ndarray,
        touching_footprint: np.ndarray,
        variant_object_count: int,
        variant_neighbor_count: int,
    ) -> NeighborTopologyArrays:
        """Return neighbor counts, touching-pixel counts, and directed edges."""

    @abstractmethod
    def variant_numbers_for_final_labels(
        self, final_labels: np.ndarray, variant_labels: np.ndarray
    ) -> np.ndarray:
        """Map final object IDs to their dominant variant object ID."""

    @abstractmethod
    def perimeter_counts(
        self, perimeter_outlines: np.ndarray, *, variant_object_count: int
    ) -> np.ndarray:
        """Return per-object perimeter pixel counts."""

    @abstractmethod
    def closest_neighbors(
        self,
        object_centers: np.ndarray,
        neighbor_centers: np.ndarray,
        object_numbers: np.ndarray,
        neighbor_numbers: np.ndarray,
        final_has_pixels: np.ndarray,
        neighbor_has_pixels: np.ndarray,
        *,
        neighbors_are_same_objects: bool,
        variant_object_count: int,
        variant_neighbor_count: int,
        final_object_count: int,
    ) -> NeighborClosestArrays:
        """Return nearest-neighbor vectors and final object numbering."""


class NumbaNumpyNeighborTopologyBackendStrategy(NumbaNumpyDefaultBackend, NeighborTopologyBackendStrategy):
    """Numba-accelerated NumPy backend for neighbor topology."""
    def prepare_backend(self) -> None:
        working = np.array([[0, 1, 1], [0, 0, 2], [3, 0, 0]], dtype=np.int32)
        neighbor = np.array([[0, 1, 0], [2, 2, 0], [0, 3, 3]], dtype=np.int32)
        outline = (working > 0).astype(np.int32)
        object_numbers = np.array([1, 2, 3], dtype=np.int32)
        footprint = np.ones((3, 3), dtype=np.bool_)
        self.measure_topology(
            working,
            neighbor,
            outline,
            object_numbers,
            distance=1,
            neighbors_are_same_objects=False,
            footprint=footprint,
            touching_footprint=footprint,
            variant_object_count=3,
            variant_neighbor_count=3,
        )
        self.perimeter_counts(outline, variant_object_count=3)
        self.variant_numbers_for_final_labels(working, neighbor)
        self.closest_neighbors(
            np.array([[0.0, 0.0], [1.0, 1.0], [2.0, 2.0], [3.0, 3.0]]),
            np.array([[0.0, 0.0], [1.0, 2.0], [2.0, 1.0], [3.0, 2.0]]),
            object_numbers,
            object_numbers,
            np.ones(4, dtype=np.bool_),
            np.ones(4, dtype=np.bool_),
            neighbors_are_same_objects=False,
            variant_object_count=3,
            variant_neighbor_count=3,
            final_object_count=3,
        )

    def measure_topology(
        self,
        working_labels: np.ndarray,
        neighbor_working_labels: np.ndarray,
        perimeter_outlines: np.ndarray,
        object_numbers: np.ndarray,
        *,
        distance: int,
        neighbors_are_same_objects: bool,
        footprint: np.ndarray,
        touching_footprint: np.ndarray,
        variant_object_count: int,
        variant_neighbor_count: int,
    ) -> NeighborTopologyArrays:
        working_array = np.ascontiguousarray(working_labels, dtype=np.int32)
        neighbor_array = np.ascontiguousarray(neighbor_working_labels, dtype=np.int32)
        outline_array = np.ascontiguousarray(perimeter_outlines, dtype=np.int32)
        object_numbers_array = np.ascontiguousarray(object_numbers, dtype=np.int32)
        if any(
            array.ndim != 2 for array in (working_array, neighbor_array, outline_array)
        ):
            raise NotImplementedError(
                "CellProfiler neighbor topology requires projected 2-D label planes."
            )
        if neighbor_array.shape != working_array.shape:
            raise ValueError(
                f"Neighbor topology labels must share a shape; got {working_array.shape!r} and {neighbor_array.shape!r}."
            )
        measured_object_mask = np.zeros(int(variant_object_count) + 1, dtype=np.bool_)
        for object_number in object_numbers_array:
            if 0 < object_number <= int(variant_object_count):
                measured_object_mask[int(object_number)] = True
        offset_y, offset_x = _footprint_offsets(footprint)
        touching_offset_y, touching_offset_x = _footprint_offsets(touching_footprint)
        (
            neighbor_count,
            touching_pixel_count,
            source_variant_numbers,
            target_variant_numbers,
        ) = _measure_neighbor_topology_numba(
            working_array,
            neighbor_array,
            outline_array,
            measured_object_mask,
            offset_y,
            offset_x,
            touching_offset_y,
            touching_offset_x,
            bool(neighbors_are_same_objects),
            int(variant_object_count),
            int(variant_neighbor_count),
        )
        return NeighborTopologyArrays(
            neighbor_count=neighbor_count,
            touching_pixel_count=touching_pixel_count,
            source_variant_numbers=source_variant_numbers,
            target_variant_numbers=target_variant_numbers,
        )

    def variant_numbers_for_final_labels(
        self, final_labels: np.ndarray, variant_labels: np.ndarray
    ) -> np.ndarray:
        final_array = np.ascontiguousarray(final_labels, dtype=np.int32)
        variant_array = np.ascontiguousarray(variant_labels, dtype=np.int32)
        if final_array.shape != variant_array.shape:
            raise ValueError(
                f"Final and variant labels must share a shape; got {final_array.shape!r} and {variant_array.shape!r}."
            )
        final_count = int(final_array.max()) if final_array.size else 0
        variant_count = int(variant_array.max()) if variant_array.size else 0
        return _variant_numbers_for_final_labels_numba(
            final_array.ravel(), variant_array.ravel(), final_count, variant_count
        )

    def perimeter_counts(
        self, perimeter_outlines: np.ndarray, *, variant_object_count: int
    ) -> np.ndarray:
        outline_array = np.ascontiguousarray(perimeter_outlines, dtype=np.int32)
        return np.maximum(
            _perimeter_counts_numba(outline_array.ravel(), int(variant_object_count)), 1
        )

    def closest_neighbors(
        self,
        object_centers: np.ndarray,
        neighbor_centers: np.ndarray,
        object_numbers: np.ndarray,
        neighbor_numbers: np.ndarray,
        final_has_pixels: np.ndarray,
        neighbor_has_pixels: np.ndarray,
        *,
        neighbors_are_same_objects: bool,
        variant_object_count: int,
        variant_neighbor_count: int,
        final_object_count: int,
    ) -> NeighborClosestArrays:
        result = _closest_neighbors_numba(
            np.ascontiguousarray(object_centers, dtype=np.float64),
            np.ascontiguousarray(neighbor_centers, dtype=np.float64),
            np.ascontiguousarray(object_numbers, dtype=np.int32),
            np.ascontiguousarray(neighbor_numbers, dtype=np.int32),
            np.ascontiguousarray(final_has_pixels, dtype=np.bool_),
            np.ascontiguousarray(neighbor_has_pixels, dtype=np.bool_),
            bool(neighbors_are_same_objects),
            int(variant_object_count),
            int(variant_neighbor_count),
            int(final_object_count),
        )
        return NeighborClosestArrays(*result)


def neighbor_topology_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> NeighborTopologyBackendStrategy:
    """Return the selected neighbor topology backend."""
    return NeighborTopologyBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
