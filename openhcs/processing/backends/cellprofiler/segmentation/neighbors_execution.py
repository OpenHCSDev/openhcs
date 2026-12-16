from __future__ import annotations

import logging
import time

import numpy as np
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.callable.callable_request_decorators import processing_prepare
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    warmup_image_and_label_payload,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.object_label_variants import SmallRemovedLabels
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.neighbor_measurements import (
    DistanceMethod,
    NeighborMeasurements,
    build_neighbor_output,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines_strategies import ObjectOutlineBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)

from dataclasses import dataclass
from metaclass_registry import AutoRegisterMeta
from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from arraypipe.util.numba_runtime import njit

def _footprint_offsets(footprint: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    footprint_array = np.asarray(footprint, dtype=bool)
    if footprint_array.ndim != 2:
        raise NotImplementedError(
            "CellProfiler neighbor topology currently supports 2-D footprints."
        )
    center_y = footprint_array.shape[0] // 2
    center_x = footprint_array.shape[1] // 2
    coords = np.argwhere(footprint_array)
    offsets = np.ascontiguousarray(
        np.column_stack((coords[:, 0] - center_y, coords[:, 1] - center_x)),
        dtype=np.int64,
    )
    return (offsets[:, 0], offsets[:, 1])

@njit(cache=True)
def _measure_neighbor_topology_numba(
    working_labels: np.ndarray,
    neighbor_working_labels: np.ndarray,
    perimeter_outlines: np.ndarray,
    measured_object_mask: np.ndarray,
    offset_y: np.ndarray,
    offset_x: np.ndarray,
    touching_offset_y: np.ndarray,
    touching_offset_x: np.ndarray,
    neighbors_are_same_objects: bool,
    variant_object_count: int,
    variant_neighbor_count: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    height, width = working_labels.shape
    adjacency_words = np.zeros(
        (variant_object_count, (variant_neighbor_count >> 6) + 1),
        dtype=np.uint64,
    )
    touching_pixel_count = np.zeros(variant_object_count, dtype=np.float64)
    for y in range(height):
        for x in range(width):
            object_number = working_labels[y, x]
            if (
                object_number <= 0
                or object_number > variant_object_count
                or (not measured_object_mask[object_number])
            ):
                continue
            object_index = object_number - 1
            if perimeter_outlines[y, x] != object_number:
                continue
            for offset_index in range(offset_y.size):
                neighbor_y = y + offset_y[offset_index]
                neighbor_x = x + offset_x[offset_index]
                if (
                    neighbor_y < 0
                    or neighbor_y >= height
                    or neighbor_x < 0
                    or (neighbor_x >= width)
                ):
                    continue
                neighbor_number = neighbor_working_labels[neighbor_y, neighbor_x]
                if neighbor_number <= 0 or neighbor_number > variant_neighbor_count:
                    continue
                if neighbors_are_same_objects and neighbor_number == object_number:
                    continue
                word_index = neighbor_number >> 6
                bit_index = neighbor_number & 63
                adjacency_words[object_index, word_index] |= np.uint64(1) << np.uint64(
                    bit_index
                )
            for offset_index in range(touching_offset_y.size):
                neighbor_y = y + touching_offset_y[offset_index]
                neighbor_x = x + touching_offset_x[offset_index]
                if (
                    neighbor_y < 0
                    or neighbor_y >= height
                    or neighbor_x < 0
                    or (neighbor_x >= width)
                ):
                    continue
                if neighbors_are_same_objects:
                    touches = (
                        working_labels[neighbor_y, neighbor_x] != 0
                        and working_labels[neighbor_y, neighbor_x] != object_number
                    )
                else:
                    touches = neighbor_working_labels[neighbor_y, neighbor_x] != 0
                if touches:
                    touching_pixel_count[object_index] += 1.0
                    break
    neighbor_count = np.zeros(variant_object_count, dtype=np.float64)
    relationship_count = 0
    for object_index in range(variant_object_count):
        count = 0.0
        for word_index in range(adjacency_words.shape[1]):
            remaining = adjacency_words[object_index, word_index]
            while remaining != 0:
                count += 1.0
                remaining &= remaining - np.uint64(1)
        neighbor_count[object_index] = count
        relationship_count += int(count)
    source_variant_numbers = np.empty(relationship_count, dtype=np.int32)
    target_variant_numbers = np.empty(relationship_count, dtype=np.int32)
    relationship_index = 0
    for object_index in range(variant_object_count):
        for word_index in range(adjacency_words.shape[1]):
            remaining = adjacency_words[object_index, word_index]
            bit_index = 0
            while remaining != 0:
                if remaining & np.uint64(1):
                    target_number = (word_index << 6) + bit_index
                    if 0 < target_number <= variant_neighbor_count:
                        source_variant_numbers[relationship_index] = object_index + 1
                        target_variant_numbers[relationship_index] = target_number
                        relationship_index += 1
                remaining >>= np.uint64(1)
                bit_index += 1
    return (
        neighbor_count,
        touching_pixel_count,
        source_variant_numbers,
        target_variant_numbers,
    )

@njit(cache=True)
def _variant_numbers_for_final_labels_numba(
    final_labels_flat: np.ndarray,
    variant_labels_flat: np.ndarray,
    final_count: int,
    variant_count: int,
) -> np.ndarray:
    numbers = np.zeros(final_count, dtype=np.int32)
    if final_count == 0 or variant_count == 0:
        return numbers
    overlaps = np.zeros((final_count + 1, variant_count + 1), dtype=np.int32)
    for index in range(final_labels_flat.size):
        final_number = final_labels_flat[index]
        variant_number = variant_labels_flat[index]
        if (
            final_number > 0
            and final_number <= final_count
            and (variant_number > 0)
            and (variant_number <= variant_count)
        ):
            overlaps[final_number, variant_number] += 1
    for final_number in range(1, final_count + 1):
        best_variant = 0
        best_count = 0
        for variant_number in range(1, variant_count + 1):
            count = overlaps[final_number, variant_number]
            if count > best_count:
                best_count = count
                best_variant = variant_number
        numbers[final_number - 1] = best_variant
    return numbers

@njit(cache=True)
def _perimeter_counts_numba(
    perimeter_outlines_flat: np.ndarray, variant_object_count: int
) -> np.ndarray:
    counts = np.zeros(variant_object_count, dtype=np.float64)
    for index in range(perimeter_outlines_flat.size):
        object_number = perimeter_outlines_flat[index]
        if object_number > 0 and object_number <= variant_object_count:
            counts[object_number - 1] += 1.0
    return counts

@njit(cache=True)
def _closest_neighbors_numba(
    object_centers: np.ndarray,
    neighbor_centers: np.ndarray,
    object_numbers: np.ndarray,
    neighbor_numbers: np.ndarray,
    final_has_pixels: np.ndarray,
    neighbor_has_pixels: np.ndarray,
    neighbors_are_same_objects: bool,
    variant_object_count: int,
    variant_neighbor_count: int,
    final_object_count: int,
) -> tuple[
    np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray
]:
    first_x_vector = np.zeros(variant_object_count, dtype=np.float64)
    first_y_vector = np.zeros(variant_object_count, dtype=np.float64)
    second_x_vector = np.zeros(variant_object_count, dtype=np.float64)
    second_y_vector = np.zeros(variant_object_count, dtype=np.float64)
    angle = np.zeros(variant_object_count, dtype=np.float64)
    final_first_object_number = np.zeros(final_object_count, dtype=np.int64)
    final_second_object_number = np.zeros(final_object_count, dtype=np.int64)
    identity_final_mapping = (
        neighbors_are_same_objects
        and final_object_count == variant_object_count
        and final_object_count == variant_neighbor_count
        and object_numbers.size == final_object_count
        and neighbor_numbers.size == final_object_count
        and final_has_pixels.size >= final_object_count
        and neighbor_has_pixels.size >= final_object_count
    )
    if identity_final_mapping:
        for final_object_index in range(final_object_count):
            if (
                object_numbers[final_object_index] != final_object_index + 1
                or neighbor_numbers[final_object_index] != final_object_index + 1
                or not final_has_pixels[final_object_index]
                or not neighbor_has_pixels[final_object_index]
            ):
                identity_final_mapping = False
                break
    for object_index in range(variant_object_count):
        if object_index >= object_centers.shape[0]:
            continue
        object_y = object_centers[object_index, 0]
        object_x = object_centers[object_index, 1]
        if not (np.isfinite(object_y) and np.isfinite(object_x)):
            continue
        first_distance = np.inf
        second_distance = np.inf
        first_neighbor = -1
        second_neighbor = -1
        for neighbor_index in range(variant_neighbor_count):
            if neighbor_index >= neighbor_centers.shape[0]:
                continue
            if neighbors_are_same_objects and neighbor_index == object_index:
                continue
            neighbor_y = neighbor_centers[neighbor_index, 0]
            neighbor_x = neighbor_centers[neighbor_index, 1]
            if not (np.isfinite(neighbor_y) and np.isfinite(neighbor_x)):
                continue
            dy = object_y - neighbor_y
            dx = object_x - neighbor_x
            distance = dy * dy + dx * dx
            if distance < first_distance:
                second_distance = first_distance
                second_neighbor = first_neighbor
                first_distance = distance
                first_neighbor = neighbor_index
            elif distance < second_distance:
                second_distance = distance
                second_neighbor = neighbor_index
        if first_neighbor >= 0:
            first_x_vector[object_index] = (
                neighbor_centers[first_neighbor, 1] - object_x
            )
            first_y_vector[object_index] = (
                neighbor_centers[first_neighbor, 0] - object_y
            )
        if second_neighbor >= 0:
            second_x_vector[object_index] = (
                neighbor_centers[second_neighbor, 1] - object_x
            )
            second_y_vector[object_index] = (
                neighbor_centers[second_neighbor, 0] - object_y
            )
        if identity_final_mapping and object_index < final_object_count:
            if first_neighbor >= 0:
                final_first_object_number[object_index] = first_neighbor + 1
            if second_neighbor >= 0:
                final_second_object_number[object_index] = second_neighbor + 1
        norm1 = np.sqrt(
            first_x_vector[object_index] * first_x_vector[object_index]
            + first_y_vector[object_index] * first_y_vector[object_index]
        )
        norm2 = np.sqrt(
            second_x_vector[object_index] * second_x_vector[object_index]
            + second_y_vector[object_index] * second_y_vector[object_index]
        )
        if norm1 > 0.0 and norm2 > 0.0:
            dot = (
                first_x_vector[object_index] * second_x_vector[object_index]
                + first_y_vector[object_index] * second_y_vector[object_index]
            ) / (norm1 * norm2)
            if dot < -1.0:
                dot = -1.0
            elif dot > 1.0:
                dot = 1.0
            angle[object_index] = np.arccos(dot) * 180.0 / np.pi
    for final_object_index in range(final_object_count):
        if identity_final_mapping:
            continue
        if (
            final_object_index >= final_has_pixels.size
            or not final_has_pixels[final_object_index]
        ):
            continue
        object_number = object_numbers[final_object_index]
        object_index = object_number - 1
        if (
            object_index < 0
            or object_index >= variant_object_count
            or object_index >= object_centers.shape[0]
        ):
            continue
        object_y = object_centers[object_index, 0]
        object_x = object_centers[object_index, 1]
        if not (np.isfinite(object_y) and np.isfinite(object_x)):
            continue
        first_distance = np.inf
        second_distance = np.inf
        first_final_neighbor = 0
        second_final_neighbor = 0
        for final_neighbor_index in range(neighbor_numbers.size):
            if (
                final_neighbor_index >= neighbor_has_pixels.size
                or not neighbor_has_pixels[final_neighbor_index]
            ):
                continue
            if (
                neighbors_are_same_objects
                and final_neighbor_index == final_object_index
            ):
                continue
            neighbor_number = neighbor_numbers[final_neighbor_index]
            neighbor_index = neighbor_number - 1
            if (
                neighbor_index < 0
                or neighbor_index >= variant_neighbor_count
                or neighbor_index >= neighbor_centers.shape[0]
            ):
                continue
            neighbor_y = neighbor_centers[neighbor_index, 0]
            neighbor_x = neighbor_centers[neighbor_index, 1]
            if not (np.isfinite(neighbor_y) and np.isfinite(neighbor_x)):
                continue
            dy = object_y - neighbor_y
            dx = object_x - neighbor_x
            distance = dy * dy + dx * dx
            if distance < first_distance:
                second_distance = first_distance
                second_final_neighbor = first_final_neighbor
                first_distance = distance
                first_final_neighbor = final_neighbor_index + 1
            elif distance < second_distance:
                second_distance = distance
                second_final_neighbor = final_neighbor_index + 1
        final_first_object_number[final_object_index] = first_final_neighbor
        final_second_object_number[final_object_index] = second_final_neighbor
    return (
        first_x_vector,
        first_y_vector,
        second_x_vector,
        second_y_vector,
        angle,
        final_first_object_number,
        final_second_object_number,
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
    NumbaNumpyDefaultBackend,
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Numba-accelerated NumPy neighbor topology operations keyed by memory type/provider."""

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


logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


def _profile_elapsed(label: str, start: float, **fields: object) -> float:
    now = time.perf_counter()
    runtime_profiler.log(label, now - start, **fields)
    return now


class _NeighborsAreSameObjectsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound topology derived from the object input contract."""

    parameter_name = "neighbors_are_same_objects"
    annotation_type = bool
    parameter_default = True


def require_matching_shape(
    labels: np.ndarray, variant: np.ndarray, variant_name: str
) -> None:
    """Validate that one neighbor label variant shares the final label shape."""
    if labels.shape != variant.shape:
        raise ValueError(
            f"{variant_name} shape {variant.shape!r} does not match final labels shape={labels.shape!r}."
        )


@numpy(contract=Pure2DContract)
@special_inputs("labels", "neighbor_labels")
@runtime_bound_parameters(
    _NeighborsAreSameObjectsRuntimeParameter,
    SliceIndexRuntimeParameter,
)
def measure_object_neighbors(
    image: np.ndarray,
    labels: ObjectLabelValue,
    neighbor_labels: ObjectLabelValue | None = None,
    neighbors_are_same_objects: bool = True,
    *,
    distance_method: DistanceMethod,
    neighbor_distance: int,
    consider_discarded_objects: bool = True,
    retain_neighbor_count_image: bool = False,
    neighbor_count_colormap: str = "Default",
    retain_percent_touching_image: bool = False,
    percent_touching_colormap: str = "Default",
    neighbor_topology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    outline_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> tuple[
    np.ndarray | AlignedImageStack,
    DirectedObjectRelationshipPayload,
    DataclassMeasurementColumnarRows,
]:
    """Measure neighbor relationships between objects.

    Args:
        labels: Primary object-label plane whose objects receive neighbor
            measurements.
        neighbor_labels: Optional second object-label plane used as the neighbor
            population; leave unset when objects should be compared with their
            own set.
        neighbor_count_colormap: Colormap for the retained neighbor-count image;
            used only when ``retain_neighbor_count_image`` is enabled.
        percent_touching_colormap: Colormap for the retained percent-touching
            image; used only when ``retain_percent_touching_image`` is enabled.
    """

    profile_start = time.perf_counter()
    profile_mark = profile_start
    distance_method = DistanceMethod.require(distance_method)
    slice_index = 0 if slice_index is None else int(slice_index)
    relationship = DirectedObjectRelationshipPayload(
        source_ids=(),
        target_ids=(),
        slice_count=slice_index + 1,
    )
    image_array = np.asarray(image)
    final_labels = object_label_dense_array(labels, dtype=np.int32)
    if final_labels.ndim != 2 or image_array.ndim != 2:
        raise ValueError(
            "MeasureObjectNeighbors requires image and object labels already "
            f"projected to one 2-D plane, got image {image_array.shape!r} and "
            f"labels {final_labels.shape!r}."
        )
    if final_labels.shape != image_array.shape:
        raise ValueError(
            "MeasureObjectNeighbors image and projected labels must share a "
            f"shape; got image {image_array.shape!r} and labels "
            f"{final_labels.shape!r}."
        )
    def _emit_output(
        rel: DirectedObjectRelationshipPayload,
        rows: list[NeighborMeasurements],
        count_img: np.ndarray,
        touching_img: np.ndarray,
    ) -> tuple:
        return build_neighbor_output(
            image,
            final_labels,
            rel,
            rows,
            neighbor_count_image=count_img,
            percent_touching_image=touching_img,
            retain_neighbor_count_image=retain_neighbor_count_image,
            neighbor_count_colormap=neighbor_count_colormap,
            retain_percent_touching_image=retain_percent_touching_image,
            percent_touching_colormap=percent_touching_colormap,
        )
    neighbor_final_labels = (
        final_labels
        if neighbor_labels is None
        else object_label_dense_array(neighbor_labels, dtype=np.int32)
    )
    measured_variant_labels = object_label_dense_array(
        (
            labels.variant_labels(SmallRemovedLabels)
            if labels.variant_labels(SmallRemovedLabels) is not None
            else labels
        ),
        dtype=np.int32,
    )
    neighbor_payload = labels if neighbor_labels is None else neighbor_labels
    neighbor_variant_labels = object_label_dense_array(
        (
            neighbor_payload.variant_labels(SmallRemovedLabels)
            if neighbor_payload.variant_labels(SmallRemovedLabels) is not None
            else neighbor_payload
        ),
        dtype=np.int32,
    )
    require_matching_shape(
        final_labels, measured_variant_labels, "small_removed_labels"
    )
    require_matching_shape(
        neighbor_final_labels, neighbor_variant_labels, "small_removed_neighbor_labels"
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.normalize_inputs",
        profile_mark,
        shape=final_labels.shape,
    )
    final_object_count = int(final_labels.max()) if final_labels.size else 0
    if final_object_count == 0:
        empty_metric_image = np.zeros_like(final_labels, dtype=float)
        return _emit_output(relationship, [], empty_metric_image, empty_metric_image)
    measured_topology_labels = measured_variant_labels
    neighbor_topology_labels = neighbor_variant_labels
    if not consider_discarded_objects:
        neighbor_topology_labels = neighbor_variant_labels.copy()
        neighbor_topology_labels[neighbor_final_labels <= 0] = 0
    neighbor_backend = neighbor_topology_backend(
        backend_provider=neighbor_topology_backend_provider
    )
    object_numbers = variant_numbers_for_final_labels(
        final_labels, measured_variant_labels, neighbor_backend=neighbor_backend
    )
    neighbor_numbers = (
        object_numbers
        if neighbors_are_same_objects
        else variant_numbers_for_final_labels(
            neighbor_final_labels,
            neighbor_topology_labels,
            neighbor_backend=neighbor_backend,
        )
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.variant_mapping",
        profile_mark,
        final_object_count=final_object_count,
        neighbors_are_same_objects=neighbors_are_same_objects,
    )
    final_has_pixels = (
        np.bincount(final_labels.ravel(), minlength=final_object_count + 1)[1:] > 0
    )
    neighbor_final_count = (
        final_object_count
        if neighbors_are_same_objects
        else int(neighbor_final_labels.max()) if neighbor_final_labels.size else 0
    )
    neighbor_has_pixels = (
        final_has_pixels
        if neighbors_are_same_objects
        else np.bincount(
            neighbor_final_labels.ravel(), minlength=neighbor_final_count + 1
        )[1:]
        > 0
    )
    variant_object_count = (
        int(measured_topology_labels.max()) if measured_topology_labels.size else 0
    )
    variant_neighbor_count = (
        int(neighbor_topology_labels.max()) if neighbor_topology_labels.size else 0
    )
    if variant_object_count == 0 or variant_neighbor_count == 0:
        measurements = [
            NeighborMeasurements.empty(
                slice_index=slice_index,
                object_id=i + 1,
                scale=distance_method.measurement_scale(neighbor_distance),
            )
            for i in range(final_object_count)
        ]
        empty_metric_image = np.zeros_like(final_labels, dtype=float)
        return _emit_output(
            relationship, measurements, empty_metric_image, empty_metric_image
        )
    neighbor_count = np.zeros(variant_object_count)
    first_x_vector = np.zeros(variant_object_count)
    second_x_vector = np.zeros(variant_object_count)
    first_y_vector = np.zeros(variant_object_count)
    second_y_vector = np.zeros(variant_object_count)
    angle = np.zeros(variant_object_count)
    percent_touching = np.zeros(variant_object_count)
    final_first_object_number = np.zeros(final_object_count, dtype=int)
    final_second_object_number = np.zeros(final_object_count, dtype=int)
    distance_plan = distance_method.plan(measured_topology_labels, neighbor_distance)
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.distance_plan",
        profile_mark,
        method=distance_method.value,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    working_labels = distance_plan.working_labels
    distance = distance_plan.distance
    measurement_scale = distance_plan.measurement_scale
    neighbor_working_labels = (
        working_labels
        if neighbors_are_same_objects and distance_method is DistanceMethod.EXPAND
        else neighbor_topology_labels
    )
    if variant_neighbor_count > (1 if neighbors_are_same_objects else 0):
        relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type(
            backend_provider=relationship_backend_provider
        )
        ocenters = relationship_backend.label_centers(measured_variant_labels)
        ncenters = (
            ocenters
            if neighbors_are_same_objects
            else relationship_backend.label_centers(neighbor_variant_labels)
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.centers",
            profile_mark,
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        perimeter_outlines = ObjectOutlineBackendStrategy.for_memory_type(
            backend_provider=outline_backend_provider
        ).outline(working_labels)
        perimeters = neighbor_backend.perimeter_counts(
            perimeter_outlines, variant_object_count=variant_object_count
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.outline_perimeters",
            profile_mark,
            shape=working_labels.shape,
        )
        if variant_neighbor_count >= (2 if neighbors_are_same_objects else 1):
            closest = neighbor_backend.closest_neighbors(
                ocenters,
                ncenters,
                object_numbers,
                neighbor_numbers,
                final_has_pixels,
                neighbor_has_pixels,
                neighbors_are_same_objects=neighbors_are_same_objects,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
                final_object_count=final_object_count,
            )
            first_x_vector = closest.first_x_vector
            first_y_vector = closest.first_y_vector
            second_x_vector = closest.second_x_vector
            second_y_vector = closest.second_y_vector
            angle = closest.angle_between_neighbors
            final_first_object_number = closest.final_first_object_number
            final_second_object_number = closest.final_second_object_number
            profile_mark = _profile_elapsed(
                "measure_object_neighbors.closest",
                profile_mark,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
            )
        morphology_backend = MorphologyBackendStrategy.for_memory_type(
            backend_provider=morphology_backend_provider
        )
        topology = neighbor_backend.measure_topology(
            working_labels,
            neighbor_working_labels,
            perimeter_outlines,
            object_numbers,
            distance=distance,
            neighbors_are_same_objects=neighbors_are_same_objects,
            footprint=morphology_backend.disk_footprint(distance),
            touching_footprint=morphology_backend.disk_footprint(distance + 0.5),
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        neighbor_count = topology.neighbor_count
        relationship = topology.relationship_payload(
            object_numbers,
            neighbor_numbers,
            slice_index=slice_index,
        )
        percent_touching = topology.touching_pixel_count * 100 / perimeters
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.topology", profile_mark, distance=distance
        )
    neighbor_count_image = np.zeros(final_labels.shape, dtype=float)
    percent_touching_image = np.zeros(final_labels.shape, dtype=float)
    object_mask = final_labels > 0
    if np.any(object_mask):
        final_indexes = final_labels[object_mask] - 1
        variant_numbers = object_numbers[final_indexes]
        valid_variant_mask = variant_numbers > 0
        neighbor_count_values = np.zeros(final_indexes.shape, dtype=float)
        percent_touching_values = np.zeros(final_indexes.shape, dtype=float)
        variant_indexes = variant_numbers[valid_variant_mask] - 1
        neighbor_count_values[valid_variant_mask] = neighbor_count[variant_indexes]
        percent_touching_values[valid_variant_mask] = percent_touching[variant_indexes]
        neighbor_count_image[object_mask] = neighbor_count_values
        percent_touching_image[object_mask] = percent_touching_values
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.metric_images",
        profile_mark,
        final_object_count=final_object_count,
    )
    measurements = []
    for i in range(final_object_count):
        object_number = object_numbers[i]
        object_index = object_number - 1
        if object_number <= 0:
            measurements.append(
                NeighborMeasurements.empty(
                    slice_index=slice_index,
                    object_id=i + 1,
                    scale=measurement_scale,
                )
            )
            continue
        first_dist = np.sqrt(
            first_x_vector[object_index] ** 2 + first_y_vector[object_index] ** 2
        )
        second_dist = np.sqrt(
            second_x_vector[object_index] ** 2 + second_y_vector[object_index] ** 2
        )
        measurements.append(
            NeighborMeasurements(
                slice_index=slice_index,
                object_id=i + 1,
                scale=measurement_scale,
                number_of_neighbors=int(neighbor_count[object_index]),
                percent_touching=float(percent_touching[object_index]),
                first_closest_object_number=int(final_first_object_number[i]),
                first_closest_distance=float(first_dist),
                second_closest_object_number=int(final_second_object_number[i]),
                second_closest_distance=float(second_dist),
                angle_between_neighbors=float(angle[object_index]),
            )
        )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.rows", profile_mark, row_count=len(measurements)
    )
    del profile_mark
    runtime_profiler.log(
        "measure_object_neighbors.total",
        time.perf_counter() - profile_start,
        final_object_count=final_object_count,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    return _emit_output(
        relationship, measurements, neighbor_count_image, percent_touching_image
    )


@processing_prepare(measure_object_neighbors)
def _prepare_measure_object_neighbors() -> None:
    """Compile neighbor topology kernels before benchmark execution."""
    image, label_payload = warmup_image_and_label_payload(
        (16, 16),
        ((slice(4, 8), slice(4, 8)), (slice(4, 8), slice(10, 14))),
        zero_image=True,
    )
    measure_object_neighbors.__wrapped__(
        image,
        label_payload,
        distance_method=DistanceMethod.WITHIN,
        neighbor_distance=3,
    )
