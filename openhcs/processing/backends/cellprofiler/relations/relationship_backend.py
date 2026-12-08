from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Any

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.core.axes.alias_property import AliasProperty
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.object_labels.object_label_storage import dense_label_centers_2d_numba
from openhcs.core.object_labels.relationship_payload_strategies import (
    ObjectRelationshipPayloadKernel,
    object_label_parent_child_payload,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from openhcs.core.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from openhcs.core.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from openhcs.core.payload.runtime_output_matching import RuntimeOutputBundle
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.source.source_spatial_domain import SourceSpatialDomainAdapter
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.utils.numba_runtime import njit


class RelateObjectsDistanceMethod(Enum):
    """CellProfiler RelateObjects child-parent distance calculation mode."""

    NONE = ("none", False, False)
    CENTROID = ("centroid", True, False)
    MINIMUM = ("minimum", False, True)
    BOTH = ("both", True, True)

    def __new__(
        cls,
        label: str,
        calculates_centroid_distance: bool,
        calculates_minimum_distance: bool,
    ) -> RelateObjectsDistanceMethod:
        obj = object.__new__(cls)
        obj._value_ = label
        return obj

    def __init__(
        self,
        label: str,
        calculates_centroid_distance: bool,
        calculates_minimum_distance: bool,
    ) -> None:
        self._calculates_centroid_distance = calculates_centroid_distance
        self._calculates_minimum_distance = calculates_minimum_distance

    calculates_centroid_distance = AliasProperty[bool]("_calculates_centroid_distance")
    calculates_minimum_distance = AliasProperty[bool]("_calculates_minimum_distance")


class ObjectRelationshipBackendStrategy(
    CellProfilerBackendStrategyMixin,
    ObjectRelationshipPayloadKernel,
    metaclass=AutoRegisterMeta,
):
    """Object relationship operations keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def centroid_distances(
        self,
        parent_labels: np.ndarray,
        child_labels: np.ndarray,
        parents_of: np.ndarray,
    ) -> np.ndarray:
        """Return child-parent centroid distances."""

    @abstractmethod
    def minimum_distances(
        self,
        parent_labels: np.ndarray,
        child_labels: np.ndarray,
        parents_of: np.ndarray,
    ) -> np.ndarray:
        """Return child-centroid to parent-boundary distances."""

    @abstractmethod
    def label_centers(self, labels: np.ndarray) -> np.ndarray:
        """Return row/column centers indexed by dense positive label id."""

    def parent_child_payload_from_labels(
        self, parent_labels: Any, child_labels: Any
    ) -> DirectedObjectRelationshipPayload:
        """Return parent-child ids using the labels' nominal representation."""
        return object_label_parent_child_payload(
            parent_labels, child_labels, kernel=self
        )

    def parents_of_from_payload(
        self, payload: DirectedObjectRelationshipPayload, child_count: int
    ) -> np.ndarray:
        """Return a dense parents-of-child vector from a relationship payload."""
        parents_of = np.zeros(child_count, dtype=np.int32)
        for parent_id, child_id in zip(
            payload.source_ids, payload.target_ids, strict=True
        ):
            if 0 < child_id <= child_count:
                parents_of[child_id - 1] = int(parent_id)
        return parents_of


class NumbaNumpyObjectRelationshipBackendStrategy(NumbaNumpyDefaultBackend, ObjectRelationshipBackendStrategy):
    """Numba-accelerated NumPy object relationship primitives."""
    def prepare_backend(self) -> None:
        parent_labels = np.array([[1, 1, 0], [0, 2, 2], [0, 0, 0]], dtype=np.int32)
        child_labels = np.array([[1, 0, 0], [0, 2, 2], [0, 0, 3]], dtype=np.int32)
        parents_of = self.relate_children_to_parents(parent_labels, child_labels, 3)
        self.label_centers(parent_labels)
        self.centroid_distances(parent_labels, child_labels, parents_of)
        self.minimum_distances(parent_labels, child_labels, parents_of)
        # Sparse rows are C-ordered, or column-ordered once their slice column
        # is dropped; the two endpoints need not agree.
        plane_rows = SparseIJVLabelRows.from_dense_labels(child_labels)
        layouts = tuple(
            np.asarray(rows.as_yx_label_array(), dtype=np.int64)
            for rows in (plane_rows, SparseIJVLabelRows.from_slices((plane_rows,)))
        )
        for parent_rows in layouts:
            for child_rows in layouts:
                self.relate_sparse_ijv_children_to_parents(
                    parent_rows, child_rows, 3, 3
                )

    def relate_children_to_parents(
        self, parent_labels: np.ndarray, child_labels: np.ndarray, child_count: int
    ) -> np.ndarray:
        parent_count = int(parent_labels.max()) if parent_labels.max() > 0 else 0
        parents_of = np.zeros(child_count, dtype=np.int32)
        if child_count == 0 or parent_count == 0:
            return parents_of
        return _relate_children_to_parents_numba(
            np.asarray(parent_labels),
            np.asarray(child_labels),
            child_count,
            parent_count,
        )

    def relate_sparse_ijv_children_to_parents(
        self,
        parent_rows: np.ndarray,
        child_rows: np.ndarray,
        child_count: int,
        parent_count: int,
    ) -> np.ndarray:
        if child_count == 0 or parent_count == 0:
            return np.zeros(child_count, dtype=np.int32)
        return _relate_sparse_ijv_children_to_parents_numba(
            np.asarray(parent_rows, dtype=np.int64),
            np.asarray(child_rows, dtype=np.int64),
            child_count,
            parent_count,
        )

    def centroid_distances(
        self,
        parent_labels: np.ndarray,
        child_labels: np.ndarray,
        parents_of: np.ndarray,
    ) -> np.ndarray:
        parent_count = int(parent_labels.max())
        return _calculate_centroid_distances_numba(
            np.ascontiguousarray(parent_labels),
            np.ascontiguousarray(child_labels),
            np.asarray(parents_of, dtype=np.int32),
            parent_count,
        )

    def minimum_distances(
        self,
        parent_labels: np.ndarray,
        child_labels: np.ndarray,
        parents_of: np.ndarray,
    ) -> np.ndarray:
        parent_count = int(parent_labels.max())
        return _calculate_minimum_distances_numba(
            np.ascontiguousarray(parent_labels),
            np.ascontiguousarray(child_labels),
            np.asarray(parents_of, dtype=np.int32),
            parent_count,
        )

    def label_centers(self, labels: np.ndarray) -> np.ndarray:
        if labels.ndim != 2:
            raise ValueError(
                "RelateObjects requires one runtime-projected 2-D label plane."
            )
        label_count = int(labels.max())
        if label_count == 0:
            return np.empty((0, 2), dtype=np.float64)
        centroids = dense_label_centers_2d_numba(
            np.ascontiguousarray(labels), label_count
        )
        return centroids[1:]


@dataclass(frozen=True, slots=True)
class RelateObjectsResult(RuntimeOutputBundle):
    """Nominal result bundle emitted by RelateObjects."""

    output_labels: ObjectLabelValue
    parent_child_relationship: DirectedObjectRelationshipPayload
    child_parent_relationship: DirectedObjectRelationshipPayload
    relationship_measurements: ColumnarRows
    saved_child_relationship: DirectedObjectRelationshipPayload | None = None

    def as_runtime_tuple(
        self,
    ) -> (
        tuple[
            ObjectLabelValue,
            DirectedObjectRelationshipPayload,
            DirectedObjectRelationshipPayload,
            ColumnarRows,
        ]
        | tuple[
            ObjectLabelValue,
            DirectedObjectRelationshipPayload,
            DirectedObjectRelationshipPayload,
            DirectedObjectRelationshipPayload,
            ColumnarRows,
        ]
    ):
        """Lower to the current positional function-contract ABI."""
        if self.saved_child_relationship is None:
            return (
                self.output_labels,
                self.parent_child_relationship,
                self.child_parent_relationship,
                self.relationship_measurements,
            )
        return (
            self.output_labels,
            self.parent_child_relationship,
            self.child_parent_relationship,
            self.saved_child_relationship,
            self.relationship_measurements,
        )

    def for_result_relate_objects_with_saved_children(self) -> tuple[ObjectLabelValue, DirectedObjectRelationshipPayload, DirectedObjectRelationshipPayload, DirectedObjectRelationshipPayload, ColumnarRows]:
        """Handle result presence for relate_objects_with_saved_children."""
        if self.saved_child_relationship is None:
            raise RuntimeError('RelateObjects saved-child execution omitted its relationship.')
        return (self.output_labels, self.parent_child_relationship, self.child_parent_relationship, self.saved_child_relationship, self.relationship_measurements)


def _relate_objects_result(
    image: np.ndarray,
    parent_labels: ObjectLabelValue,
    child_labels: ObjectLabelValue,
    calculate_distances: RelateObjectsDistanceMethod = RelateObjectsDistanceMethod.BOTH,
    calculate_per_parent_means: bool = False,
    save_children_with_parents: bool = False,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> RelateObjectsResult:
    """Relate CellProfiler child objects to parent objects by spatial overlap."""
    del calculate_distances, calculate_per_parent_means
    if not isinstance(parent_labels, ObjectLabelValue) or not isinstance(
        child_labels, ObjectLabelValue
    ):
        raise TypeError(
            "RelateObjects requires runtime-projected ObjectLabelValue inputs."
        )
    slice_index = 0 if slice_index is None else int(slice_index)
    raw_parent_labels = parent_labels
    raw_child_labels = child_labels
    relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type(
        backend_provider=relationship_backend_provider
    )
    parent_child_relationship = relationship_backend.parent_child_payload_from_labels(
        raw_parent_labels, raw_child_labels
    )
    (parent_labels, child_labels), _adapters = (
        SourceSpatialDomainAdapter.aligned_values((raw_parent_labels, raw_child_labels))
    )
    parent_labels = np.asarray(parent_labels, dtype=np.int32)
    child_labels = np.asarray(child_labels, dtype=np.int32)
    if parent_labels.ndim != 2 or child_labels.ndim != 2:
        raise ValueError("RelateObjects requires runtime-projected 2-D label planes.")
    child_count = int(child_labels.max()) if child_labels.max() > 0 else 0
    parents_of = relationship_backend.parents_of_from_payload(
        parent_child_relationship, child_count
    )
    saved_child_relationship: DirectedObjectRelationshipPayload | None = None
    if save_children_with_parents:
        retained_child_ids = np.flatnonzero(
            np.concatenate((np.zeros(1, dtype=bool), parents_of > 0))
        ).astype(np.int32, copy=False)
        label_indexes = np.zeros(child_count + 1, dtype=np.int32)
        label_indexes[retained_child_ids] = np.arange(
            1, len(retained_child_ids) + 1, dtype=np.int32
        )
        child_index = np.asarray(child_labels, dtype=np.intp)
        output_labels = label_indexes[child_index]
        saved_child_relationship = (
            relationship_backend.parent_child_payload_from_labels(
                child_labels, output_labels
            )
        )
    else:
        output_labels = child_labels.copy()
    measurements = MeasurementSparseColumnarRows.from_rows((), fields=())
    related_child_ids = tuple(
        (
            child_idx
            for child_idx, parent_idx in enumerate(parents_of, start=1)
            if parent_idx > 0
        )
    )
    related_parent_ids = tuple(
        (int(parent_idx) for parent_idx in parents_of if parent_idx > 0)
    )
    related_relationship = parent_child_relationship.with_fallback_slice_pairs(
        source_ids=related_parent_ids,
        target_ids=related_child_ids,
        slice_index=slice_index,
    )
    output_labels = object_label_value_with_dense_labels(
        raw_child_labels, output_labels.astype(np.float32)
    )
    return RelateObjectsResult(
        output_labels,
        related_relationship,
        DirectedObjectRelationshipPayload(
            source_ids=related_child_ids,
            target_ids=related_parent_ids,
            slice_indices=tuple(slice_index for _child_id in related_child_ids),
            slice_count=slice_index + 1,
        ),
        measurements,
        saved_child_relationship=saved_child_relationship,
    )


@njit(cache=True)
def _relate_sparse_ijv_children_to_parents_numba(
    parent_ijv: np.ndarray, child_ijv: np.ndarray, child_count: int, parent_count: int
) -> np.ndarray:
    counts = np.zeros((child_count + 1, parent_count + 1), dtype=np.int32)
    parent_linear = _sparse_ijv_linear_coordinates(parent_ijv, child_ijv)
    child_linear = _sparse_ijv_linear_coordinates(child_ijv, parent_ijv)
    parent_order = np.argsort(parent_linear)
    child_order = np.argsort(child_linear)
    parent_position = 0
    child_position = 0
    while parent_position < parent_order.size and child_position < child_order.size:
        parent_index = parent_order[parent_position]
        child_index = child_order[child_position]
        parent_coordinate = parent_linear[parent_index]
        child_coordinate = child_linear[child_index]
        if parent_coordinate < child_coordinate:
            parent_position += 1
            continue
        if child_coordinate < parent_coordinate:
            child_position += 1
            continue
        parent_end = parent_position + 1
        while (
            parent_end < parent_order.size
            and parent_linear[parent_order[parent_end]] == parent_coordinate
        ):
            parent_end += 1
        child_end = child_position + 1
        while (
            child_end < child_order.size
            and child_linear[child_order[child_end]] == child_coordinate
        ):
            child_end += 1
        for grouped_parent_position in range(parent_position, parent_end):
            grouped_parent_index = parent_order[grouped_parent_position]
            parent_id = int(parent_ijv[grouped_parent_index, 2])
            if parent_id <= 0 or parent_id > parent_count:
                continue
            for grouped_child_position in range(child_position, child_end):
                grouped_child_index = child_order[grouped_child_position]
                child_id = int(child_ijv[grouped_child_index, 2])
                if child_id > 0 and child_id <= child_count:
                    counts[child_id, parent_id] += 1
        parent_position = parent_end
        child_position = child_end
    return _parents_of_from_overlap_counts_numba(counts, child_count, parent_count)


@njit(cache=True)
def _sparse_ijv_linear_coordinates(
    rows: np.ndarray, peer_rows: np.ndarray
) -> np.ndarray:
    max_y = 0
    for index in range(rows.shape[0]):
        y = int(rows[index, 0])
        if y > max_y:
            max_y = y
    for index in range(peer_rows.shape[0]):
        y = int(peer_rows[index, 0])
        if y > max_y:
            max_y = y
    dim_y = max_y + 1
    linear = np.empty(rows.shape[0], dtype=np.int64)
    for index in range(rows.shape[0]):
        linear[index] = int(rows[index, 0]) + dim_y * int(rows[index, 1])
    return linear


@njit(cache=True)
def _relate_children_to_parents_numba(
    parent_labels: np.ndarray,
    child_labels: np.ndarray,
    child_count: int,
    parent_count: int,
) -> np.ndarray:
    counts = np.zeros((child_count + 1, parent_count + 1), dtype=np.int32)
    height, width = child_labels.shape
    for row in range(height):
        for col in range(width):
            child_id = int(child_labels[row, col])
            parent_id = int(parent_labels[row, col])
            if (
                child_id > 0
                and child_id <= child_count
                and (parent_id > 0)
                and (parent_id <= parent_count)
            ):
                counts[child_id, parent_id] += 1
    return _parents_of_from_overlap_counts_numba(counts, child_count, parent_count)


@njit(cache=True)
def _parents_of_from_overlap_counts_numba(
    counts: np.ndarray, child_count: int, parent_count: int
) -> np.ndarray:
    parents_of = np.zeros(child_count, dtype=np.int32)
    for child_id in range(1, child_count + 1):
        best_parent = 0
        best_count = 0
        for parent_id in range(1, parent_count + 1):
            overlap = counts[child_id, parent_id]
            if overlap > best_count:
                best_count = overlap
                best_parent = parent_id
        parents_of[child_id - 1] = best_parent
    return parents_of


@njit(cache=True)
def _calculate_centroid_distances_numba(
    parent_labels: np.ndarray,
    child_labels: np.ndarray,
    parents_of: np.ndarray,
    parent_count: int,
) -> np.ndarray:
    child_count = len(parents_of)
    distances = np.empty(child_count, dtype=np.float64)
    for child_idx in range(child_count):
        distances[child_idx] = np.nan
    if child_count == 0 or parent_count == 0:
        return distances
    parent_centroids = dense_label_centers_2d_numba(parent_labels, parent_count)
    child_centroids = dense_label_centers_2d_numba(child_labels, child_count)
    for child_idx in range(child_count):
        parent_id = int(parents_of[child_idx])
        child_id = child_idx + 1
        if parent_id > 0 and parent_id <= parent_count:
            child_row = child_centroids[child_id, 0]
            child_col = child_centroids[child_id, 1]
            parent_row = parent_centroids[parent_id, 0]
            parent_col = parent_centroids[parent_id, 1]
            if not (
                np.isnan(child_row)
                or np.isnan(child_col)
                or np.isnan(parent_row)
                or np.isnan(parent_col)
            ):
                row_delta = child_row - parent_row
                col_delta = child_col - parent_col
                distances[child_idx] = np.sqrt(
                    row_delta * row_delta + col_delta * col_delta
                )
    return distances


@njit(cache=True)
def _is_inner_boundary_pixel(
    labels: np.ndarray, row: int, col: int, label_id: int
) -> bool:
    height, width = labels.shape
    if row > 0 and int(labels[row - 1, col]) != label_id:
        return True
    if row + 1 < height and int(labels[row + 1, col]) != label_id:
        return True
    if col > 0 and int(labels[row, col - 1]) != label_id:
        return True
    if col + 1 < width and int(labels[row, col + 1]) != label_id:
        return True
    return False


@njit(cache=True)
def _calculate_minimum_distances_numba(
    parent_labels: np.ndarray,
    child_labels: np.ndarray,
    parents_of: np.ndarray,
    parent_count: int,
) -> np.ndarray:
    child_count = len(parents_of)
    distances = np.empty(child_count, dtype=np.float64)
    for child_idx in range(child_count):
        distances[child_idx] = np.nan
    if child_count == 0 or parent_count == 0:
        return distances
    child_centroids = dense_label_centers_2d_numba(child_labels, child_count)
    height, width = parent_labels.shape
    counts = np.zeros(parent_count + 1, dtype=np.int64)
    for row in range(height):
        for col in range(width):
            parent_id = int(parent_labels[row, col])
            if (
                parent_id > 0
                and parent_id <= parent_count
                and _is_inner_boundary_pixel(parent_labels, row, col, parent_id)
            ):
                counts[parent_id] += 1
    offsets = np.zeros(parent_count + 2, dtype=np.int64)
    for parent_id in range(1, parent_count + 1):
        offsets[parent_id + 1] = offsets[parent_id] + counts[parent_id]
    total = offsets[parent_count + 1]
    rows = np.empty(total, dtype=np.float64)
    cols = np.empty(total, dtype=np.float64)
    write_offsets = offsets.copy()
    for row in range(height):
        for col in range(width):
            parent_id = int(parent_labels[row, col])
            if (
                parent_id > 0
                and parent_id <= parent_count
                and _is_inner_boundary_pixel(parent_labels, row, col, parent_id)
            ):
                offset = write_offsets[parent_id]
                rows[offset] = row
                cols[offset] = col
                write_offsets[parent_id] += 1
    for child_idx in range(child_count):
        parent_id = int(parents_of[child_idx])
        child_id = child_idx + 1
        if parent_id <= 0 or parent_id > parent_count:
            continue
        child_row = child_centroids[child_id, 0]
        child_col = child_centroids[child_id, 1]
        if np.isnan(child_row) or np.isnan(child_col):
            continue
        start = offsets[parent_id]
        end = offsets[parent_id + 1]
        if start == end:
            continue
        min_distance_sq = np.inf
        for offset in range(start, end):
            row_delta = rows[offset] - child_row
            col_delta = cols[offset] - child_col
            distance_sq = row_delta * row_delta + col_delta * col_delta
            if distance_sq < min_distance_sq:
                min_distance_sq = distance_sq
        distances[child_idx] = np.sqrt(min_distance_sq)
    return distances
