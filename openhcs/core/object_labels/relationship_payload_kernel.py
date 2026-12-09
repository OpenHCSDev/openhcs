from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any

import numpy as np

from openhcs.core.object_labels.runtime_object_labels import ObjectLabelMeasurementSource


class ObjectRelationshipPayloadKernel(ABC):
    """Kernel contract used by semantic relationship payload policies."""

    def dominant_parent_ids_by_child(
        self, parent_array: Any, child_array: Any, context_array: Any
    ) -> tuple[np.ndarray, np.ndarray]:
        """Return child ids with their dominant parent ids by positive overlap."""
        children = np.asarray(child_array, dtype=np.int64)
        parents = np.asarray(parent_array, dtype=np.int64)
        context = np.asarray(context_array, dtype=np.int64)
        child_ids = np.unique(children[children > 0])
        if child_ids.size == 0:
            empty = np.zeros(0, dtype=np.int64)
            return (empty, empty)
        max_parent = int(np.max(parents)) if parents.size else 0
        parent_ids = np.zeros(child_ids.size, dtype=np.int64)
        valid = (context > 0) & (parents > 0)
        if not np.any(valid) or max_parent <= 0:
            return (child_ids, parent_ids)
        stride = max_parent + 1
        pair_keys = context[valid] * stride + parents[valid]
        counts = np.bincount(pair_keys)
        child_to_index = np.full(int(child_ids[-1]) + 1, -1, dtype=np.int64)
        child_to_index[child_ids] = np.arange(child_ids.size, dtype=np.int64)
        nonzero_keys = np.flatnonzero(counts)
        best_counts = np.zeros(child_ids.size, dtype=np.int64)
        for key in nonzero_keys:
            child_id = key // stride
            if child_id >= child_to_index.size:
                continue
            output_index = child_to_index[child_id]
            if output_index < 0:
                continue
            count = counts[key]
            parent_id = key % stride
            if count > best_counts[output_index]:
                best_counts[output_index] = count
                parent_ids[output_index] = parent_id
        return (child_ids, parent_ids)

    @abstractmethod
    def relate_children_to_parents(
        self, parent_labels: np.ndarray, child_labels: np.ndarray, child_count: int
    ) -> np.ndarray:
        """Assign each child label id to its dominant parent label id."""

    @abstractmethod
    def relate_sparse_ijv_children_to_parents(
        self,
        parent_rows: np.ndarray,
        child_rows: np.ndarray,
        child_count: int,
        parent_count: int,
    ) -> np.ndarray:
        """Assign sparse IJV child ids to parent ids."""


class DefaultObjectRelationshipPayloadKernel(ObjectRelationshipPayloadKernel):
    """Core NumPy relationship kernel used outside backend-specific execution."""

    def relate_children_to_parents(
        self, parent_labels: np.ndarray, child_labels: np.ndarray, child_count: int
    ) -> np.ndarray:
        del child_count
        child_ids, parent_ids = self.dominant_parent_ids_by_child(
            parent_labels, child_labels, child_labels
        )
        parents_of = np.zeros(
            int(child_labels.max()) if child_labels.size else 0, dtype=np.int32
        )
        for child_id, parent_id in zip(child_ids, parent_ids, strict=True):
            if 0 < child_id <= parents_of.size:
                parents_of[int(child_id) - 1] = int(parent_id)
        return parents_of

    def relate_sparse_ijv_children_to_parents(
        self,
        parent_rows: np.ndarray,
        child_rows: np.ndarray,
        child_count: int,
        parent_count: int,
    ) -> np.ndarray:
        del parent_count
        parents_of = np.zeros(child_count, dtype=np.int32)
        if parent_rows.size == 0 or child_rows.size == 0:
            return parents_of
        parent_by_yx = {
            (int(row[0]), int(row[1])): int(row[2])
            for row in np.asarray(parent_rows, dtype=np.int64)
            if int(row[2]) > 0
        }
        votes: dict[tuple[int, int], int] = {}
        for row in np.asarray(child_rows, dtype=np.int64):
            child_id = int(row[2])
            if child_id <= 0:
                continue
            parent_id = parent_by_yx.get((int(row[0]), int(row[1])), 0)
            if parent_id <= 0:
                continue
            votes[child_id, parent_id] = votes.get((child_id, parent_id), 0) + 1
        for child_id in range(1, child_count + 1):
            child_votes = tuple(
                (
                    (parent_id, count)
                    for (candidate_child, parent_id), count in votes.items()
                    if candidate_child == child_id
                )
            )
            if child_votes:
                parents_of[child_id - 1] = min(
                    child_votes, key=lambda item: (-item[1], item[0])
                )[0]
        return parents_of


DEFAULT_OBJECT_RELATIONSHIP_PAYLOAD_KERNEL = DefaultObjectRelationshipPayloadKernel()


@dataclass(frozen=True)
class ObjectRelationshipPayloadRequest:
    """Semantic request for deriving parent-child payloads from label values."""

    parent_labels: ObjectLabelMeasurementSource
    child_labels: ObjectLabelMeasurementSource
    kernel: ObjectRelationshipPayloadKernel = DEFAULT_OBJECT_RELATIONSHIP_PAYLOAD_KERNEL
