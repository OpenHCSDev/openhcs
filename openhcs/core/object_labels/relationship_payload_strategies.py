from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any, ClassVar

import numpy as np
from metaclass_registry.strategies import MostDerivedContextStrategyMixin

from openhcs.core.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
    object_label_storage_is_sparse_ijv,
)
from openhcs.core.object_labels.runtime_object_label_domains import (
    ObjectLabelDomainMetadataStrategy,
    ObjectLabelDomainScope,
    dense_object_label_id_domain,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelMeasurementSource
from openhcs.core.object_labels.runtime_relationship_values import DirectedObjectRelationshipPayload
from openhcs.core.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter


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


class ObjectRelationshipPayloadStrategy(MostDerivedContextStrategyMixin[ObjectRelationshipPayloadRequest]):
    """Derive parent-child payloads by nominal object-label representation."""

    __registry_key__ = "strategy_key"
    __skip_if_no_key__ = True
    strategy_key: ClassVar[str | None] = None

    @abstractmethod
    def matches(self, context: ObjectRelationshipPayloadRequest) -> bool:
        """Return whether this strategy owns the label representation pair."""

    @abstractmethod
    def payload(
        self, context: ObjectRelationshipPayloadRequest
    ) -> DirectedObjectRelationshipPayload:
        """Return parent-child ids for the strategy's representation contract."""

    @staticmethod
    def related_payload_from_parents_of(
        parents_of: np.ndarray, child_ids: np.ndarray
    ) -> DirectedObjectRelationshipPayload:
        parent_ids: list[int] = []
        related_child_ids: list[int] = []
        for child_id in child_ids:
            if 0 < child_id <= len(parents_of):
                parent_id = int(parents_of[child_id - 1])
                if parent_id > 0:
                    parent_ids.append(parent_id)
                    related_child_ids.append(int(child_id))
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(parent_ids), target_ids=tuple(related_child_ids)
        )

    @staticmethod
    def related_payload_from_dense_parent_vector(
        parents_of: np.ndarray,
    ) -> DirectedObjectRelationshipPayload:
        """Return related dense child ids directly from a 1-indexed parent vector."""
        parent_vector = np.asarray(parents_of, dtype=np.int64)
        related_child_indexes = np.flatnonzero(parent_vector > 0)
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(
                (int(parent_vector[index]) for index in related_child_indexes)
            ),
            target_ids=tuple((int(index + 1) for index in related_child_indexes)),
        )


class DenseObjectRelationshipPayloadStrategy(ObjectRelationshipPayloadStrategy):
    """Dense label images use maximum positive-pixel overlap."""

    strategy_key = "dense"

    def matches(self, context: ObjectRelationshipPayloadRequest) -> bool:
        del context
        return True

    def payload(
        self, context: ObjectRelationshipPayloadRequest
    ) -> DirectedObjectRelationshipPayload:

        slice_count = self.relationship_slice_count(context)
        if slice_count is not None:
            (parent_stack, child_stack), _adapters = (
                SourceSpatialDomainAdapter.aligned_values(
                    (context.parent_labels, context.child_labels)
                )
            )
            SourceSpatialDomainAdapter.require_plane_stacks(
                (parent_stack, child_stack),
                slice_count,
                context="Plane-scoped object-label relationships",
            )
            return self.stack_payload(
                context,
                parent_stack,
                child_stack,
                slice_count=slice_count,
            )
        aligned_values, _adapters = SourceSpatialDomainAdapter.aligned_values(
            (context.parent_labels, context.child_labels)
        )
        parent_array, child_array = (
            object_label_dense_array(labels, dtype=np.int32)
            for labels in aligned_values
        )
        child_count = int(child_array.max()) if child_array.size else 0
        if child_count <= 0:
            return DirectedObjectRelationshipPayload(source_ids=(), target_ids=())
        parents_of = context.kernel.relate_children_to_parents(
            parent_array, child_array, child_count
        )
        return self.related_payload_from_dense_parent_vector(parents_of)

    def relationship_slice_count(
        self, context: ObjectRelationshipPayloadRequest
    ) -> int | None:
        """Return the plane count for plane-scoped label relationships."""

        domains = tuple(
            (
                ObjectLabelDomainMetadataStrategy.for_value(labels).object_label_domain(
                    labels
                )
                for labels in (context.parent_labels, context.child_labels)
            )
        )
        return ObjectLabelDomainScope.common(
            domain.scope for domain in domains
        ).relationship_slice_count(context)

    def stack_payload(
        self,
        context: ObjectRelationshipPayloadRequest,
        parent_stack: np.ndarray,
        child_stack: np.ndarray,
        *,
        slice_count: int,
    ) -> DirectedObjectRelationshipPayload:
        """Return parent-child ids with explicit runtime-slice identity."""
        parent_ids: list[int] = []
        child_ids: list[int] = []
        slice_indices: list[int] = []
        for slice_index, (parent_plane, child_plane) in enumerate(
            zip(parent_stack, child_stack, strict=True)
        ):
            child_count = int(child_plane.max()) if child_plane.size else 0
            if child_count <= 0:
                continue
            parents_of = context.kernel.relate_children_to_parents(
                parent_plane, child_plane, child_count
            )
            payload = self.related_payload_from_dense_parent_vector(parents_of)
            parent_ids.extend(payload.source_ids)
            child_ids.extend(payload.target_ids)
            slice_indices.extend((slice_index for _child_id in payload.target_ids))
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(parent_ids),
            target_ids=tuple(child_ids),
            slice_indices=tuple(slice_indices),
            slice_count=slice_count,
        )


class SparseIJVObjectRelationshipPayloadStrategy(
    DenseObjectRelationshipPayloadStrategy
):
    """Sparse IJV labels derive parent-child ids through sparse rows."""

    strategy_key = "sparse_ijv"

    def matches(self, context: ObjectRelationshipPayloadRequest) -> bool:

        return any(
            (
                object_label_storage_is_sparse_ijv(labels)
                for labels in (context.parent_labels, context.child_labels)
            )
        )

    def payload(
        self, context: ObjectRelationshipPayloadRequest
    ) -> DirectedObjectRelationshipPayload:

        parent_rows = object_label_sparse_ijv_rows(context.parent_labels)
        child_rows = object_label_sparse_ijv_rows(context.child_labels)
        parent_array = parent_rows.as_yx_label_array()
        child_array = child_rows.as_yx_label_array()
        parent_count = self.label_count(parent_array, parent_rows)
        child_count = self.label_count(child_array, child_rows)
        if parent_count <= 0 or child_count <= 0:
            return DirectedObjectRelationshipPayload(source_ids=(), target_ids=())
        parents_of = context.kernel.relate_sparse_ijv_children_to_parents(
            np.asarray(parent_array, dtype=np.int64),
            np.asarray(child_array, dtype=np.int64),
            child_count,
            parent_count,
        )
        return self.related_payload_from_parents_of(
            parents_of, self.present_sparse_child_ids(child_array, child_rows)
        )

    @staticmethod
    def label_count(array: np.ndarray, rows: SparseIJVLabelRows) -> int:
        if array.size == 0:
            return 0
        return int(np.max(array[:, rows.label_column]))

    @staticmethod
    def present_sparse_child_ids(
        child_array: np.ndarray, child_rows: SparseIJVLabelRows
    ) -> np.ndarray:
        if child_array.size == 0:
            return np.empty(0, dtype=np.int32)
        return np.unique(child_array[:, child_rows.label_column]).astype(
            np.int32, copy=False
        )


def object_label_parent_child_payload(
    parent_labels: Any,
    child_labels: Any,
    *,
    child_region_labels: Any | None = None,
    kernel: ObjectRelationshipPayloadKernel = DEFAULT_OBJECT_RELATIONSHIP_PAYLOAD_KERNEL,
) -> DirectedObjectRelationshipPayload:
    """Derive parent-child ids from nominal object-label representations.

    ``child_region_labels`` lets callers use one label image to enumerate child
    ids while selecting the pixels that define each child's parent context.
    """
    if child_region_labels is None:
        request = ObjectRelationshipPayloadRequest(
            parent_labels=parent_labels, child_labels=child_labels, kernel=kernel
        )
        return ObjectRelationshipPayloadStrategy.for_context(request).payload(request)
    else:
        (parent_array, child_array, context_array), _adapters = (
            SourceSpatialDomainAdapter.aligned_values(
                (parent_labels, child_labels, child_region_labels)
            )
        )
    child_ids_array, parent_ids_array = kernel.dominant_parent_ids_by_child(
        parent_array, child_array, context_array
    )
    return DirectedObjectRelationshipPayload(
        source_ids=tuple((int(parent_id) for parent_id in parent_ids_array)),
        target_ids=tuple((int(child_id) for child_id in child_ids_array)),
    )


def object_label_identity_lineage_payload(
    parent_labels: Any, child_labels: Any
) -> DirectedObjectRelationshipPayload:
    """Derive lineage from preserved IDs for a declared geometry-changing transform."""
    parent_ids = set(dense_object_label_id_domain(parent_labels))
    child_ids = tuple(dense_object_label_id_domain(child_labels))
    related_ids = tuple(object_id for object_id in child_ids if object_id in parent_ids)
    return DirectedObjectRelationshipPayload(
        source_ids=related_ids,
        target_ids=related_ids,
    )
