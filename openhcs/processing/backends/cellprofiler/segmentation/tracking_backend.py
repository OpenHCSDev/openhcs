"""Object tracking backend kernels and method strategies."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import NamedTuple

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.core.object_labels.object_label_storage import dense_label_centers_2d_numba
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderSelectionInput,
    CellProfilerBackendStrategyMixin,
    MethodKeyedStrategy,
    NumbaNumpyDefaultBackend,
)
from openhcs.utils.numba_runtime import njit


class TrackingMethod(Enum):
    """CellProfiler TrackObjects tracking method."""

    OVERLAP = "overlap"
    DISTANCE = "distance"
    MEASUREMENTS = "measurements"
    LAP = "lap"


@dataclass(frozen=True, slots=True)
class TrackingFrameRequest:
    """Shared per-frame TrackObjects inputs."""

    current_labels: np.ndarray
    old_labels: np.ndarray | None
    old_object_numbers: np.ndarray
    max_object_number: int
    pixel_radius: int

    def for_request_reverse_relationship_pairs(self) -> tuple[tuple[int, int], ...]:
        """Handle request presence for OverlapTrackObjectsMethodStrategy._reverse_relationship_pairs."""
        if self.old_labels is None:
            return ()
        old_labels = np.asarray(self.old_labels, dtype=np.int32)
        current_labels = np.asarray(self.current_labels, dtype=np.int32)
        old_count = int(old_labels.max()) if old_labels.size else 0
        current_count = int(current_labels.max()) if current_labels.size else 0
        if old_count == 0 or current_count == 0:
            return ()
        overlap = np.zeros((old_count + 1, current_count + 1), dtype=np.int64)
        mask = (old_labels > 0) & (current_labels > 0)
        np.add.at(overlap, (old_labels[mask], current_labels[mask]), 1)
        pairs: list[tuple[int, int]] = []
        for old_id in range(1, old_count + 1):
            current_id = int(np.argmax(overlap[old_id]))
            if current_id > 0 and overlap[old_id, current_id] > 0:
                pairs.append((old_id, current_id))
        return tuple(pairs)

    def distance_reverse_relationship_pairs(self, backend: ObjectTrackingBackendStrategy) -> tuple[tuple[int, int], ...]:
        """Handle request presence for DistanceTrackObjectsMethodStrategy._reverse_relationship_pairs."""
        if self.old_labels is None:
            return ()
        old_y, old_x = backend.label_centers(np.asarray(self.old_labels))
        current_y, current_x = backend.label_centers(np.asarray(self.current_labels))
        if len(old_y) == 0 or len(current_y) == 0:
            return ()
        radius_squared = float(self.pixel_radius * self.pixel_radius)
        pairs: list[tuple[int, int]] = []
        for old_index, (old_row, old_column) in enumerate(zip(old_y, old_x, strict=True)):
            distances_squared = (current_y - old_row) ** 2 + (current_x - old_column) ** 2
            current_index = int(np.argmin(distances_squared))
            if float(distances_squared[current_index]) <= radius_squared:
                pairs.append((old_index + 1, current_index + 1))
        return tuple(pairs)

    def for_request_track_by_distance(self, current_count, owner: NumbaNumpyObjectTrackingBackendStrategy, current) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Handle request presence for NumbaNumpyObjectTrackingBackendStrategy.track_by_distance."""
        if self.old_labels is None or current_count == 0:
            return owner._new_track_labels(current_count, self.max_object_number)
        old = np.asarray(self.old_labels)
        old_count = int(old.max()) if old.size else 0
        if old_count == 0:
            return owner._new_track_labels(current_count, self.max_object_number)
        return _track_by_distance_numba(TrackingKernelFrame(current_labels=np.ascontiguousarray(current), old_labels=np.ascontiguousarray(old), old_object_numbers=np.asarray(self.old_object_numbers, dtype=np.int64), max_object_number=int(self.max_object_number), current_count=current_count, old_count=old_count), int(self.pixel_radius))

    def for_request_track_by_overlap(self, current_count, owner: NumbaNumpyObjectTrackingBackendStrategy, current) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Handle request presence for NumbaNumpyObjectTrackingBackendStrategy.track_by_overlap."""
        if self.old_labels is None or current_count == 0:
            return owner._new_track_labels(current_count, self.max_object_number)
        old = np.asarray(self.old_labels)
        old_count = int(old.max()) if old.size else 0
        if old_count == 0:
            return owner._new_track_labels(current_count, self.max_object_number)
        return _track_by_overlap_numba(TrackingKernelFrame(current_labels=np.ascontiguousarray(current), old_labels=np.ascontiguousarray(old), old_object_numbers=np.asarray(self.old_object_numbers, dtype=np.int64), max_object_number=int(self.max_object_number), current_count=current_count, old_count=old_count))


class TrackingKernelFrame(NamedTuple):
    """Numba-compatible dense-label state shared by tracking kernels."""

    current_labels: np.ndarray
    old_labels: np.ndarray
    old_object_numbers: np.ndarray
    max_object_number: int
    current_count: int
    old_count: int


class ObjectTrackingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """TrackObjects primitives keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def label_centers(self, labels: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Return y/x centers for dense positive labels."""

    @abstractmethod
    def track_by_overlap(
        self, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Assign track labels using maximum object overlap."""

    @abstractmethod
    def track_by_distance(
        self, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Assign track labels using nearest centroid within a radius."""

    @abstractmethod
    def overlap_transition_counts(
        self,
        previous_labels: np.ndarray,
        current_labels: np.ndarray,
        previous_track_labels: np.ndarray,
        current_track_labels: np.ndarray,
    ) -> tuple[int, int]:
        """Return lost and merged counts from inter-frame label overlap."""


class NumbaNumpyObjectTrackingBackendStrategy(NumbaNumpyDefaultBackend, ObjectTrackingBackendStrategy):
    """Numba implementation of TrackObjects dense-label primitives."""
    def prepare_backend(self) -> None:
        current = np.array([[0, 1], [2, 2]], dtype=np.int32)
        previous = np.array([[0, 1], [1, 0]], dtype=np.int32)
        old_numbers = np.array([0, 1], dtype=np.int32)
        self.label_centers(current)
        request = TrackingFrameRequest(current, previous, old_numbers, 1, 5)
        self.track_by_overlap(request)
        self.track_by_distance(request)
        self.overlap_transition_counts(
            previous,
            current,
            old_numbers,
            np.array([1, 2], dtype=np.int32),
        )

    def label_centers(self, labels: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        labels_array = np.asarray(labels)
        label_count = int(labels_array.max()) if labels_array.size else 0
        if label_count == 0:
            return (np.array([], dtype=np.float64), np.array([], dtype=np.float64))
        centers = dense_label_centers_2d_numba(np.ascontiguousarray(labels_array), label_count)
        return (centers[1:, 0], centers[1:, 1])

    def track_by_overlap(
        self, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        current = np.asarray(request.current_labels)
        current_count = int(current.max()) if current.size else 0
        return request.for_request_track_by_overlap(current_count, self, current)

    def track_by_distance(
        self, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        current = np.asarray(request.current_labels)
        current_count = int(current.max()) if current.size else 0
        return request.for_request_track_by_distance(current_count, self, current)

    def overlap_transition_counts(
        self,
        previous_labels: np.ndarray,
        current_labels: np.ndarray,
        previous_track_labels: np.ndarray,
        current_track_labels: np.ndarray,
    ) -> tuple[int, int]:
        """Return exact CP-style lost/merged counts without a Python pixel scan."""

        previous = np.asarray(previous_labels, dtype=int).ravel()
        current = np.asarray(current_labels, dtype=int).ravel()
        previous_object_ids = np.unique(previous[previous > 0])
        current_object_ids = np.unique(current[current > 0])
        if previous_object_ids.size == 0:
            return (0, 0)
        if current_object_ids.size == 0:
            return (int(previous_object_ids.size), 0)

        paired_size = min(previous.size, current.size)
        paired_previous = previous[:paired_size]
        paired_current = current[:paired_size]
        overlap_mask = (paired_previous > 0) & (paired_current > 0)
        overlap_pairs = np.unique(
            np.column_stack(
                (paired_previous[overlap_mask], paired_current[overlap_mask])
            ),
            axis=0,
        )

        previous_tracks = np.asarray(previous_track_labels, dtype=int).ravel()
        current_tracks = np.asarray(current_track_labels, dtype=int).ravel()
        current_tracks = np.unique(current_tracks[current_tracks > 0])
        previous_object_tracks = np.zeros(previous_object_ids.size, dtype=int)
        tracked_previous_mask = previous_object_ids <= previous_tracks.size
        previous_object_tracks[tracked_previous_mask] = previous_tracks[
            previous_object_ids[tracked_previous_mask] - 1
        ]
        overlapping_previous_ids = (
            overlap_pairs[:, 0]
            if overlap_pairs.size
            else np.zeros(0, dtype=previous_object_ids.dtype)
        )
        lost_count = np.count_nonzero(
            ~np.isin(previous_object_ids, overlapping_previous_ids)
            & ~np.isin(previous_object_tracks, current_tracks)
        )

        if overlap_pairs.size == 0 or previous_tracks.size == 0:
            return (int(lost_count), 0)
        tracked_pair_mask = overlap_pairs[:, 0] <= previous_tracks.size
        tracked_pairs = overlap_pairs[tracked_pair_mask]
        pair_track_ids = previous_tracks[tracked_pairs[:, 0] - 1]
        positive_track_mask = pair_track_ids > 0
        current_track_pairs = np.unique(
            np.column_stack(
                (
                    tracked_pairs[positive_track_mask, 1],
                    pair_track_ids[positive_track_mask],
                )
            ),
            axis=0,
        )
        if current_track_pairs.size == 0:
            return (int(lost_count), 0)
        _current_ids, distinct_track_counts = np.unique(
            current_track_pairs[:, 0],
            return_counts=True,
        )
        merge_count = np.count_nonzero(distinct_track_counts > 1)
        return (int(lost_count), int(merge_count))

    def _new_track_labels(
        self, object_count: int, max_object_number: int
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        if object_count == 0:
            return (
                np.array([], dtype=int),
                np.zeros(0, dtype=int),
                np.zeros(0, dtype=int),
                max_object_number,
            )
        new_labels = np.arange(1, object_count + 1, dtype=int) + max_object_number
        return (
            new_labels,
            np.zeros(object_count, dtype=int),
            np.zeros(object_count, dtype=int),
            max_object_number + object_count,
        )


class TrackObjectsMethodStrategy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[TrackingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Registered CellProfiler TrackObjects method behavior."""

    __registry_key__ = "method_label"

    @classmethod
    def require_supported_method(cls, method: TrackingMethod) -> None:
        """Validate compiler choices against the actual registered implementations."""
        if method.value not in cls.__registry__:
            raise NotImplementedError(
                "TrackObjects tracking method is not supported by the converter: "
                f"{method.value!r}"
            )

    @classmethod
    def for_method(cls, method: TrackingMethod) -> TrackObjectsMethodStrategy:
        return cls.for_enum_member(method)

    def track(
        self,
        request: TrackingFrameRequest,
        backend_provider: BackendProviderSelectionInput,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Assign stable object identities for the current frame."""
        return self._track_with_backend(
            ObjectTrackingBackendStrategy.for_memory_type(
                backend_provider=backend_provider
            ),
            request,
        )

    def relationship_pairs(
        self,
        request: TrackingFrameRequest,
        parent_object_numbers: np.ndarray,
        backend_provider: BackendProviderSelectionInput,
    ) -> tuple[tuple[int, int], ...]:
        """Return CP's union of forward and reverse frame correspondences."""

        forward_pairs = tuple(
            (int(parent_id), child_id)
            for child_id, parent_id in enumerate(parent_object_numbers, start=1)
            if int(parent_id) > 0
        )
        reverse_pairs = self._reverse_relationship_pairs(
            ObjectTrackingBackendStrategy.for_memory_type(
                backend_provider=backend_provider
            ),
            request,
        )
        return tuple(sorted(set((*forward_pairs, *reverse_pairs))))

    @abstractmethod
    def _track_with_backend(
        self, backend: ObjectTrackingBackendStrategy, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Delegate one frame to the concrete tracking primitive."""

    @abstractmethod
    def _reverse_relationship_pairs(
        self,
        backend: ObjectTrackingBackendStrategy,
        request: TrackingFrameRequest,
    ) -> tuple[tuple[int, int], ...]:
        """Return previous-to-current matches for relationship completeness."""


class OverlapTrackObjectsMethodStrategy(TrackObjectsMethodStrategy):
    """Track objects by maximum overlap between frames."""

    method = TrackingMethod.OVERLAP

    def _track_with_backend(
        self, backend: ObjectTrackingBackendStrategy, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        return backend.track_by_overlap(request)

    def _reverse_relationship_pairs(
        self,
        backend: ObjectTrackingBackendStrategy,
        request: TrackingFrameRequest,
    ) -> tuple[tuple[int, int], ...]:
        del backend
        return request.for_request_reverse_relationship_pairs()


class DistanceTrackObjectsMethodStrategy(TrackObjectsMethodStrategy):
    """Track objects by minimum distance between centroids."""

    method = TrackingMethod.DISTANCE

    def _track_with_backend(
        self, backend: ObjectTrackingBackendStrategy, request: TrackingFrameRequest
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        return backend.track_by_distance(request)

    def _reverse_relationship_pairs(
        self,
        backend: ObjectTrackingBackendStrategy,
        request: TrackingFrameRequest,
    ) -> tuple[tuple[int, int], ...]:
        return request.distance_reverse_relationship_pairs(backend)


@njit(cache=True)
def _track_by_overlap_numba(
    frame: TrackingKernelFrame,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    overlap = np.zeros((frame.current_count + 1, frame.old_count + 1), dtype=np.int64)
    height, width = frame.current_labels.shape
    for y in range(height):
        for x in range(width):
            current_label = int(frame.current_labels[y, x])
            old_label = int(frame.old_labels[y, x])
            if (
                current_label > 0
                and current_label <= frame.current_count
                and (old_label > 0)
                and (old_label <= frame.old_count)
            ):
                overlap[current_label, old_label] += 1
    new_labels = np.zeros(frame.current_count, dtype=np.int64)
    parent_object_numbers = np.zeros(frame.current_count, dtype=np.int64)
    parent_image_numbers = np.zeros(frame.current_count, dtype=np.int64)
    max_object_number = frame.max_object_number
    for current_index in range(frame.current_count):
        current_label = current_index + 1
        best_old = 0
        best_overlap = 0
        for old_label in range(1, frame.old_count + 1):
            current_overlap = overlap[current_label, old_label]
            if current_overlap > best_overlap:
                best_overlap = current_overlap
                best_old = old_label
        if best_old > 0 and best_overlap > 0:
            new_labels[current_index] = frame.old_object_numbers[best_old - 1]
            parent_object_numbers[current_index] = best_old
            parent_image_numbers[current_index] = 1
        else:
            max_object_number += 1
            new_labels[current_index] = max_object_number
    return (new_labels, parent_object_numbers, parent_image_numbers, max_object_number)


@njit(cache=True)
def _track_by_distance_numba(
    frame: TrackingKernelFrame, pixel_radius: int
) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
    current_centers = dense_label_centers_2d_numba(frame.current_labels, frame.current_count)
    old_centers = dense_label_centers_2d_numba(frame.old_labels, frame.old_count)
    new_labels = np.zeros(frame.current_count, dtype=np.int64)
    parent_object_numbers = np.zeros(frame.current_count, dtype=np.int64)
    parent_image_numbers = np.zeros(frame.current_count, dtype=np.int64)
    radius_squared = float(pixel_radius * pixel_radius)
    max_object_number = frame.max_object_number
    for current_index in range(frame.current_count):
        current_label = current_index + 1
        current_y = current_centers[current_label, 0]
        current_x = current_centers[current_label, 1]
        best_old = -1
        best_distance_squared = float((pixel_radius + 1) * (pixel_radius + 1))
        for old_index in range(frame.old_count):
            old_label = old_index + 1
            old_y = old_centers[old_label, 0]
            old_x = old_centers[old_label, 1]
            dy = current_y - old_y
            dx = current_x - old_x
            distance_squared = dy * dy + dx * dx
            if distance_squared < best_distance_squared:
                best_distance_squared = distance_squared
                best_old = old_index
        if best_old >= 0 and best_distance_squared <= radius_squared:
            new_labels[current_index] = frame.old_object_numbers[best_old]
            parent_object_numbers[current_index] = best_old + 1
            parent_image_numbers[current_index] = 1
        else:
            max_object_number += 1
            new_labels[current_index] = max_object_number
    return (new_labels, parent_object_numbers, parent_image_numbers, max_object_number)
