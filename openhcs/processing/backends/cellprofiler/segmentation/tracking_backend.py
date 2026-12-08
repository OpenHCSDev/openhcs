"""Object tracking backend kernels and method strategies."""

from __future__ import annotations

from abc import ABC, abstractmethod
from enum import Enum

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.processing.backends.cellprofiler.segmentation.tracking_numba_backend import (
    ObjectTrackingBackendStrategy,
    TrackingFrameRequest,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderSelectionInput,
    MethodKeyedStrategy,
)


class TrackingMethod(Enum):
    """CellProfiler TrackObjects tracking method."""

    OVERLAP = "overlap"
    DISTANCE = "distance"
    MEASUREMENTS = "measurements"
    LAP = "lap"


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
