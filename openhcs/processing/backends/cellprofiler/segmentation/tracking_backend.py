"""Object tracking backend kernels and method dispatch."""

from __future__ import annotations

from enum import Enum

import numpy as np

from openhcs.processing.backends.cellprofiler.segmentation.tracking_numba_backend import (
    ObjectTrackingBackendStrategy,
    TrackingFrameRequest,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderSelectionInput,
)


class TrackingMethod(Enum):
    """CellProfiler TrackObjects tracking method."""

    OVERLAP = "overlap"
    DISTANCE = "distance"
    MEASUREMENTS = "measurements"
    LAP = "lap"

    def require_supported(self) -> None:
        """Validate compiler choices against the supported tracking methods."""
        if self not in (TrackingMethod.OVERLAP, TrackingMethod.DISTANCE):
            raise NotImplementedError(
                "TrackObjects tracking method is not supported by the converter: "
                f"{self.value!r}"
            )

    def track(
        self,
        request: TrackingFrameRequest,
        backend_provider: BackendProviderSelectionInput,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        """Assign stable object identities for the current frame."""
        backend = ObjectTrackingBackendStrategy.for_memory_type(
            backend_provider=backend_provider
        )
        if self is TrackingMethod.OVERLAP:
            return backend.track_by_overlap(request)
        if self is TrackingMethod.DISTANCE:
            return backend.track_by_distance(request)
        raise NotImplementedError(
            f"TrackObjects tracking method is not supported: {self.value!r}"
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
        if self is TrackingMethod.OVERLAP:
            reverse_pairs = request.for_request_reverse_relationship_pairs()
        elif self is TrackingMethod.DISTANCE:
            reverse_pairs = request.distance_reverse_relationship_pairs(
                ObjectTrackingBackendStrategy.for_memory_type(
                    backend_provider=backend_provider
                )
            )
        else:
            raise NotImplementedError(
                f"TrackObjects tracking method is not supported: {self.value!r}"
            )
        return tuple(sorted(set((*forward_pairs, *reverse_pairs))))
