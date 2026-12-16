from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest

from openhcs.interop.cellprofiler.object_label_variants import UneditedLabels
from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import CellProfilerPlaneGeometry
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    SecondaryDistanceTransformBackendStrategy,
    SecondaryPropagationBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed import cellprofiler_legacy_watershed
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    BackendProviderSelectionInput,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from scipy.ndimage import sobel


class SecondaryMethod(CellProfilerEnumAttributeMixin, Enum):
    """CellProfiler IdentifySecondaryObjects segmentation method."""

    __cellprofiler_attribute_names__ = ("requires_threshold",)
    PROPAGATION = ("propagation", True)
    WATERSHED_GRADIENT = ("watershed_gradient", True)
    WATERSHED_IMAGE = ("watershed_image", True)
    DISTANCE_N = ("distance_n", False)
    DISTANCE_B = ("distance_b", True)

    def segment(self, request: SecondarySegmentationRequest) -> np.ndarray:
        """Segment secondary objects for this method."""
        if not request.has_primary_objects:
            return np.zeros_like(request.label_plane)
        if self is SecondaryMethod.DISTANCE_N:
            return SecondaryDistanceTransformBackendStrategy.for_memory_type(
                backend_provider=request.distance_backend_provider
            ).nearest_label_expansion(
                request.seed_labels, float(request.distance_to_dilate)
            )
        if self is SecondaryMethod.DISTANCE_B:
            labels_out = request.propagate_labels(
                regularization=1.0,
                max_distance=float(request.distance_to_dilate),
                default_provider=NumbaBackendProvider,
            )
            labels = request.label_plane
            labels_out[labels > 0] = labels[labels > 0]
            accepted_labels = np.unique(labels[labels > 0])
            if accepted_labels.size:
                labels_out[~np.isin(labels_out, accepted_labels)] = 0
            return labels_out
        if self is SecondaryMethod.PROPAGATION:
            return request.propagate_labels(
                regularization=request.regularization_factor,
                default_provider=NumbaBackendProvider,
            )
        if self is SecondaryMethod.WATERSHED_GRADIENT:
            sobel_image = np.abs(sobel(request.image_plane, axis=0)) + np.abs(
                sobel(request.image_plane, axis=1)
            )
            return request.watershed_secondary_labels(sobel_image)
        if self is SecondaryMethod.WATERSHED_IMAGE:
            return request.watershed_secondary_labels(1.0 - request.image_plane)
        raise ValueError(f"Unsupported secondary segmentation method: {self!r}.")


@dataclass(frozen=True)
class SecondarySegmentationRequest:
    """Inputs needed by nominal secondary-object segmentation strategies."""

    inputs: SourceImageObjectLabelBuildRequest
    thresholded: np.ndarray
    distance_to_dilate: int
    regularization_factor: float
    watershed_backend_provider: BackendProviderSelectionInput
    distance_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )
    propagation_backend_provider: BackendProviderInput = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )

    @property
    def has_primary_objects(self) -> bool:
        return self.seed_labels.max() > 0

    @property
    def object_mask(self) -> np.ndarray:
        return self.thresholded | (self.seed_labels > 0)

    @property
    def seed_labels(self) -> np.ndarray:
        seed_labels = self.inputs.variants.get(UneditedLabels)
        if seed_labels is None:
            raise ValueError("Secondary segmentation requires unedited primary labels.")
        return np.asarray(seed_labels, dtype=np.int32)

    @property
    def label_plane(self) -> np.ndarray:
        return np.asarray(self.inputs.labels, dtype=np.int32)

    @property
    def image_plane(self) -> np.ndarray:
        return np.asarray(self.inputs.image)

    def propagate_labels(
        self,
        *,
        regularization: float,
        max_distance: float | None = None,
        default_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    ) -> np.ndarray:
        """Propagate secondary labels through the configured backend."""
        geometry = CellProfilerPlaneGeometry.from_image_plane(self.image_plane)
        labels = geometry.label_plane(self.seed_labels)
        mask = geometry.binary_mask(self.thresholded)
        provider = (
            default_provider
            if self.propagation_backend_provider is None
            else self.propagation_backend_provider
        )
        return SecondaryPropagationBackendStrategy.for_memory_type(
            backend_provider=provider
        ).propagate(
            self.image_plane,
            labels,
            mask,
            regularization,
            max_distance=max_distance,
        )

    def watershed_secondary_labels(self, watershed_image: np.ndarray) -> np.ndarray:
        """Build secondary labels from watershed markers and object mask."""
        return cellprofiler_legacy_watershed(
            watershed_image,
            markers=self.seed_labels,
            mask=self.object_mask,
            connectivity=np.ones((3, 3), bool),
            backend_provider=self.watershed_backend_provider,
        )
