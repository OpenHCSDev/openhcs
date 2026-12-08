from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.core.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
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
    MethodKeyedStrategy,
    NumbaBackendProvider,
)
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin


class SecondaryMethod(CellProfilerEnumAttributeMixin, Enum):
    """CellProfiler IdentifySecondaryObjects segmentation method."""

    __cellprofiler_attribute_names__ = ("requires_threshold",)
    PROPAGATION = ("propagation", True)
    WATERSHED_GRADIENT = ("watershed_gradient", True)
    WATERSHED_IMAGE = ("watershed_image", True)
    DISTANCE_N = ("distance_n", False)
    DISTANCE_B = ("distance_b", True)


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

    def for_request_propagation_backend_provider(self, owner: SecondarySegmentationStrategy) -> BackendProviderInput:
        """Handle request presence for SecondarySegmentationStrategy.propagation_backend_provider."""
        if self.propagation_backend_provider is None:
            return owner.default_propagation_backend_provider
        return self.propagation_backend_provider


class SecondarySegmentationStrategy(
    MethodKeyedStrategy,
    EnumKeyedStrategyMixin[SecondaryMethod], ABC,
    metaclass=AutoRegisterMeta,
):
    """Segmentation strategy for one closed secondary-object method."""

    default_propagation_backend_provider: ClassVar[BackendProviderInput] = (
        DEFAULT_CELLPROFILER_BACKEND_SELECTION
    )

    def segment(self, request: SecondarySegmentationRequest) -> np.ndarray:
        if not request.has_primary_objects:
            return np.zeros_like(request.label_plane)
        return self._segment_non_empty(request)

    def propagate_labels(
        self,
        request: SecondarySegmentationRequest,
        *,
        regularization: float,
        max_distance: float | None = None,
    ) -> np.ndarray:
        """Propagate secondary labels through the configured backend."""
        geometry = CellProfilerPlaneGeometry.from_image_plane(request.image_plane)
        labels = geometry.label_plane(request.seed_labels)
        mask = geometry.binary_mask(request.thresholded)
        return SecondaryPropagationBackendStrategy.for_memory_type(
            backend_provider=self.propagation_backend_provider(request)
        ).propagate(
            request.image_plane, labels, mask, regularization, max_distance=max_distance
        )

    def propagation_backend_provider(
        self, request: SecondarySegmentationRequest
    ) -> BackendProviderInput:
        """Return this method's backend provider when the caller requests default."""
        return request.for_request_propagation_backend_provider(self)

    def watershed_secondary_labels(
        self, request: SecondarySegmentationRequest, watershed_image: np.ndarray
    ) -> np.ndarray:
        """Build secondary labels from watershed markers and object mask."""
        return cellprofiler_legacy_watershed(
            watershed_image,
            markers=request.seed_labels,
            mask=request.object_mask,
            connectivity=np.ones((3, 3), bool),
            backend_provider=request.watershed_backend_provider,
        )

    @abstractmethod
    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        """Segment secondary objects when primary labels are present."""


class DistanceOnlySegmentationStrategy(SecondarySegmentationStrategy):
    method = SecondaryMethod.DISTANCE_N

    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        return SecondaryDistanceTransformBackendStrategy.for_memory_type(
            backend_provider=request.distance_backend_provider
        ).nearest_label_expansion(
            request.seed_labels, float(request.distance_to_dilate)
        )


class DistanceMaskedSegmentationStrategy(SecondarySegmentationStrategy):
    method = SecondaryMethod.DISTANCE_B
    default_propagation_backend_provider = NumbaBackendProvider

    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        labels_out = self.propagate_labels(
            request, regularization=1.0, max_distance=float(request.distance_to_dilate)
        )
        labels = request.label_plane
        labels_out[labels > 0] = labels[labels > 0]
        accepted_labels = np.unique(labels[labels > 0])
        if accepted_labels.size:
            labels_out[~np.isin(labels_out, accepted_labels)] = 0
        return labels_out


class PropagationSegmentationStrategy(SecondarySegmentationStrategy):
    method = SecondaryMethod.PROPAGATION
    default_propagation_backend_provider = NumbaBackendProvider

    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        return self.propagate_labels(
            request, regularization=request.regularization_factor
        )


class GradientWatershedSegmentationStrategy(SecondarySegmentationStrategy):
    method = SecondaryMethod.WATERSHED_GRADIENT

    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        from scipy.ndimage import sobel

        sobel_image = np.abs(sobel(request.image_plane, axis=0)) + np.abs(
            sobel(request.image_plane, axis=1)
        )
        return self.watershed_secondary_labels(request, sobel_image)


class ImageWatershedSegmentationStrategy(SecondarySegmentationStrategy):
    method = SecondaryMethod.WATERSHED_IMAGE

    def _segment_non_empty(self, request: SecondarySegmentationRequest) -> np.ndarray:
        return self.watershed_secondary_labels(request, 1.0 - request.image_plane)
