from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraypipe.object_labels.object_label_domain_strategies import DenseObjectLabelConsecutiveRelabelingStrategy
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from metaclass_registry.strategies import EnumKeyedStrategyMixin, enum_key_from_class

from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import MORPH_CONVEX_HULL_OPERATION
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageLabelsFieldsMixin
from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import (
    ObjectCountTransitionStats,
    positive_dense_label_count,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    MethodKeyedStrategy,
)


class CombineObjectsMethod(Enum):
    """Overlap policies exposed by CombineObjects settings."""

    MERGE = "merge"
    PRESERVE = "preserve"
    DISCARD = "discard"
    SEGMENT = "segment"


@dataclass(frozen=True)
class CombineObjectsStats:
    """CellProfiler CombineObjects summary row."""

    slice_index: int
    method: str
    input_objects_x: int
    input_objects_y: int
    output_objects: int


class CombineObjectsStrategy(
    MethodKeyedStrategy[CombineObjectsMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal object-label combination strategy."""

    __registry_key__ = "method_label"

    @abstractmethod
    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        """Return combined labels for this policy."""

    def result(
        self, labels_x: np.ndarray, labels_y: np.ndarray
    ) -> tuple[CombineObjectsStats, np.ndarray]:
        combined_labels = self.combine(labels_x, labels_y)
        method = type(self).method
        if method is None:
            raise TypeError(f"{type(self).__name__} must declare method.")
        return (
            CombineObjectsStats(
                slice_index=0,
                method=method.value,
                input_objects_x=positive_dense_label_count(labels_x),
                input_objects_y=positive_dense_label_count(labels_y),
                output_objects=positive_dense_label_count(combined_labels),
            ),
            combined_labels,
        )


class MergeCombineObjectsStrategy(CombineObjectsStrategy):
    """Merge overlapping objects from two label images into single objects."""

    method = CombineObjectsMethod.MERGE

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt
        from skimage.morphology import label as skimage_label

        initial = np.asarray(labels_x, dtype=np.int32).copy()
        incoming = np.asarray(labels_y, dtype=np.int32).copy()
        if initial.shape != incoming.shape:
            raise ValueError(
                "CombineObjects label inputs must have the same shape; got "
                f"{initial.shape!r} and {incoming.shape!r}."
            )
        if initial.ndim not in (2, 3):
            raise NotImplementedError(
                "CellProfiler CombineObjects merge supports 2-D and 3-D label "
                f"arrays, got {initial.ndim}-D."
            )

        incoming[incoming > 0] += int(initial.max())
        output = np.zeros_like(initial, dtype=np.int32)

        # Preserve objects that occur in only one set before resolving the
        # disputed domain. CellProfiler's Merge policy does not collapse the
        # binary union: pixels from an incoming object that overlaps multiple
        # initial objects are assigned to the nearest initial object.
        undisputed = np.logical_xor(initial > 0, incoming > 0)
        undisputed_initial = np.setdiff1d(
            np.unique(initial[initial > 0]),
            np.unique(initial[~undisputed]),
        )
        initial_mask = np.isin(initial, undisputed_initial)
        output[initial_mask] = initial[initial_mask]
        initial[initial_mask] = 0

        undisputed_incoming = np.setdiff1d(
            np.unique(incoming[incoming > 0]),
            np.unique(incoming[~undisputed]),
        )
        incoming_mask = np.isin(incoming, undisputed_incoming)
        output[incoming_mask] = incoming[incoming_mask]
        incoming[incoming_mask] = 0

        disputed_domain = np.logical_or(initial > 0, incoming > 0)
        if np.any(disputed_domain):
            _distance, nearest_initial_indices = distance_transform_edt(
                initial == 0,
                return_indices=True,
            )
            nearest_initial_labels = initial[tuple(nearest_initial_indices)]
            output[disputed_domain] = nearest_initial_labels[disputed_domain]

        # CellProfiler re-labels the categorical result after applying the
        # selected combination policy.
        return skimage_label(output).astype(np.int32, copy=False)


class PreserveCombineObjectsStrategy(CombineObjectsStrategy):
    """Preserve labels_x and add non-overlapping objects from labels_y."""

    method = CombineObjectsMethod.PRESERVE

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        result = labels_x.copy().astype(np.int32)
        max_label = labels_x.max()
        non_overlapping_mask = (labels_y > 0) & (labels_x == 0)
        if non_overlapping_mask.any():
            y_labels_in_mask = np.unique(labels_y[non_overlapping_mask])
            y_labels_in_mask = y_labels_in_mask[y_labels_in_mask > 0]
            for index, y_label in enumerate(y_labels_in_mask):
                y_object_mask = (labels_y == y_label) & non_overlapping_mask
                result[y_object_mask] = max_label + index + 1
        return result


class DiscardCombineObjectsStrategy(CombineObjectsStrategy):
    """Discard objects from labels_x that overlap labels_y."""

    method = CombineObjectsMethod.DISCARD

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import label as scipy_label

        overlap_mask = (labels_x > 0) & (labels_y > 0)
        overlapping_labels = np.unique(labels_x[overlap_mask])
        result = labels_x.copy().astype(np.int32)
        for label_id in overlapping_labels:
            if label_id > 0:
                result[labels_x == label_id] = 0
        if result.max() > 0:
            result, _ = scipy_label(result > 0)
        return result.astype(np.int32)


class SegmentCombineObjectsStrategy(CombineObjectsStrategy):
    """Segment labels_x using labels_y as watershed markers."""

    method = CombineObjectsMethod.SEGMENT

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt
        from skimage.segmentation import watershed

        binary_x = labels_x > 0
        if not binary_x.any():
            return np.zeros_like(labels_x, dtype=np.int32)
        distance = distance_transform_edt(binary_x)
        markers = labels_y.copy()
        markers[~binary_x] = 0
        if markers.max() == 0:
            return labels_x.astype(np.int32)
        return watershed(-distance, markers, mask=binary_x).astype(np.int32)


class SplitOrMergeOperation(Enum):
    """CellProfiler SplitOrMergeObjects top-level operation."""

    MERGE = "merge"
    SPLIT = "split"

    @property
    def is_merge(self) -> bool:
        return self is SplitOrMergeOperation.MERGE

    @property
    def is_split(self) -> bool:
        return self is SplitOrMergeOperation.SPLIT


class SplitOrMergeMergeMethod(Enum):
    """CellProfiler SplitOrMergeObjects merge selection."""

    DISTANCE = "distance"
    PER_PARENT = "per_parent"


class SplitOrMergeOutputObjectType(Enum):
    """CellProfiler SplitOrMergeObjects per-parent output mode."""

    DISCONNECTED = "disconnected"
    CONVEX_HULL = MORPH_CONVEX_HULL_OPERATION


class SplitOrMergeIntensityMethod(Enum):
    """CellProfiler SplitOrMergeObjects guide-image criterion."""

    CENTROIDS = "centroids"
    CLOSEST_POINT = "closest_point"


@dataclass(frozen=True)
class SplitOrMergeStats(ObjectCountTransitionStats):
    """CellProfiler SplitOrMergeObjects summary row."""

    operation: str


@dataclass(frozen=True)
class SplitOrMergeRequest(ImageLabelsFieldsMixin):
    """Complete semantic request for SplitOrMergeObjects."""

    operation: SplitOrMergeOperation
    merge_method: SplitOrMergeMergeMethod
    output_object_type: SplitOrMergeOutputObjectType
    distance_threshold: int
    use_guide_image: bool
    minimum_intensity_fraction: float
    intensity_method: SplitOrMergeIntensityMethod
    parent_labels: np.ndarray | None
    morphology_backend_provider: BackendProviderInput

    @property
    def input_object_count(self) -> int:
        return positive_dense_label_count(self.labels)

    def require_parent_labels(self) -> np.ndarray:
        """Return parent labels required for per-parent merging, failing loud if absent."""
        if self.parent_labels is None:
            raise ValueError(
                "parent_labels are required when merge_method is PER_PARENT"
            )
        return self.parent_labels


class SplitOrMergeOperationStrategy(
    EnumKeyedStrategyMixin[SplitOrMergeOperation], ABC, metaclass=AutoRegisterMeta
):
    """Nominal implementation for one SplitOrMergeObjects operation."""

    __enum_member_attr__ = "operation"
    operation: ClassVar[SplitOrMergeOperation]

    @classmethod
    def for_operation(
        cls, operation: SplitOrMergeOperation
    ) -> SplitOrMergeOperationStrategy:
        return cls.for_enum_member(operation)

    @abstractmethod
    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for the operation."""


class SplitObjectsStrategy(SplitOrMergeOperationStrategy):
    operation = SplitOrMergeOperation.SPLIT

    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        from scipy.ndimage import label as scipy_label

        output_labels, _ = scipy_label(
            request.labels > 0, structure=np.ones((3, 3), bool)
        )
        return output_labels


class MergeObjectsStrategy(SplitOrMergeOperationStrategy):
    operation = SplitOrMergeOperation.MERGE

    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        if not request.operation.is_merge:
            raise ValueError(
                f"MergeObjectsStrategy cannot execute {request.operation!r}."
            )
        return SplitOrMergeMergeMethodStrategy.for_method(request.merge_method).merge(
            request
        )


class SplitOrMergeMergeMethodStrategy(
    MethodKeyedStrategy[SplitOrMergeMergeMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal implementation for one SplitOrMergeObjects merge method."""

    __registry_config__ = RegistryConfig(
        registry_dict=LazyDiscoveryDict(enable_cache=False),
        key_attribute="strategy_label",
        key_extractor=enum_key_from_class,
        skip_if_no_key=True,
        discovery_package="openhcs.processing.backends.cellprofiler.morphology_family",
    )
    method: ClassVar[SplitOrMergeMergeMethod]

    @abstractmethod
    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for the merge method."""


class DistanceSplitOrMergeMergeMethodStrategy(SplitOrMergeMergeMethodStrategy):
    method = SplitOrMergeMergeMethod.DISTANCE

    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        from scipy.ndimage import distance_transform_edt, label as scipy_label

        mask = request.labels > 0
        if request.distance_threshold > 0:
            distance = distance_transform_edt(~mask)
            mask = distance < request.distance_threshold / 2.0 + 1
        output_labels, _ = scipy_label(mask, structure=np.ones((3, 3), bool))
        output_labels[request.labels == 0] = 0
        if request.use_guide_image:
            output_labels = SplitOrMergeGuideImageFilter().filter(
                request.labels,
                output_labels,
                request.image,
                request.minimum_intensity_fraction,
                request.intensity_method,
            )
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_labels(
            output_labels
        ).relabel(output_labels)


class SplitOrMergeGuideImageFilter:
    """Guide-image filtering policy for distance-based object merging."""

    def filter(
        self,
        original_labels: np.ndarray,
        merged_labels: np.ndarray,
        image: np.ndarray,
        minimum_intensity_fraction: float,
        intensity_method: SplitOrMergeIntensityMethod,
    ) -> np.ndarray:
        if intensity_method is not SplitOrMergeIntensityMethod.CLOSEST_POINT:
            return merged_labels.copy()
        from scipy.ndimage import distance_transform_edt, label as scipy_label

        _, indices = distance_transform_edt(original_labels == 0, return_indices=True)
        closest_i, closest_j = indices
        object_intensity = image[closest_i, closest_j] * minimum_intensity_fraction
        valid_mask = (original_labels > 0) | (image >= object_intensity)
        output_labels, _ = scipy_label(
            valid_mask & (merged_labels > 0), structure=np.ones((3, 3), bool)
        )
        output_labels[original_labels == 0] = 0
        return output_labels


class SplitOrMergeConvexHull:
    """Convex-hull fill policy for per-parent merged labels."""

    def labels(
        self, labels: np.ndarray, morphology: MorphologyBackendStrategy
    ) -> np.ndarray:
        output = np.zeros_like(labels)
        unique_labels = np.unique(labels)
        unique_labels = unique_labels[unique_labels > 0]
        for label_id in unique_labels:
            mask = labels == label_id
            coords = np.argwhere(mask)
            if len(coords) < 3:
                output[mask] = label_id
                continue
            min_row = int(coords[:, 0].min())
            max_row = int(coords[:, 0].max()) + 1
            min_col = int(coords[:, 1].min())
            max_col = int(coords[:, 1].max()) + 1
            hull = morphology.convex_hull_image(mask[min_row:max_row, min_col:max_col])
            output[min_row:max_row, min_col:max_col][hull] = label_id
        return output


class MidpointPreservationPolicy:
    """CellProfiler midpoint preservation for labels lost during erosion."""

    def preserve_missing_labels(
        self, labels: np.ndarray, eroded: np.ndarray, missing_labels: np.ndarray
    ) -> np.ndarray:
        for label_id in missing_labels:
            label_positions = np.argwhere(labels == label_id)
            if label_positions.size == 0:
                continue
            lower = label_positions.min(axis=0)
            upper = label_positions.max(axis=0) + 1
            expanded_lower = np.maximum(lower - 1, 0)
            expanded_upper = np.minimum(upper + 1, labels.shape)
            expanded_slices = tuple(
                (
                    slice(int(start), int(stop))
                    for start, stop in zip(expanded_lower, expanded_upper, strict=True)
                )
            )
            inner_slices = tuple(
                (
                    slice(int(start - expanded_start), int(stop - expanded_start))
                    for start, stop, expanded_start in zip(
                        lower, upper, expanded_lower, strict=True
                    )
                )
            )
            output_slices = tuple(
                (
                    slice(int(start), int(stop))
                    for start, stop in zip(lower, upper, strict=True)
                )
            )
            binary = labels[expanded_slices] == label_id
            midpoint = self.midpoint_distance(binary)[inner_slices]
            eroded_region = eroded[output_slices]
            eroded_region[midpoint == np.max(midpoint)] = label_id
        return eroded

    def midpoint_distance(self, binary: np.ndarray) -> np.ndarray:
        import scipy.ndimage

        return scipy.ndimage.distance_transform_edt(binary)

    @classmethod
    def for_footprint(cls, footprint: np.ndarray) -> MidpointPreservationPolicy:
        if SimpleDiskMidpointPreservationPolicy.matches(footprint):
            return SimpleDiskMidpointPreservationPolicy()
        return cls()


class SimpleDiskMidpointPreservationPolicy(MidpointPreservationPolicy):
    """CellProfiler's optimized disk-1 behavior restores entire missing labels."""

    @classmethod
    def matches(cls, footprint: np.ndarray) -> bool:
        import skimage.morphology

        return (
            footprint.ndim == 2
            and footprint.shape == (3, 3)
            and np.array_equal(footprint, skimage.morphology.disk(1))
        )

    def preserve_missing_labels(
        self, labels: np.ndarray, eroded: np.ndarray, missing_labels: np.ndarray
    ) -> np.ndarray:
        return eroded + labels * np.isin(labels, missing_labels)
