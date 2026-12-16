from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraybridge.types import MemoryType
from arraypipe.object_labels.object_label_domain_strategies import DenseObjectLabelConsecutiveRelabelingStrategy

from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import MORPH_CONVEX_HULL_OPERATION
from openhcs.processing.backends.cellprofiler.shared.field_mixins import ImageLabelsFieldsMixin
from openhcs.processing.backends.cellprofiler.morphology_family.morph_stats import (
    ObjectCountTransitionStats,
    positive_dense_label_count,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
)
from scipy.ndimage import distance_transform_edt
from skimage.measure import regionprops
from skimage.morphology import label as skimage_label
from scipy.ndimage import label as scipy_label
from skimage.segmentation import watershed
import scipy.ndimage
import skimage.morphology


class CombineObjectsMethod(Enum):
    """Overlap policies exposed by CombineObjects settings."""

    MERGE = "merge"
    PRESERVE = "preserve"
    DISCARD = "discard"
    SEGMENT = "segment"

    def combine(self, labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
        """Return combined labels for this policy."""
        if self is CombineObjectsMethod.MERGE:
            return _combine_objects_merge(labels_x, labels_y)
        if self is CombineObjectsMethod.PRESERVE:
            return _combine_objects_preserve(labels_x, labels_y)
        if self is CombineObjectsMethod.DISCARD:
            return _combine_objects_discard(labels_x, labels_y)
        return _combine_objects_segment(labels_x, labels_y)

    def result(
        self, labels_x: np.ndarray, labels_y: np.ndarray
    ) -> tuple[CombineObjectsStats, np.ndarray]:
        combined_labels = self.combine(labels_x, labels_y)
        return (
            CombineObjectsStats(
                slice_index=0,
                method=self.value,
                input_objects_x=positive_dense_label_count(labels_x),
                input_objects_y=positive_dense_label_count(labels_y),
                output_objects=positive_dense_label_count(combined_labels),
            ),
            combined_labels,
        )


@dataclass(frozen=True)
class CombineObjectsStats:
    """CellProfiler CombineObjects summary row."""

    slice_index: int
    method: str
    input_objects_x: int
    input_objects_y: int
    output_objects: int


def _combine_objects_merge(labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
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

    return skimage_label(output).astype(np.int32, copy=False)


def _combine_objects_preserve(labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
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


def _combine_objects_discard(labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
    overlap_mask = (labels_x > 0) & (labels_y > 0)
    overlapping_labels = np.unique(labels_x[overlap_mask])
    result = labels_x.copy().astype(np.int32)
    for label_id in overlapping_labels:
        if label_id > 0:
            result[labels_x == label_id] = 0
    if result.max() > 0:
        result, _ = scipy_label(result > 0)
    return result.astype(np.int32)


def _combine_objects_segment(labels_x: np.ndarray, labels_y: np.ndarray) -> np.ndarray:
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

    def execute(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for the operation."""
        if self is SplitOrMergeOperation.SPLIT:
            output_labels, _ = scipy_label(
                request.labels > 0, structure=np.ones((3, 3), bool)
            )
            return output_labels
        return request.merge_method.merge(request)


class SplitOrMergeMergeMethod(Enum):
    """CellProfiler SplitOrMergeObjects merge selection."""

    DISTANCE = "distance"
    PER_PARENT = "per_parent"

    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        """Return output labels for this merge method."""
        if self is SplitOrMergeMergeMethod.DISTANCE:
            mask = request.labels > 0
            if request.distance_threshold > 0:
                distance = distance_transform_edt(~mask)
                mask = distance < request.distance_threshold / 2.0 + 1
            output_labels, _ = scipy_label(mask, structure=np.ones((3, 3), bool))
            output_labels[request.labels == 0] = 0
            if request.use_guide_image:
                output_labels = _filter_split_or_merge_guide_image(
                    request.labels,
                    output_labels,
                    request.image,
                    request.minimum_intensity_fraction,
                    request.intensity_method,
                )
        else:
            parent_labels = request.require_parent_labels()
            output_labels = np.zeros_like(request.labels)
            for prop in regionprops(request.labels):
                child_mask = request.labels == prop.label
                parent_values = parent_labels[child_mask]
                parent_values = parent_values[parent_values > 0]
                if len(parent_values) > 0:
                    output_labels[child_mask] = np.bincount(parent_values).argmax()
                else:
                    output_labels[child_mask] = prop.label
            if request.output_object_type == SplitOrMergeOutputObjectType.CONVEX_HULL:
                output_labels = split_or_merge_convex_hull_labels(
                    output_labels,
                    MorphologyBackendStrategy.for_memory_type(
                        MemoryType.NUMPY,
                        backend_provider=request.morphology_backend_provider,
                    ),
                )
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_value(
            output_labels
        ).relabel()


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


def _filter_split_or_merge_guide_image(
    original_labels: np.ndarray,
    merged_labels: np.ndarray,
    image: np.ndarray,
    minimum_intensity_fraction: float,
    intensity_method: SplitOrMergeIntensityMethod,
) -> np.ndarray:
    """Guide-image filtering policy for distance-based object merging."""
    if intensity_method is not SplitOrMergeIntensityMethod.CLOSEST_POINT:
        return merged_labels.copy()

    _, indices = distance_transform_edt(original_labels == 0, return_indices=True)
    closest_i, closest_j = indices
    object_intensity = image[closest_i, closest_j] * minimum_intensity_fraction
    valid_mask = (original_labels > 0) | (image >= object_intensity)
    output_labels, _ = scipy_label(
        valid_mask & (merged_labels > 0), structure=np.ones((3, 3), bool)
    )
    output_labels[original_labels == 0] = 0
    return output_labels


def split_or_merge_convex_hull_labels(
    labels: np.ndarray, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    """Convex-hull fill policy for per-parent merged labels."""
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

        return (
            footprint.ndim == 2
            and footprint.shape == (3, 3)
            and np.array_equal(footprint, skimage.morphology.disk(1))
        )

    def preserve_missing_labels(
        self, labels: np.ndarray, eroded: np.ndarray, missing_labels: np.ndarray
    ) -> np.ndarray:
        return eroded + labels * np.isin(labels, missing_labels)
