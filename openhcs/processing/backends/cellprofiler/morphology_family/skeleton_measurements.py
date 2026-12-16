from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

import numpy as np
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue

from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ObjectSliceMeasurementFieldsMixin,
)
import scipy.ndimage
from skimage.morphology import remove_small_holes
from skimage.morphology import skeletonize

SeedObjectLabelsInput = Annotated[
    ObjectLabelValue,
    (
        "Seed-object labels that assign skeleton pixels, branches, and endpoint "
        "measurements to their originating objects."
    ),
]


EIGHT_NEIGHBOR_KERNEL = np.array([[1, 1, 1], [1, 0, 1], [1, 1, 1]], dtype=np.uint8)


@dataclass(frozen=True, slots=True)
class SkeletonMeasurement(MeasurementFeatureRecord):
    """Measurements from skeleton analysis."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    branches: int
    endpoints: int


@dataclass(frozen=True, slots=True)
class ObjectSkeletonMeasurement(ObjectSliceMeasurementFieldsMixin):
    """Measurements for skeleton branching structures per seed object."""

    number_trunks: int
    number_non_trunk_branches: int
    number_branch_ends: int
    total_skeleton_length: float


@dataclass(frozen=True, slots=True)
class ObjectSkeletonSliceResult:
    """Measurements and the exact CellProfiler branchpoint visualization."""

    measurements: tuple[ObjectSkeletonMeasurement, ...]
    branchpoint_image: np.ndarray


def measure_skeleton_neighborhood(
    image: np.ndarray, *, slice_index: int = 0
) -> SkeletonMeasurement:
    """Compute neighbor-count branches and endpoints for a 2-D or 3-D skeleton."""
    binary = (image > 0).astype(np.uint8)
    padding = np.pad(binary, 1, mode="constant", constant_values=0)
    response = (
        3**binary.ndim
        * scipy.ndimage.uniform_filter(padding.astype(np.float64), size=3)
        - 1
    )
    interior = tuple(slice(1, -1) for _ in range(binary.ndim))
    neighbors = (response * (padding > 0))[interior].astype(np.uint16)
    return SkeletonMeasurement(
        slice_index=slice_index,
        branches=int(np.count_nonzero(neighbors > 2)),
        endpoints=int(np.count_nonzero(neighbors == 1)),
    )


def analyze_object_skeleton_slice(
    skeleton: np.ndarray,
    seed_labels: np.ndarray,
    *,
    slice_index: int = 0,
    fill_small_holes: bool = False,
    maximum_hole_size: int = 10,
) -> ObjectSkeletonSliceResult:
    """Compute seed-relative skeleton measurements for one 2-D plane."""
    labels = seed_labels.astype(np.int32)
    label_count = int(np.max(labels))
    label_range = np.arange(1, label_count + 1, dtype=np.int32)
    radius = 1.5
    extent = int(radius + 0.5)
    yy, xx = np.ogrid[-extent : extent + 1, -extent : extent + 1]
    disk = (xx * xx + yy * yy <= radius * radius).astype(np.uint8)
    dilated_labels = scipy.ndimage.grey_dilation(labels, footprint=disk)
    combined_skeleton = (skeleton > 0) | (dilated_labels > 0)
    closed_labels = scipy.ndimage.grey_erosion(dilated_labels, footprint=disk)
    combined_skeleton = combined_skeleton & ~(closed_labels > 0)
    if fill_small_holes:
        combined_skeleton = remove_small_holes(
            combined_skeleton, area_threshold=maximum_hole_size
        )
    combined_skeleton = skeletonize(combined_skeleton)
    outside_skeleton = combined_skeleton & (dilated_labels == 0)

    distance_map = scipy.ndimage.distance_transform_edt(dilated_labels == 0)
    propagated_labels = dilated_labels.copy()
    max_distance = (
        int(np.max(distance_map[combined_skeleton])) + 1
        if np.any(combined_skeleton)
        else 0
    )
    for _ in range(max_distance):
        dilated = scipy.ndimage.grey_dilation(propagated_labels, size=3)
        propagated_labels = np.where(
            (propagated_labels == 0) & combined_skeleton, dilated, propagated_labels
        )

    combined_skeleton = combined_skeleton & (propagated_labels > 0)
    neighbor_counts = scipy.ndimage.convolve(
        combined_skeleton.astype(np.uint8),
        EIGHT_NEIGHBOR_KERNEL,
        mode="constant",
        cval=0,
    )
    positive_skeleton = combined_skeleton > 0
    branch_points = positive_skeleton & (neighbor_counts > 2)
    end_points = positive_skeleton & (neighbor_counts == 1)
    branching_counts = np.clip(neighbor_counts - 2, 0, 2)
    branching_counts[~combined_skeleton] = 0
    dilated_skeleton = scipy.ndimage.binary_dilation(
        outside_skeleton, structure=np.ones((3, 3))
    )
    branching_counts[~dilated_skeleton] = 0

    nearby_labels = propagated_labels.copy()
    nearby_labels[distance_map > 1.5] = 0
    outside_labels = propagated_labels.copy()
    outside_labels[nearby_labels > 0] = 0
    trunk_counts = np.array(
        [int(np.sum(branching_counts[nearby_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    branch_counts = np.array(
        [int(np.sum(branch_points[outside_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    end_counts = np.array(
        [int(np.sum(end_points[outside_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    outside_propagated = propagated_labels * outside_skeleton.astype(np.int32)
    total_distance = (
        np.zeros(0)
        if len(label_range) == 0
        else np.atleast_1d(
            scipy.ndimage.sum(outside_propagated > 0, outside_propagated, label_range)
        ).astype(float)
    )
    measurements = tuple(
        ObjectSkeletonMeasurement(
            slice_index=slice_index,
            object_label=int(label),
            number_trunks=int(trunk_counts[index]),
            number_non_trunk_branches=int(branch_counts[index]),
            number_branch_ends=int(end_counts[index]),
            total_skeleton_length=(
                float(total_distance[index]) if index < len(total_distance) else 0.0
            ),
        )
        for index, label in enumerate(label_range)
    )
    trunk_mask = (branching_counts > 0) & (nearby_labels != 0)
    branch_mask = branch_points & (outside_labels != 0)
    end_mask = end_points & (outside_labels != 0)
    branchpoint_image = np.zeros((*skeleton.shape, 3), dtype=float)
    branchpoint_image[outside_skeleton, :] = 1
    branchpoint_image[trunk_mask | branch_mask | end_mask, :] = 0
    branchpoint_image[trunk_mask, 0] = 1
    branchpoint_image[branch_mask, 1] = 1
    branchpoint_image[end_mask, 2] = 1
    branchpoint_image[dilated_labels != 0, :] *= 0.875
    branchpoint_image[dilated_labels != 0, :] += 0.1
    return ObjectSkeletonSliceResult(measurements, branchpoint_image)
