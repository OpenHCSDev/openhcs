from __future__ import annotations

import logging
import time
from dataclasses import dataclass
from typing import ClassVar, TypeAlias

import numpy as np
from arraypipe.object_labels.object_label_domain_strategies import ConsecutiveObjectLabelIdProjection
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import (
    dense_object_label_measurement_row_domain,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
)
from arraypipe.payload.runtime_image_values import (
    ImageMetadataPayload,
    ImagePayload,
    MaskedImagePayload,
)
from arraypipe.payload.runtime_profile import RuntimeProfileLogger
from arraypipe.payload.runtime_tabular_values import MeasurementObjectRowIdentity
from metaclass_registry import AutoRegisterMeta

from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    warmup_image_and_labels,
    warmup_label_payload,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import (
    ObjectIntensityArrays,
    _object_intensity_quantiles,
    _object_intensity_quantiles_3d_batch_numba,
    _object_intensity_quantiles_3d_sparse_batch_numba,
)
from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import ObjectIntensity3DScanResult
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import ShapeMeasurementBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_ordered_label_maximum_indices
from arraypipe.payload.numba_runtime import njit


@dataclass(frozen=True, slots=True)
class ObjectIntensityForegroundIndex:
    """Prepared foreground coordinates for sparse 3-D object-intensity kernels."""

    shape: tuple[int, int, int]
    z_indices: np.ndarray
    y_indices: np.ndarray
    x_indices: np.ndarray
    object_indexes: np.ndarray
    edge_flags: np.ndarray

    @classmethod
    def from_3d_labels(
        cls,
        labels: np.ndarray,
        label_to_index: np.ndarray,
    ) -> ObjectIntensityForegroundIndex:
        label_array = np.ascontiguousarray(labels, dtype=np.int32)
        if label_array.ndim != 3:
            raise ValueError(
                "ObjectIntensityForegroundIndex requires 3-D labels, got "
                f"shape {label_array.shape!r}."
            )
        z_indices, y_indices, x_indices = (
            np.ascontiguousarray(axis, dtype=np.int64)
            for axis in np.nonzero(label_array > 0)
        )
        object_indexes = np.ascontiguousarray(
            label_to_index[label_array[z_indices, y_indices, x_indices]],
            dtype=np.int64,
        )
        valid = object_indexes >= 0
        if not bool(np.all(valid)):
            z_indices = np.ascontiguousarray(z_indices[valid], dtype=np.int64)
            y_indices = np.ascontiguousarray(y_indices[valid], dtype=np.int64)
            x_indices = np.ascontiguousarray(x_indices[valid], dtype=np.int64)
            object_indexes = np.ascontiguousarray(object_indexes[valid], dtype=np.int64)
        edge_flags = _object_intensity_foreground_edges_3d_numba(
            label_array,
            z_indices,
            y_indices,
            x_indices,
        )
        return cls(
            shape=(
                int(label_array.shape[0]),
                int(label_array.shape[1]),
                int(label_array.shape[2]),
            ),
            z_indices=z_indices,
            y_indices=y_indices,
            x_indices=x_indices,
            object_indexes=object_indexes,
            edge_flags=np.ascontiguousarray(edge_flags, dtype=np.bool_),
        )

    @property
    def voxel_count(self) -> int:
        """Return the number of foreground voxels represented by this index."""
        return int(self.object_indexes.size)

    def matches_shape(self, shape: tuple[int, int, int]) -> bool:
        """Return whether this index was prepared for the requested image shape."""
        return self.shape == shape

    def foreground_fraction(self) -> float:
        """Return foreground occupancy relative to the full 3-D volume."""
        volume = int(self.shape[0]) * int(self.shape[1]) * int(self.shape[2])
        if volume <= 0:
            return 0.0
        return float(self.voxel_count) / float(volume)

@njit(cache=True)
def _object_intensity_scan_numba(
    image: np.ndarray,
    labels: np.ndarray,
    object_labels: np.ndarray,
    label_to_index: np.ndarray,
) -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
]:
    height, width = image.shape
    object_count = object_labels.size
    counts = np.zeros(object_count, dtype=np.float64)
    sums = np.zeros(object_count, dtype=np.float64)
    min_values = np.full(object_count, np.inf, dtype=np.float64)
    max_values = np.full(object_count, -np.inf, dtype=np.float64)
    sum_x = np.zeros(object_count, dtype=np.float64)
    sum_y = np.zeros(object_count, dtype=np.float64)
    weighted_x = np.zeros(object_count, dtype=np.float64)
    weighted_y = np.zeros(object_count, dtype=np.float64)

    edge_counts = np.zeros(object_count, dtype=np.float64)
    edge_sums = np.zeros(object_count, dtype=np.float64)
    edge_min_values = np.full(object_count, np.inf, dtype=np.float64)
    edge_max_values = np.full(object_count, -np.inf, dtype=np.float64)

    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0 or label >= label_to_index.size:
                continue
            index = label_to_index[label]
            if index < 0:
                continue
            value = image[y, x]
            if not np.isfinite(value):
                continue

            counts[index] += 1.0
            sums[index] += value
            sum_x[index] += x
            sum_y[index] += y
            weighted_x[index] += x * value
            weighted_y[index] += y * value
            if value < min_values[index]:
                min_values[index] = value
            if value > max_values[index]:
                max_values[index] = value

            if _is_inner_boundary_pixel(labels, y, x, label):
                edge_counts[index] += 1.0
                edge_sums[index] += value
                if value < edge_min_values[index]:
                    edge_min_values[index] = value
                if value > edge_max_values[index]:
                    edge_max_values[index] = value

    means = np.zeros(object_count, dtype=np.float64)
    stds = np.zeros(object_count, dtype=np.float64)
    edge_means = np.zeros(object_count, dtype=np.float64)
    edge_stds = np.zeros(object_count, dtype=np.float64)
    mass_displacement = np.zeros(object_count, dtype=np.float64)
    center_mass_x = np.zeros(object_count, dtype=np.float64)
    center_mass_y = np.zeros(object_count, dtype=np.float64)
    for index in range(object_count):
        if counts[index] > 0.0:
            means[index] = sums[index] / counts[index]
            center_x = sum_x[index] / counts[index]
            center_y = sum_y[index] / counts[index]
            if sums[index] != 0.0:
                center_mass_x[index] = weighted_x[index] / sums[index]
                center_mass_y[index] = weighted_y[index] / sums[index]
            diff_x = center_x - center_mass_x[index]
            diff_y = center_y - center_mass_y[index]
            mass_displacement[index] = np.sqrt(diff_x * diff_x + diff_y * diff_y)
        else:
            min_values[index] = 0.0
            max_values[index] = 0.0

        if edge_counts[index] > 0.0:
            edge_means[index] = edge_sums[index] / edge_counts[index]
        else:
            edge_min_values[index] = 0.0
            edge_max_values[index] = 0.0

    stds, edge_stds = _object_intensity_std_2d_numba(
        image,
        labels,
        label_to_index,
        means,
        edge_means,
    )

    return (
        counts,
        sums,
        means,
        stds,
        min_values,
        max_values,
        edge_sums,
        edge_means,
        edge_stds,
        edge_min_values,
        edge_max_values,
        mass_displacement,
        center_mass_x,
        center_mass_y,
    )

@njit(cache=True)
def _is_inner_boundary_pixel(
    labels: np.ndarray,
    y: int,
    x: int,
    label: int,
) -> bool:
    height, width = labels.shape
    if y > 0 and labels[y - 1, x] != label:
        return True
    if y + 1 < height and labels[y + 1, x] != label:
        return True
    if x > 0 and labels[y, x - 1] != label:
        return True
    if x + 1 < width and labels[y, x + 1] != label:
        return True
    return False

@njit(cache=True)
def _object_intensity_std_2d_numba(
    image: np.ndarray,
    labels: np.ndarray,
    label_to_index: np.ndarray,
    means: np.ndarray,
    edge_means: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    object_count = means.size
    variance_sums = np.zeros(object_count, dtype=np.float64)
    counts = np.zeros(object_count, dtype=np.float64)
    edge_variance_sums = np.zeros(object_count, dtype=np.float64)
    edge_counts = np.zeros(object_count, dtype=np.float64)
    height, width = image.shape
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0 or label >= label_to_index.size:
                continue
            index = label_to_index[label]
            if index < 0:
                continue
            value = image[y, x]
            if not np.isfinite(value):
                continue
            diff = value - means[index]
            variance_sums[index] += diff * diff
            counts[index] += 1.0
            if _is_inner_boundary_pixel(labels, y, x, label):
                edge_diff = value - edge_means[index]
                edge_variance_sums[index] += edge_diff * edge_diff
                edge_counts[index] += 1.0

    stds = np.zeros(object_count, dtype=np.float64)
    edge_stds = np.zeros(object_count, dtype=np.float64)
    for index in range(object_count):
        if counts[index] > 0.0:
            stds[index] = np.sqrt(variance_sums[index] / counts[index])
        if edge_counts[index] > 0.0:
            edge_stds[index] = np.sqrt(edge_variance_sums[index] / edge_counts[index])
    return stds, edge_stds

@njit(cache=True)
def _init_3d_batch_accumulators_numba(image_count: int, object_count: int):
    shape = (image_count, object_count)
    return (
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.full(shape, np.inf, dtype=np.float64),
        np.full(shape, -np.inf, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.full(shape, np.inf, dtype=np.float64),
        np.full(shape, -np.inf, dtype=np.float64),
    )

@njit(cache=True)
def _accumulate_3d_batch_voxel_numba(
    images: np.ndarray,
    z_index: int,
    y_index: int,
    x_index: int,
    object_index: int,
    is_edge: bool,
    accum,
) -> None:
    (
        counts,
        sums,
        min_values,
        max_values,
        sum_x,
        sum_y,
        sum_z,
        weighted_x,
        weighted_y,
        weighted_z,
        edge_counts,
        edge_sums,
        edge_min_values,
        edge_max_values,
    ) = accum
    for image_index in range(images.shape[0]):
        value = images[image_index, z_index, y_index, x_index]
        if not np.isfinite(value):
            continue
        counts[image_index, object_index] += 1.0
        sums[image_index, object_index] += value
        sum_x[image_index, object_index] += x_index
        sum_y[image_index, object_index] += y_index
        sum_z[image_index, object_index] += z_index
        weighted_x[image_index, object_index] += x_index * value
        weighted_y[image_index, object_index] += y_index * value
        weighted_z[image_index, object_index] += z_index * value
        if value < min_values[image_index, object_index]:
            min_values[image_index, object_index] = value
        if value > max_values[image_index, object_index]:
            max_values[image_index, object_index] = value
        if is_edge:
            edge_counts[image_index, object_index] += 1.0
            edge_sums[image_index, object_index] += value
            if value < edge_min_values[image_index, object_index]:
                edge_min_values[image_index, object_index] = value
            if value > edge_max_values[image_index, object_index]:
                edge_max_values[image_index, object_index] = value

@njit(cache=True)
def _finalize_3d_batch_means_numba(
    accum,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    (
        counts,
        sums,
        min_values,
        max_values,
        sum_x,
        sum_y,
        sum_z,
        weighted_x,
        weighted_y,
        weighted_z,
        edge_counts,
        edge_sums,
        edge_min_values,
        edge_max_values,
    ) = accum
    image_count, object_count = counts.shape
    means = np.zeros((image_count, object_count), dtype=np.float64)
    edge_means = np.zeros((image_count, object_count), dtype=np.float64)
    mass_displacement = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_x = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_y = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_z = np.zeros((image_count, object_count), dtype=np.float64)
    for image_index in range(image_count):
        for object_index in range(object_count):
            count = counts[image_index, object_index]
            if count > 0.0:
                total = sums[image_index, object_index]
                means[image_index, object_index] = total / count
                center_x = sum_x[image_index, object_index] / count
                center_y = sum_y[image_index, object_index] / count
                center_z = sum_z[image_index, object_index] / count
                if total != 0.0:
                    center_mass_x[image_index, object_index] = (
                        weighted_x[image_index, object_index] / total
                    )
                    center_mass_y[image_index, object_index] = (
                        weighted_y[image_index, object_index] / total
                    )
                    center_mass_z[image_index, object_index] = (
                        weighted_z[image_index, object_index] / total
                    )
                diff_x = center_x - center_mass_x[image_index, object_index]
                diff_y = center_y - center_mass_y[image_index, object_index]
                diff_z = center_z - center_mass_z[image_index, object_index]
                mass_displacement[image_index, object_index] = np.sqrt(
                    diff_x * diff_x + diff_y * diff_y + diff_z * diff_z
                )
            else:
                min_values[image_index, object_index] = 0.0
                max_values[image_index, object_index] = 0.0

            if edge_counts[image_index, object_index] > 0.0:
                edge_means[image_index, object_index] = (
                    edge_sums[image_index, object_index]
                    / edge_counts[image_index, object_index]
                )
            else:
                edge_min_values[image_index, object_index] = 0.0
                edge_max_values[image_index, object_index] = 0.0
    return (
        means,
        edge_means,
        mass_displacement,
        center_mass_x,
        center_mass_y,
        center_mass_z,
    )

@njit(cache=True)
def _accumulate_3d_batch_variance_voxel_numba(
    images: np.ndarray,
    z_index: int,
    y_index: int,
    x_index: int,
    object_index: int,
    is_edge: bool,
    means: np.ndarray,
    edge_means: np.ndarray,
    var_accum,
) -> None:
    variance_sums, counts, edge_variance_sums, edge_counts = var_accum
    for image_index in range(images.shape[0]):
        value = images[image_index, z_index, y_index, x_index]
        if not np.isfinite(value):
            continue
        diff = value - means[image_index, object_index]
        variance_sums[image_index, object_index] += diff * diff
        counts[image_index, object_index] += 1.0
        if is_edge:
            edge_diff = value - edge_means[image_index, object_index]
            edge_variance_sums[image_index, object_index] += edge_diff * edge_diff
            edge_counts[image_index, object_index] += 1.0

@njit(cache=True)
def _finalize_3d_batch_stds_numba(var_accum) -> tuple[np.ndarray, np.ndarray]:
    variance_sums, counts, edge_variance_sums, edge_counts = var_accum
    image_count, object_count = counts.shape
    stds = np.zeros((image_count, object_count), dtype=np.float64)
    edge_stds = np.zeros((image_count, object_count), dtype=np.float64)
    for image_index in range(image_count):
        for object_index in range(object_count):
            if counts[image_index, object_index] > 0.0:
                stds[image_index, object_index] = np.sqrt(
                    variance_sums[image_index, object_index]
                    / counts[image_index, object_index]
                )
            if edge_counts[image_index, object_index] > 0.0:
                edge_stds[image_index, object_index] = np.sqrt(
                    edge_variance_sums[image_index, object_index]
                    / edge_counts[image_index, object_index]
                )
    return stds, edge_stds

@njit(cache=True)
def _object_intensity_scan_3d_batch_numba(
    images: np.ndarray,
    labels: np.ndarray,
    object_labels: np.ndarray,
    label_to_index: np.ndarray,
) -> ObjectIntensity3DScanResult:
    image_count, z_size, y_size, x_size = images.shape
    accum = _init_3d_batch_accumulators_numba(image_count, object_labels.size)
    for z_index in range(z_size):
        for y_index in range(y_size):
            for x_index in range(x_size):
                label = labels[z_index, y_index, x_index]
                if label <= 0 or label >= label_to_index.size:
                    continue
                object_index = label_to_index[label]
                if object_index < 0:
                    continue
                is_edge = _is_inner_boundary_voxel(
                    labels, z_index, y_index, x_index, label
                )
                _accumulate_3d_batch_voxel_numba(
                    images, z_index, y_index, x_index, object_index, is_edge, accum
                )
    means, edge_means, mass_displacement, center_mass_x, center_mass_y, center_mass_z = (
        _finalize_3d_batch_means_numba(accum)
    )
    stds, edge_stds = _object_intensity_std_3d_batch_numba(
        images, labels, label_to_index, means, edge_means
    )
    return (
        accum[0],
        accum[1],
        means,
        stds,
        accum[2],
        accum[3],
        accum[11],
        edge_means,
        edge_stds,
        accum[12],
        accum[13],
        mass_displacement,
        center_mass_x,
        center_mass_y,
        center_mass_z,
    )

@njit(cache=True)
def _is_inner_boundary_voxel(
    labels: np.ndarray,
    z_index: int,
    y_index: int,
    x_index: int,
    label: int,
) -> bool:
    z_size, y_size, x_size = labels.shape
    if z_index > 0 and labels[z_index - 1, y_index, x_index] != label:
        return True
    if z_index + 1 < z_size and labels[z_index + 1, y_index, x_index] != label:
        return True
    if y_index > 0 and labels[z_index, y_index - 1, x_index] != label:
        return True
    if y_index + 1 < y_size and labels[z_index, y_index + 1, x_index] != label:
        return True
    if x_index > 0 and labels[z_index, y_index, x_index - 1] != label:
        return True
    if x_index + 1 < x_size and labels[z_index, y_index, x_index + 1] != label:
        return True
    return False

@njit(cache=True)
def _object_intensity_std_3d_batch_numba(
    images: np.ndarray,
    labels: np.ndarray,
    label_to_index: np.ndarray,
    means: np.ndarray,
    edge_means: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    image_count, z_size, y_size, x_size = images.shape
    shape = (image_count, means.shape[1])
    var_accum = (
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
    )
    for z_index in range(z_size):
        for y_index in range(y_size):
            for x_index in range(x_size):
                label = labels[z_index, y_index, x_index]
                if label <= 0 or label >= label_to_index.size:
                    continue
                object_index = label_to_index[label]
                if object_index < 0:
                    continue
                is_edge = _is_inner_boundary_voxel(
                    labels, z_index, y_index, x_index, label
                )
                _accumulate_3d_batch_variance_voxel_numba(
                    images,
                    z_index,
                    y_index,
                    x_index,
                    object_index,
                    is_edge,
                    means,
                    edge_means,
                    var_accum,
                )
    return _finalize_3d_batch_stds_numba(var_accum)

@njit(cache=True)
def _object_intensity_foreground_edges_3d_numba(
    labels: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
) -> np.ndarray:
    edge_flags = np.zeros(z_indices.size, dtype=np.bool_)
    for index in range(z_indices.size):
        z_index = int(z_indices[index])
        y_index = int(y_indices[index])
        x_index = int(x_indices[index])
        label = int(labels[z_index, y_index, x_index])
        edge_flags[index] = _is_inner_boundary_voxel(
            labels,
            z_index,
            y_index,
            x_index,
            label,
        )
    return edge_flags



@njit(cache=True)
def _object_intensity_std_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    edge_flags: np.ndarray,
    means: np.ndarray,
    edge_means: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    shape = (images.shape[0], means.shape[1])
    var_accum = (
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
        np.zeros(shape, dtype=np.float64),
    )
    for foreground_index in range(object_indexes.size):
        _accumulate_3d_batch_variance_voxel_numba(
            images,
            int(z_indices[foreground_index]),
            int(y_indices[foreground_index]),
            int(x_indices[foreground_index]),
            int(object_indexes[foreground_index]),
            bool(edge_flags[foreground_index]),
            means,
            edge_means,
            var_accum,
        )
    return _finalize_3d_batch_stds_numba(var_accum)

@njit(cache=True)
def _object_intensity_scan_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    edge_flags: np.ndarray,
    object_count: int,
) -> ObjectIntensity3DScanResult:
    accum = _init_3d_batch_accumulators_numba(images.shape[0], object_count)
    for foreground_index in range(object_indexes.size):
        _accumulate_3d_batch_voxel_numba(
            images,
            int(z_indices[foreground_index]),
            int(y_indices[foreground_index]),
            int(x_indices[foreground_index]),
            int(object_indexes[foreground_index]),
            bool(edge_flags[foreground_index]),
            accum,
        )
    means, edge_means, mass_displacement, center_mass_x, center_mass_y, center_mass_z = (
        _finalize_3d_batch_means_numba(accum)
    )
    stds, edge_stds = _object_intensity_std_3d_sparse_batch_numba(
        images,
        z_indices,
        y_indices,
        x_indices,
        object_indexes,
        edge_flags,
        means,
        edge_means,
    )
    return (
        accum[0],
        accum[1],
        means,
        stds,
        accum[2],
        accum[3],
        accum[11],
        edge_means,
        edge_stds,
        accum[12],
        accum[13],
        mass_displacement,
        center_mass_x,
        center_mass_y,
        center_mass_z,
    )


logger = logging.getLogger(__name__)


ImageIntensityOutput: TypeAlias = np.ndarray | ImageMetadataPayload | MaskedImagePayload


ObjectIntensityLabelInput = ObjectLabelValue | np.ndarray


@dataclass(frozen=True)
class ObjectIntensityPreparedLabels:
    """Prepared object-label domain reused across same-label intensity images."""

    source: ObjectIntensityLabelInput
    dense_labels: np.ndarray
    object_domain: tuple[int, ...]
    projection: ConsecutiveObjectLabelIdProjection
    relabeled_labels: np.ndarray
    label_to_index: np.ndarray
    foreground_index: ObjectIntensityForegroundIndex | None = None

    @classmethod
    def from_source(
        cls, labels: ObjectIntensityLabelInput, dense_labels: np.ndarray
    ) -> ObjectIntensityPreparedLabels:
        label_array = np.ascontiguousarray(dense_labels, dtype=np.int32)
        projection = ConsecutiveObjectLabelIdProjection.from_dense_array(label_array)
        relabeled_labels = np.ascontiguousarray(
            projection.relabel_numpy_array(dtype=np.int32), dtype=np.int32
        )
        label_to_index = cls.label_to_index_for_projection(projection)
        foreground_index = (
            ObjectIntensityForegroundIndex.from_3d_labels(
                relabeled_labels, label_to_index
            )
            if relabeled_labels.ndim == 3
            else None
        )
        return cls(
            source=labels,
            dense_labels=label_array,
            object_domain=dense_object_label_measurement_row_domain(
                labels, projection.positive_label_ids
            ),
            projection=projection,
            relabeled_labels=relabeled_labels,
            label_to_index=label_to_index,
            foreground_index=foreground_index,
        )

    @classmethod
    def from_measurement(
        cls, *, image: object, labels: ObjectIntensityLabelInput, slice_index: int
    ) -> ObjectIntensityPreparedLabels:
        del image, slice_index
        return cls.from_source(
            labels,
            object_label_dense_array(labels, dtype=np.int32),
        )

    @staticmethod
    def label_to_index_for_projection(
        projection: ConsecutiveObjectLabelIdProjection,
    ) -> np.ndarray:
        label_to_index = np.full(projection.object_count + 1, -1, dtype=np.int64)
        if projection.has_objects:
            label_to_index[1:] = np.arange(projection.object_count, dtype=np.int64)
        return label_to_index

    @property
    def object_labels(self) -> np.ndarray:
        return self.projection.positive_label_ids.astype(np.int32, copy=False)

    @property
    def object_count(self) -> int:
        return self.projection.object_count

    @classmethod
    def coerce_optional(cls, raw: object) -> ObjectIntensityPreparedLabels | None:
        """Validate an optional prepared-labels carrier from runtime kwargs."""
        if raw is None or isinstance(raw, cls):
            return raw
        raise TypeError(
            f"object_intensity_prepared_labels must be ObjectIntensityPreparedLabels or None; got {type(raw).__name__}."
        )

    def maximum_intensity_positions(
        self,
        image: np.ndarray,
        *,
        backend_provider: BackendProviderInput,
    ) -> tuple[np.ndarray, ...]:
        """Return CellProfiler 4.2 maximum positions in this label domain."""
        label_ids = np.arange(1, self.object_count + 1, dtype=np.int32)
        valid_foreground = (self.relabeled_labels > 0) & np.isfinite(image)
        shape_backend = ShapeMeasurementBackendStrategy.for_memory_type(
            MemoryType.NUMPY,
            backend_provider=backend_provider,
        )
        positions = shape_backend.maximum_position_of_labels(
            image,
            self.relabeled_labels,
            label_ids,
            mask=valid_foreground,
        )
        if not bool(np.any(valid_foreground)):
            return positions
        measured_labels = np.unique(self.relabeled_labels[valid_foreground])
        unmeasured = ~np.isin(label_ids, measured_labels)
        if not bool(np.any(unmeasured)):
            return positions
        first_foreground_position = np.argwhere(valid_foreground)[0]
        return tuple(
            np.where(unmeasured, first_foreground_position[axis], coordinates)
            for axis, coordinates in enumerate(positions)
        )

    @property
    def measurement_row_identity(self) -> MeasurementObjectRowIdentity | None:
        """Return the row identity declared by the prepared label plane domain."""
        return ImagePayload.of(self.source).prepared_measurement_row_identity(
            MeasurementObjectRowIdentity.LABEL_ID
        )


class ObjectIntensityBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Numba-accelerated NumPy object-intensity operations keyed by memory type/provider."""

    sparse_foreground_max_fraction: ClassVar[float] = 0.6

    def maximum_intensity_positions_batch(
        self,
        images: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
    ) -> tuple[tuple[np.ndarray, ...], ...]:
        """Return exact maximum positions without repeating foreground scans."""
        if not bool(np.all(np.isfinite(images))):
            return tuple(
                labels.maximum_intensity_positions(
                    image,
                    backend_provider=self.backend_provider,
                )
                for image in images
            )

        foreground_index = labels.foreground_index
        image_batch = np.asarray(images)
        image_shape = image_batch.shape[1:]
        if foreground_index is None or not foreground_index.matches_shape(image_shape):
            raise ValueError(
                "Batched 3-D maximum positions require a matching prepared "
                "foreground index."
            )

        z_indices = foreground_index.z_indices
        y_indices = foreground_index.y_indices
        x_indices = foreground_index.x_indices
        source_positions = (
            z_indices * (image_shape[1] * image_shape[2])
            + y_indices * image_shape[2]
            + x_indices
        )
        flat_images = image_batch.reshape((image_batch.shape[0], -1))
        requested_indexes = np.arange(labels.object_count, dtype=np.int64)
        positions: list[tuple[np.ndarray, ...]] = []
        for flat_image in flat_images:
            order = _numpy124_ordered_label_maximum_indices(
                flat_image[source_positions],
                foreground_index.object_indexes,
                requested_indexes,
                labels.object_count - 1,
            )
            maximum_positions = np.zeros(labels.object_count, dtype=np.int64)
            maximum_positions[foreground_index.object_indexes[order]] = (
                source_positions[order]
            )
            positions.append(
                tuple(
                    np.asarray(coordinates, dtype=np.float64)
                    for coordinates in np.unravel_index(
                        maximum_positions,
                        image_shape,
                    )
                )
            )
        return tuple(positions)

    def measure_prepared(
        self, image: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        image_array = np.ascontiguousarray(image)
        label_array = labels.dense_labels
        if image_array.ndim != 2 or label_array.ndim != 2:
            if image_array.ndim == 3 and label_array.ndim == 3:
                return self._measure_3d_prepared(image_array, labels)
            raise NotImplementedError(
                "NumPy object-intensity requires prepared labels in the exact image "
                f"domain; got image shape {image_array.shape!r} and label shape "
                f"{label_array.shape!r}."
            )
        if image_array.shape != label_array.shape:
            raise ValueError("image and labels must have matching shapes.")
        object_labels = labels.object_labels
        object_count = labels.object_count
        if object_count == 0:
            return ObjectIntensityArrays.empty(object_labels)
        arrays = _object_intensity_scan_numba(
            image_array, labels.relabeled_labels, object_labels, labels.label_to_index
        )
        quantiles = _object_intensity_quantiles(
            image_array,
            labels.relabeled_labels,
            object_labels,
            labels.label_to_index,
            arrays[0].astype(np.int64, copy=False),
        )
        return ObjectIntensityArrays.from_2d_scan_result(
            object_labels=object_labels,
            scan_result=arrays,
            quantile_result=quantiles,
        ).with_max_intensity_positions(
            labels.maximum_intensity_positions(
                image_array,
                backend_provider=self.backend_provider,
            )
        )

    def measure_prepared_batch(
        self, images: tuple[np.ndarray, ...], labels: ObjectIntensityPreparedLabels
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure a homogeneous 3-D image batch against one label domain."""
        if not images:
            return ()
        image_arrays = tuple((np.ascontiguousarray(image) for image in images))
        if not all((image.ndim == 3 for image in image_arrays)):
            return tuple((self.measure_prepared(image, labels) for image in images))
        image_shape = image_arrays[0].shape
        if any((image.shape != image_shape for image in image_arrays)):
            raise ValueError("Batched object-intensity images must share shape.")
        relabeled_labels = labels.relabeled_labels
        if relabeled_labels.ndim != 3:
            return tuple((self.measure_prepared(image, labels) for image in images))
        if image_shape != relabeled_labels.shape:
            raise ValueError("image and labels must have matching shapes.")
        object_labels = labels.object_labels
        if labels.object_count == 0:
            return tuple(
                (ObjectIntensityArrays.empty(object_labels) for _image in images)
            )
        image_batch = np.ascontiguousarray(np.stack(image_arrays, axis=0))
        label_array = np.ascontiguousarray(relabeled_labels, dtype=np.int32)
        sparse_foreground_index = self._sparse_foreground_index_for_batch(
            labels, image_shape
        )
        if sparse_foreground_index is not None:
            measured_arrays = self._measure_sparse_prepared_batch(
                image_batch, labels, sparse_foreground_index
            )
        else:
            scan_started_at = time.perf_counter()
            scan_result = _object_intensity_scan_3d_batch_numba(
                image_batch, label_array, object_labels, labels.label_to_index
            )
            RuntimeProfileLogger.log(
                logger,
                "object_intensity_scan_3d_batch",
                time.perf_counter() - scan_started_at,
                images=len(images),
                objects=labels.object_count,
                voxels=image_arrays[0].size,
            )
            quantile_started_at = time.perf_counter()
            quantile_result = _object_intensity_quantiles_3d_batch_numba(
                image_batch,
                label_array,
                labels.label_to_index,
                scan_result[0].astype(np.int64, copy=False),
                1.0 / 3.0,
            )
            RuntimeProfileLogger.log(
                logger,
                "object_intensity_quantiles_3d_batch",
                time.perf_counter() - quantile_started_at,
                images=len(images),
                objects=labels.object_count,
                voxels=image_arrays[0].size,
            )
            measured_arrays = tuple(
                ObjectIntensityArrays.from_3d_scan_batch_result(
                    object_labels=object_labels,
                    scan_result=scan_result,
                    quantile_result=quantile_result,
                    image_index=image_index,
                )
                for image_index in range(len(images))
            )
        maximum_positions = self.maximum_intensity_positions_batch(
            image_batch,
            labels,
        )
        return tuple(
            measured.with_max_intensity_positions(positions)
            for measured, positions in zip(
                measured_arrays,
                maximum_positions,
                strict=True,
            )
        )

    def _sparse_foreground_index_for_batch(
        self, labels: ObjectIntensityPreparedLabels, image_shape: tuple[int, ...]
    ) -> ObjectIntensityForegroundIndex | None:
        """Return the prepared sparse index when it is cheaper than dense scan."""
        if len(image_shape) != 3:
            return None
        foreground_index = labels.foreground_index
        if foreground_index is None:
            return None
        shape_3d = (int(image_shape[0]), int(image_shape[1]), int(image_shape[2]))
        if not foreground_index.matches_shape(shape_3d):
            return None
        if foreground_index.foreground_fraction() > self.sparse_foreground_max_fraction:
            return None
        return foreground_index

    def _measure_sparse_prepared_batch(
        self,
        image_batch: np.ndarray,
        labels: ObjectIntensityPreparedLabels,
        foreground_index: ObjectIntensityForegroundIndex,
    ) -> tuple[ObjectIntensityArrays, ...]:
        """Measure sparse 3-D foreground voxels for a prepared label domain."""
        scan_started_at = time.perf_counter()
        scan_result = _object_intensity_scan_3d_sparse_batch_numba(
            image_batch,
            foreground_index.z_indices,
            foreground_index.y_indices,
            foreground_index.x_indices,
            foreground_index.object_indexes,
            foreground_index.edge_flags,
            labels.object_count,
        )
        RuntimeProfileLogger.log(
            logger,
            "object_intensity_scan_3d_sparse_batch",
            time.perf_counter() - scan_started_at,
            images=image_batch.shape[0],
            objects=labels.object_count,
            foreground_voxels=foreground_index.voxel_count,
        )
        quantile_started_at = time.perf_counter()
        quantile_result = _object_intensity_quantiles_3d_sparse_batch_numba(
            image_batch,
            foreground_index.z_indices,
            foreground_index.y_indices,
            foreground_index.x_indices,
            foreground_index.object_indexes,
            scan_result[0].astype(np.int64, copy=False),
            1.0 / 3.0,
        )
        RuntimeProfileLogger.log(
            logger,
            "object_intensity_quantiles_3d_sparse_batch",
            time.perf_counter() - quantile_started_at,
            images=image_batch.shape[0],
            objects=labels.object_count,
            foreground_voxels=foreground_index.voxel_count,
        )
        object_labels = labels.object_labels
        return tuple(
            (
                ObjectIntensityArrays.from_3d_scan_batch_result(
                    object_labels=object_labels,
                    scan_result=scan_result,
                    quantile_result=quantile_result,
                    image_index=image_index,
                )
                for image_index in range(image_batch.shape[0])
            )
        )

    def _measure_3d_prepared(
        self, image_array: np.ndarray, labels: ObjectIntensityPreparedLabels
    ) -> ObjectIntensityArrays:
        if image_array.shape != labels.relabeled_labels.shape:
            raise ValueError("image and labels must have matching shapes.")
        if labels.object_count == 0:
            return ObjectIntensityArrays.empty(labels.object_labels)
        return self.measure_prepared_batch((image_array,), labels)[0]

    def prepare_backend(self) -> None:
        """Compile object-intensity kernels outside measured execution."""
        image, labels = warmup_image_and_labels(
            (32, 32),
            ((slice(4, 16), slice(4, 16)), (slice(16, 28), slice(16, 28))),
        )
        self.measure_prepared(
            image,
            ObjectIntensityPreparedLabels.from_source(
                warmup_label_payload(labels, declared_object_ids=(1, 2)),
                labels,
            ),
        )
        image_3d, labels_3d = warmup_image_and_labels(
            (8, 16, 16),
            (
                (slice(1, 4), slice(3, 9), slice(3, 9)),
                (slice(4, 7), slice(7, 14), slice(7, 14)),
            ),
        )
        prepared_3d = ObjectIntensityPreparedLabels.from_source(
            warmup_label_payload(labels_3d, declared_object_ids=(1, 2)),
            labels_3d,
        )
        self.measure_prepared(image_3d, prepared_3d)
        self.measure_prepared_batch(
            (image_3d, np.ascontiguousarray(1.0 - image_3d)), prepared_3d
        )
        # Labels filling most of the volume take the dense scan, not the sparse one.
        dense_labels_3d = np.ones(image_3d.shape, dtype=np.int32)
        dense_labels_3d[4:] = 2
        self.measure_prepared(
            image_3d,
            ObjectIntensityPreparedLabels.from_source(
                warmup_label_payload(dense_labels_3d, declared_object_ids=(1, 2)),
                dense_labels_3d,
            ),
        )


def object_intensity_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ObjectIntensityBackendStrategy:
    """Return the selected object-intensity backend."""
    return ObjectIntensityBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
