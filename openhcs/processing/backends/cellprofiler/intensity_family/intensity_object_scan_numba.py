from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import ObjectIntensity3DScanResult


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
def _object_intensity_scan_3d_batch_numba(
    images: np.ndarray,
    labels: np.ndarray,
    object_labels: np.ndarray,
    label_to_index: np.ndarray,
) -> ObjectIntensity3DScanResult:
    image_count, z_size, y_size, x_size = images.shape
    object_count = object_labels.size
    counts = np.zeros((image_count, object_count), dtype=np.float64)
    sums = np.zeros((image_count, object_count), dtype=np.float64)
    min_values = np.full((image_count, object_count), np.inf, dtype=np.float64)
    max_values = np.full((image_count, object_count), -np.inf, dtype=np.float64)
    sum_x = np.zeros((image_count, object_count), dtype=np.float64)
    sum_y = np.zeros((image_count, object_count), dtype=np.float64)
    sum_z = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_x = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_y = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_z = np.zeros((image_count, object_count), dtype=np.float64)

    edge_counts = np.zeros((image_count, object_count), dtype=np.float64)
    edge_sums = np.zeros((image_count, object_count), dtype=np.float64)
    edge_min_values = np.full(
        (image_count, object_count),
        np.inf,
        dtype=np.float64,
    )
    edge_max_values = np.full(
        (image_count, object_count),
        -np.inf,
        dtype=np.float64,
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
                    labels,
                    z_index,
                    y_index,
                    x_index,
                    label,
                )
                for image_index in range(image_count):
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

    means = np.zeros((image_count, object_count), dtype=np.float64)
    stds = np.zeros((image_count, object_count), dtype=np.float64)
    edge_means = np.zeros((image_count, object_count), dtype=np.float64)
    edge_stds = np.zeros((image_count, object_count), dtype=np.float64)
    mass_displacement = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_x = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_y = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_z = np.zeros((image_count, object_count), dtype=np.float64)
    for image_index in range(image_count):
        for object_index in range(object_count):
            if counts[image_index, object_index] > 0.0:
                means[image_index, object_index] = (
                    sums[image_index, object_index] / counts[image_index, object_index]
                )
                center_x = (
                    sum_x[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                center_y = (
                    sum_y[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                center_z = (
                    sum_z[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                if sums[image_index, object_index] != 0.0:
                    center_mass_x[image_index, object_index] = (
                        weighted_x[image_index, object_index]
                        / sums[image_index, object_index]
                    )
                    center_mass_y[image_index, object_index] = (
                        weighted_y[image_index, object_index]
                        / sums[image_index, object_index]
                    )
                    center_mass_z[image_index, object_index] = (
                        weighted_z[image_index, object_index]
                        / sums[image_index, object_index]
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

    stds, edge_stds = _object_intensity_std_3d_batch_numba(
        images,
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
    object_count = means.shape[1]
    variance_sums = np.zeros((image_count, object_count), dtype=np.float64)
    counts = np.zeros((image_count, object_count), dtype=np.float64)
    edge_variance_sums = np.zeros((image_count, object_count), dtype=np.float64)
    edge_counts = np.zeros((image_count, object_count), dtype=np.float64)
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
                    labels,
                    z_index,
                    y_index,
                    x_index,
                    label,
                )
                for image_index in range(image_count):
                    value = images[image_index, z_index, y_index, x_index]
                    if not np.isfinite(value):
                        continue
                    diff = value - means[image_index, object_index]
                    variance_sums[image_index, object_index] += diff * diff
                    counts[image_index, object_index] += 1.0
                    if is_edge:
                        edge_diff = value - edge_means[image_index, object_index]
                        edge_variance_sums[
                            image_index,
                            object_index,
                        ] += (
                            edge_diff * edge_diff
                        )
                        edge_counts[image_index, object_index] += 1.0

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
    image_count = images.shape[0]
    object_count = means.shape[1]
    variance_sums = np.zeros((image_count, object_count), dtype=np.float64)
    counts = np.zeros((image_count, object_count), dtype=np.float64)
    edge_variance_sums = np.zeros((image_count, object_count), dtype=np.float64)
    edge_counts = np.zeros((image_count, object_count), dtype=np.float64)
    for foreground_index in range(object_indexes.size):
        object_index = int(object_indexes[foreground_index])
        z_index = int(z_indices[foreground_index])
        y_index = int(y_indices[foreground_index])
        x_index = int(x_indices[foreground_index])
        is_edge = edge_flags[foreground_index]
        for image_index in range(image_count):
            value = images[image_index, z_index, y_index, x_index]
            if not np.isfinite(value):
                continue
            diff = value - means[image_index, object_index]
            variance_sums[image_index, object_index] += diff * diff
            counts[image_index, object_index] += 1.0
            if is_edge:
                edge_diff = value - edge_means[image_index, object_index]
                edge_variance_sums[
                    image_index,
                    object_index,
                ] += (
                    edge_diff * edge_diff
                )
                edge_counts[image_index, object_index] += 1.0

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
def _object_intensity_scan_3d_sparse_batch_numba(
    images: np.ndarray,
    z_indices: np.ndarray,
    y_indices: np.ndarray,
    x_indices: np.ndarray,
    object_indexes: np.ndarray,
    edge_flags: np.ndarray,
    object_count: int,
) -> ObjectIntensity3DScanResult:
    image_count = images.shape[0]
    counts = np.zeros((image_count, object_count), dtype=np.float64)
    sums = np.zeros((image_count, object_count), dtype=np.float64)
    min_values = np.full((image_count, object_count), np.inf, dtype=np.float64)
    max_values = np.full((image_count, object_count), -np.inf, dtype=np.float64)
    sum_x = np.zeros((image_count, object_count), dtype=np.float64)
    sum_y = np.zeros((image_count, object_count), dtype=np.float64)
    sum_z = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_x = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_y = np.zeros((image_count, object_count), dtype=np.float64)
    weighted_z = np.zeros((image_count, object_count), dtype=np.float64)

    edge_counts = np.zeros((image_count, object_count), dtype=np.float64)
    edge_sums = np.zeros((image_count, object_count), dtype=np.float64)
    edge_min_values = np.full(
        (image_count, object_count),
        np.inf,
        dtype=np.float64,
    )
    edge_max_values = np.full(
        (image_count, object_count),
        -np.inf,
        dtype=np.float64,
    )

    for foreground_index in range(object_indexes.size):
        object_index = int(object_indexes[foreground_index])
        z_index = int(z_indices[foreground_index])
        y_index = int(y_indices[foreground_index])
        x_index = int(x_indices[foreground_index])
        is_edge = edge_flags[foreground_index]
        for image_index in range(image_count):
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

    means = np.zeros((image_count, object_count), dtype=np.float64)
    stds = np.zeros((image_count, object_count), dtype=np.float64)
    edge_means = np.zeros((image_count, object_count), dtype=np.float64)
    edge_stds = np.zeros((image_count, object_count), dtype=np.float64)
    mass_displacement = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_x = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_y = np.zeros((image_count, object_count), dtype=np.float64)
    center_mass_z = np.zeros((image_count, object_count), dtype=np.float64)
    for image_index in range(image_count):
        for object_index in range(object_count):
            if counts[image_index, object_index] > 0.0:
                means[image_index, object_index] = (
                    sums[image_index, object_index] / counts[image_index, object_index]
                )
                center_x = (
                    sum_x[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                center_y = (
                    sum_y[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                center_z = (
                    sum_z[image_index, object_index]
                    / counts[
                        image_index,
                        object_index,
                    ]
                )
                if sums[image_index, object_index] != 0.0:
                    center_mass_x[image_index, object_index] = (
                        weighted_x[image_index, object_index]
                        / sums[image_index, object_index]
                    )
                    center_mass_y[image_index, object_index] = (
                        weighted_y[image_index, object_index]
                        / sums[image_index, object_index]
                    )
                    center_mass_z[image_index, object_index] = (
                        weighted_z[image_index, object_index]
                        / sums[image_index, object_index]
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
        center_mass_z,
    )
