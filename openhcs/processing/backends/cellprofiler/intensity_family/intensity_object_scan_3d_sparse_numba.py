from __future__ import annotations

import numpy as np
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.intensity_family.intensity_object_quantiles_numba import ObjectIntensity3DScanResult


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
