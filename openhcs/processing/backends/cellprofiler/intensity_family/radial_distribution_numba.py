from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from openhcs.core.util.numba_runtime import njit


@dataclass(frozen=True)
class RadialDistributionGeometryIndex:
    """Per-label radial bin/wedge index reusable across intensity images."""

    pixel_rows: np.ndarray
    pixel_cols: np.ndarray
    object_indices: np.ndarray
    bin_indices: np.ndarray
    radial_indices: np.ndarray
    number_at_distance: np.ndarray
    radial_counts: np.ndarray
    object_count: int
    bin_count: int
    n_bins: int


@njit(cache=True)
def _numpy_divide_scalar(numerator: float, denominator: float) -> float:
    if denominator != 0.0:
        return numerator / denominator
    if numerator == 0.0:
        return np.nan
    if numerator > 0.0:
        return np.inf
    return -np.inf


@njit(cache=True)
def _radial_distribution_geometry_index_numba(
    labels: np.ndarray,
    d_to_edge: np.ndarray,
    d_from_center: np.ndarray,
    center_labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
    bin_count: int,
    wants_scaled: bool,
    maximum_radius: int,
    object_count: int,
) -> tuple[
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    np.ndarray,
    int,
    int,
    int,
]:
    height, width = labels.shape
    n_bins = bin_count if wants_scaled else bin_count + 1
    valid_count = 0
    number_at_distance = np.zeros((object_count, bin_count + 1), dtype=np.float64)
    radial_counts = np.zeros((n_bins, object_count, 8), dtype=np.float64)
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            object_index = label_id - 1
            number_at_distance[object_index, bin_index] += 1.0
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
                radial_counts[bin_index, object_index, radial_index] += 1.0
            valid_count += 1
    pixel_rows = np.empty(valid_count, dtype=np.int64)
    pixel_cols = np.empty(valid_count, dtype=np.int64)
    object_indices = np.empty(valid_count, dtype=np.int64)
    bin_indices = np.empty(valid_count, dtype=np.int64)
    radial_indices = np.empty(valid_count, dtype=np.int64)
    out_index = 0
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            radial_index = -1
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
            pixel_rows[out_index] = y
            pixel_cols[out_index] = x
            object_indices[out_index] = label_id - 1
            bin_indices[out_index] = bin_index
            radial_indices[out_index] = radial_index
            out_index += 1
    return (
        pixel_rows,
        pixel_cols,
        object_indices,
        bin_indices,
        radial_indices,
        number_at_distance,
        radial_counts,
        object_count,
        bin_count,
        n_bins,
    )


@njit(cache=True)
def _accumulate_radial_distribution_from_geometry_index_numba(
    image: np.ndarray,
    pixel_rows: np.ndarray,
    pixel_cols: np.ndarray,
    object_indices: np.ndarray,
    bin_indices: np.ndarray,
    radial_indices: np.ndarray,
    number_at_distance: np.ndarray,
    radial_counts: np.ndarray,
    object_count: int,
    bin_count: int,
    n_bins: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    histogram = np.zeros((object_count, bin_count + 1), dtype=image.dtype)
    radial_values = np.zeros((n_bins, object_count, 8), dtype=image.dtype)
    for pixel_index in range(pixel_rows.size):
        object_index = object_indices[pixel_index]
        bin_index = bin_indices[pixel_index]
        pixel_value = image[pixel_rows[pixel_index], pixel_cols[pixel_index]]
        histogram[object_index, bin_index] += pixel_value
        radial_index = radial_indices[pixel_index]
        if radial_index >= 0:
            radial_values[bin_index, object_index, radial_index] += pixel_value
    return histogram, number_at_distance, radial_values, radial_counts


@njit(cache=True)
def _accumulate_radial_distribution_numba(
    image: np.ndarray,
    labels: np.ndarray,
    d_to_edge: np.ndarray,
    d_from_center: np.ndarray,
    center_labels: np.ndarray,
    centers_i: np.ndarray,
    centers_j: np.ndarray,
    bin_count: int,
    wants_scaled: bool,
    maximum_radius: int,
    object_count: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    height, width = labels.shape
    histogram = np.zeros((object_count, bin_count + 1), dtype=image.dtype)
    number_at_distance = np.zeros((object_count, bin_count + 1), dtype=np.float64)
    n_bins = bin_count if wants_scaled else bin_count + 1
    radial_values = np.zeros((n_bins, object_count, 8), dtype=image.dtype)
    radial_counts = np.zeros((n_bins, object_count, 8), dtype=np.float64)
    for y in range(height):
        for x in range(width):
            label_id = labels[y, x]
            if label_id <= 0 or label_id > object_count or center_labels[y, x] <= 0:
                continue
            object_index = label_id - 1
            if wants_scaled:
                denominator = d_from_center[y, x] + d_to_edge[y, x] + 0.001
                normalized_distance = d_from_center[y, x] / denominator
            else:
                normalized_distance = d_from_center[y, x] / maximum_radius
            bin_index = int(normalized_distance * bin_count)
            if bin_index > bin_count:
                bin_index = bin_count
            if bin_index < 0:
                bin_index = 0
            pixel_value = image[y, x]
            histogram[object_index, bin_index] += pixel_value
            number_at_distance[object_index, bin_index] += 1.0
            if bin_index < n_bins:
                center_index = center_labels[y, x] - 1
                center_i = centers_i[center_index]
                center_j = centers_j[center_index]
                imask = 1 if y > center_i else 0
                jmask = 1 if x > center_j else 0
                absmask = 1 if abs(y - center_i) > abs(x - center_j) else 0
                radial_index = imask + jmask * 2 + absmask * 4
                radial_values[bin_index, object_index, radial_index] += pixel_value
                radial_counts[bin_index, object_index, radial_index] += 1.0
    return histogram, number_at_distance, radial_values, radial_counts


@njit(cache=True)
def _radial_distribution_arrays_from_bin_totals_numba(
    histogram: np.ndarray,
    number_at_distance: np.ndarray,
    radial_values: np.ndarray,
    radial_counts: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    object_count, distance_bins = histogram.shape
    n_bins = radial_values.shape[0]
    # Fractions are real-valued measurements even for integer input images.
    fraction_at_distance = np.zeros(histogram.shape, dtype=np.float64)
    mean_pixel_fraction = np.zeros(histogram.shape, dtype=np.float64)
    object_has_pixels = np.zeros(object_count, dtype=np.bool_)
    intensity_sums = np.sum(histogram, axis=1)
    eps = np.finfo(np.float64).eps
    for object_index in range(object_count):
        pixel_count = 0.0
        for bin_index in range(distance_bins):
            pixel_count += number_at_distance[object_index, bin_index]
        object_has_pixels[object_index] = pixel_count > 0.0
        for bin_index in range(distance_bins):
            fraction = _numpy_divide_scalar(
                histogram[object_index, bin_index], intensity_sums[object_index]
            )
            fraction_at_distance[object_index, bin_index] = fraction
            pixel_fraction = _numpy_divide_scalar(
                number_at_distance[object_index, bin_index], pixel_count
            )
            mean_pixel_fraction[object_index, bin_index] = fraction / (
                pixel_fraction + eps
            )
    radial_cv_by_bin = np.zeros((n_bins, object_count), dtype=np.float64)
    for bin_index in range(n_bins):
        for object_index in range(object_count):
            populated_wedges = 0
            wedge_sum = 0.0
            for radial_index in range(8):
                count = radial_counts[bin_index, object_index, radial_index]
                if count > 0.0:
                    populated_wedges += 1
                    wedge_sum += (
                        radial_values[bin_index, object_index, radial_index] / count
                    )
            if populated_wedges == 0:
                continue
            mean = wedge_sum / populated_wedges
            squared_deviations = 0.0
            for radial_index in range(8):
                count = radial_counts[bin_index, object_index, radial_index]
                if count > 0.0:
                    deviation = (
                        radial_values[bin_index, object_index, radial_index] / count
                        - mean
                    )
                    squared_deviations += deviation * deviation
            cv = _numpy_divide_scalar(
                np.sqrt(squared_deviations / populated_wedges), mean
            )
            # Native masked-array division fills undefined coefficients with zero.
            if np.isfinite(cv):
                radial_cv_by_bin[bin_index, object_index] = cv
    return (
        fraction_at_distance,
        mean_pixel_fraction,
        radial_cv_by_bin,
        object_has_pixels,
    )
