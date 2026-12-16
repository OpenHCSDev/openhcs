"""Numba and SciPy shape-measurement kernels for CellProfiler shape features."""

from __future__ import annotations

import numpy as np
import scipy.ndimage
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import _edt_1d_numba
from openhcs.processing.backends.cellprofiler.shared.numpy124_sorting import _numpy124_ordered_label_maximum_indices


@njit(cache=True)
def _label_bounds_counts_3d_numba(
    labels: np.ndarray, label_ids: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """First cohort pass captures bounds for stable local moment coordinates."""
    nz, ny, nx = labels.shape
    counts = np.zeros(label_ids.size, dtype=np.int64)
    bounds = np.zeros((label_ids.size, 6), dtype=np.int64)
    bounds[:, 0] = nz
    bounds[:, 1] = ny
    bounds[:, 2] = nx
    for z in range(nz):
        for y in range(ny):
            for x in range(nx):
                label = labels[z, y, x]
                if label <= 0:
                    continue
                index = np.searchsorted(label_ids, label)
                counts[index] += 1
                bounds[index, 0] = min(bounds[index, 0], z)
                bounds[index, 1] = min(bounds[index, 1], y)
                bounds[index, 2] = min(bounds[index, 2], x)
                bounds[index, 3] = max(bounds[index, 3], z + 1)
                bounds[index, 4] = max(bounds[index, 4], y + 1)
                bounds[index, 5] = max(bounds[index, 5], x + 1)
    return counts, bounds


@njit(cache=True)
def _label_local_moments_surface_euler_3d_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
    bounds: np.ndarray,
    euler_coefficients: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Second cohort pass collects local moments and correlated cube counts."""
    count = label_ids.size
    sums = np.zeros((count, 3), dtype=np.int64)
    products = np.zeros((count, 6), dtype=np.int64)
    surface_cases = np.zeros((count, 256), dtype=np.int64)
    euler_scaled = np.zeros(count, dtype=np.int64)
    corners = np.zeros(8, dtype=np.int32)
    nz, ny, nx = labels.shape
    for z in range(-1, nz):
        for y in range(-1, ny):
            for x in range(-1, nx):
                for corner in range(8):
                    zz = z + (corner >> 2)
                    yy = y + ((corner >> 1) & 1)
                    xx = x + (corner & 1)
                    if 0 <= zz < nz and 0 <= yy < ny and 0 <= xx < nx:
                        corners[corner] = labels[zz, yy, xx]
                    else:
                        corners[corner] = 0
                if corners[0] > 0:
                    index = np.searchsorted(label_ids, corners[0])
                    local_z = z - bounds[index, 0]
                    local_y = y - bounds[index, 1]
                    local_x = x - bounds[index, 2]
                    sums[index, 0] += local_z
                    sums[index, 1] += local_y
                    sums[index, 2] += local_x
                    products[index, 0] += local_z * local_z
                    products[index, 1] += local_y * local_y
                    products[index, 2] += local_x * local_x
                    products[index, 3] += local_z * local_y
                    products[index, 4] += local_z * local_x
                    products[index, 5] += local_y * local_x
                if (
                    corners[0]
                    == corners[1]
                    == corners[2]
                    == corners[3]
                    == corners[4]
                    == corners[5]
                    == corners[6]
                    == corners[7]
                ):
                    continue
                for corner in range(8):
                    label = corners[corner]
                    if label <= 0:
                        continue
                    seen = False
                    for previous in range(corner):
                        if corners[previous] == label:
                            seen = True
                    if seen:
                        continue
                    case = 0
                    for other in range(8):
                        if corners[other] == label:
                            case |= 1 << other
                    index = np.searchsorted(label_ids, label)
                    euler_scaled[index] += euler_coefficients[case]
                    # Euler includes an exterior zero border; marching cubes
                    # retains the original clipped domain, including open edges.
                    if 0 <= z < nz - 1 and 0 <= y < ny - 1 and 0 <= x < nx - 1:
                        surface_cases[index, case] += 1
    return sums, products, surface_cases, euler_scaled


def _form_factor_values_from_labels(
    labels: np.ndarray, label_ids: np.ndarray
) -> np.ndarray:
    label_array = np.asarray(labels, dtype=np.int32)
    label_id_array = np.asarray(label_ids, dtype=np.int32)
    if label_id_array.size == 0:
        return np.zeros(0, dtype=np.float64)
    if label_array.ndim != 2:
        raise ValueError(
            f"Form-factor values require 2-D labels, got {label_array.ndim}D."
        )
    properties = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        label_array, include_advanced=False
    )
    max_label = int(max(label_id_array.max(initial=0), properties.label.max(initial=0)))
    areas_by_label = np.zeros(max_label + 1, dtype=np.float64)
    perimeters_by_label = np.zeros(max_label + 1, dtype=np.float64)
    if properties.label.size:
        areas_by_label[properties.label.astype(np.int32, copy=False)] = properties.area
        perimeters_by_label[properties.label.astype(np.int32, copy=False)] = (
            properties.perimeter
        )
    valid = (label_id_array > 0) & (label_id_array <= max_label)
    areas = np.zeros(label_id_array.size, dtype=np.float64)
    perimeters = np.zeros(label_id_array.size, dtype=np.float64)
    areas[valid] = areas_by_label[label_id_array[valid]]
    perimeters[valid] = perimeters_by_label[label_id_array[valid]]
    with np.errstate(divide="ignore", invalid="ignore"):
        return 4.0 * np.pi * areas / perimeters**2


@njit(cache=True)
def _radius_features_from_labels_numba(
    labels: np.ndarray, label_ids: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    object_count = label_ids.size
    max_label = 0
    for i in range(object_count):
        label_id = int(label_ids[i])
        if label_id > max_label:
            max_label = label_id
    height, width = labels.shape
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or label > max_label:
                continue
            counts[label] += 1
            if y < min_y[label]:
                min_y[label] = y
            if x < min_x[label]:
                min_x[label] = x
            if y + 1 > max_y[label]:
                max_y[label] = y + 1
            if x + 1 > max_x[label]:
                max_x[label] = x + 1
    max_radius = np.zeros(object_count, dtype=np.float64)
    mean_radius = np.zeros(object_count, dtype=np.float64)
    median_radius = np.zeros(object_count, dtype=np.float64)
    inf = 1e20
    for object_index in range(object_count):
        label = int(label_ids[object_index])
        if label <= 0 or label > max_label or counts[label] <= 0:
            continue
        crop_height = max_y[label] - min_y[label] + 2
        crop_width = max_x[label] - min_x[label] + 2
        row_distances = np.empty((crop_height, crop_width), dtype=np.float64)
        distances_sq = np.empty((crop_height, crop_width), dtype=np.float64)
        for yy in range(crop_height):
            source = np.empty(crop_width, dtype=np.float64)
            source_y = min_y[label] + yy - 1
            for xx in range(crop_width):
                source_x = min_x[label] + xx - 1
                if (
                    source_y >= 0
                    and source_y < height
                    and (source_x >= 0)
                    and (source_x < width)
                    and (labels[source_y, source_x] == label)
                ):
                    source[xx] = inf
                else:
                    source[xx] = 0.0
            row_output = np.empty(crop_width, dtype=np.float64)
            row_arg = np.empty(crop_width, dtype=np.int64)
            _edt_1d_numba(source, row_output, row_arg)
            for xx in range(crop_width):
                row_distances[yy, xx] = row_output[xx]
        for xx in range(crop_width):
            source = np.empty(crop_height, dtype=np.float64)
            for yy in range(crop_height):
                source[yy] = row_distances[yy, xx]
            column_output = np.empty(crop_height, dtype=np.float64)
            column_arg = np.empty(crop_height, dtype=np.int64)
            _edt_1d_numba(source, column_output, column_arg)
            for yy in range(crop_height):
                distances_sq[yy, xx] = column_output[yy]
        object_pixel_count = counts[label]
        values = np.empty(object_pixel_count, dtype=np.float64)
        value_index = 0
        total = 0.0
        maximum = 0.0
        for yy in range(1, crop_height - 1):
            source_y = min_y[label] + yy - 1
            for xx in range(1, crop_width - 1):
                source_x = min_x[label] + xx - 1
                if labels[source_y, source_x] != label:
                    continue
                value = np.sqrt(distances_sq[yy, xx])
                values[value_index] = value
                value_index += 1
                total += value
                if value > maximum:
                    maximum = value
        values.sort()
        middle = object_pixel_count // 2
        max_radius[object_index] = maximum
        mean_radius[object_index] = total / object_pixel_count
        if object_pixel_count % 2 == 1:
            median_radius[object_index] = values[middle]
        else:
            median_radius[object_index] = 0.5 * (values[middle - 1] + values[middle])
    return (max_radius, mean_radius, median_radius)


@njit(cache=True)
def _distance_to_label_edge_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    max_label = 0
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > max_label:
                max_label = label
    output = np.zeros((height, width), dtype=np.float64)
    if max_label <= 0:
        return output
    min_y = np.full(max_label + 1, height, dtype=np.int64)
    min_x = np.full(max_label + 1, width, dtype=np.int64)
    max_y = np.zeros(max_label + 1, dtype=np.int64)
    max_x = np.zeros(max_label + 1, dtype=np.int64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            counts[label] += 1
            if y < min_y[label]:
                min_y[label] = y
            if x < min_x[label]:
                min_x[label] = x
            if y + 1 > max_y[label]:
                max_y[label] = y + 1
            if x + 1 > max_x[label]:
                max_x[label] = x + 1
    inf = 1e20
    for label in range(1, max_label + 1):
        if counts[label] <= 0:
            continue
        crop_y0 = min_y[label] - 1
        if crop_y0 < 0:
            crop_y0 = 0
        crop_x0 = min_x[label] - 1
        if crop_x0 < 0:
            crop_x0 = 0
        crop_y1 = max_y[label] + 1
        if crop_y1 > height:
            crop_y1 = height
        crop_x1 = max_x[label] + 1
        if crop_x1 > width:
            crop_x1 = width
        crop_height = crop_y1 - crop_y0
        crop_width = crop_x1 - crop_x0
        has_background = False
        for yy in range(crop_height):
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] != label:
                    has_background = True
                    break
            if has_background:
                break
        if not has_background:
            for yy in range(crop_height):
                source_y = crop_y0 + yy
                y_distance = yy + 1
                for xx in range(crop_width):
                    source_x = crop_x0 + xx
                    output[source_y, source_x] = np.sqrt(
                        y_distance * y_distance + xx * xx
                    )
            continue
        row_distances = np.empty((crop_height, crop_width), dtype=np.float64)
        distances_sq = np.empty((crop_height, crop_width), dtype=np.float64)
        for yy in range(crop_height):
            source = np.empty(crop_width, dtype=np.float64)
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] == label:
                    source[xx] = inf
                else:
                    source[xx] = 0.0
            row_output = np.empty(crop_width, dtype=np.float64)
            row_arg = np.empty(crop_width, dtype=np.int64)
            _edt_1d_numba(source, row_output, row_arg)
            for xx in range(crop_width):
                row_distances[yy, xx] = row_output[xx]
        for xx in range(crop_width):
            source = np.empty(crop_height, dtype=np.float64)
            for yy in range(crop_height):
                source[yy] = row_distances[yy, xx]
            column_output = np.empty(crop_height, dtype=np.float64)
            column_arg = np.empty(crop_height, dtype=np.int64)
            _edt_1d_numba(source, column_output, column_arg)
            for yy in range(crop_height):
                distances_sq[yy, xx] = column_output[yy]
        for yy in range(crop_height):
            source_y = crop_y0 + yy
            for xx in range(crop_width):
                source_x = crop_x0 + xx
                if labels[source_y, source_x] == label:
                    output[source_y, source_x] = np.sqrt(distances_sq[yy, xx])
    return output


def _maximum_position_of_labels_scipy_select(
    image: np.ndarray,
    labels: np.ndarray,
    label_ids: np.ndarray,
    *,
    mask: np.ndarray | None = None,
) -> tuple[np.ndarray, ...]:
    """Return maximum positions using CellProfiler 4.2 labeled tie semantics."""
    image_array = np.asarray(image)
    label_array = np.asarray(labels, dtype=np.int32)
    label_id_array = np.asarray(label_ids, dtype=np.int32)
    if image_array.shape != label_array.shape:
        raise ValueError(
            f"Maximum-position image and labels must have matching shapes; got {image_array.shape!r} and {label_array.shape!r}."
        )
    if label_id_array.size == 0:
        return tuple(np.zeros(0, dtype=np.float64) for _axis in range(image_array.ndim))
    if mask is None:
        source_positions = np.arange(image_array.size, dtype=np.int64)
    else:
        mask_array = np.asarray(mask, dtype=bool)
        if mask_array.shape != image_array.shape:
            raise ValueError(
                "Maximum-position mask must match the image domain; got "
                f"{mask_array.shape!r} and {image_array.shape!r}."
            )
        source_positions = np.flatnonzero(mask_array.ravel())
    max_label = int(np.max(label_array)) if label_array.size else 0
    working_values = image_array.ravel()[source_positions]
    working_labels = label_array.ravel()[source_positions]
    order = _numpy124_ordered_label_maximum_indices(
        working_values, working_labels, label_id_array.ravel(), max_label
    )
    sorted_labels = working_labels[order]
    sorted_positions = source_positions[order]
    max_positions = np.zeros(max_label + 2, dtype=np.int64)
    valid_sorted = (sorted_labels >= 0) & (sorted_labels <= max_label)
    valid_sorted_labels = sorted_labels[valid_sorted]
    valid_sorted_positions = sorted_positions[valid_sorted]
    max_positions[valid_sorted_labels] = valid_sorted_positions
    safe_label_ids = np.zeros(label_id_array.shape, dtype=np.int64)
    present = (label_id_array >= 0) & (label_id_array <= max_label)
    safe_label_ids[present] = label_id_array[present]
    selected_positions = max_positions[safe_label_ids]
    return tuple(
        np.asarray(coordinates, dtype=np.float64)
        for coordinates in np.unravel_index(selected_positions, image_array.shape)
    )


def _color_labels_numpy(labels: np.ndarray) -> np.ndarray:
    """Return CP-compatible non-touching label color classes."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.size == 0:
        return np.zeros(label_array.shape, dtype=int)
    if not _has_touching_foreground_labels_numba(np.ascontiguousarray(label_array)):
        return (label_array != 0).astype(int)
    neighbor_counts, neighbor_starts, neighbor_labels = _find_label_neighbors_numpy(
        label_array
    )
    colors_by_label = np.zeros(neighbor_counts.size + 1, dtype=int)
    if neighbor_counts.size == 0:
        return colors_by_label[label_array]
    isolated_labels = neighbor_counts == 0
    if np.all(isolated_labels):
        return (label_array != 0).astype(int)
    colors_by_label[1:][isolated_labels] = 1
    connected_counts = neighbor_counts[~isolated_labels]
    connected_starts = neighbor_starts[~isolated_labels]
    connected_labels = np.flatnonzero(~isolated_labels) + 1
    sort_order = np.lexsort((-connected_counts,))
    connected_counts = connected_counts[sort_order]
    connected_starts = connected_starts[sort_order]
    connected_labels = connected_labels[sort_order]
    for index in range(connected_counts.size):
        start = int(connected_starts[index])
        end = start + int(connected_counts[index])
        neighbor_colors = np.unique(colors_by_label[neighbor_labels[start:end]])
        if neighbor_colors.size == 1 and neighbor_colors[0] == 0:
            colors_by_label[connected_labels[index]] = 1
            continue
        if neighbor_colors[0] == 0:
            neighbor_colors = neighbor_colors[1:]
        expected_colors = np.arange(1, neighbor_colors.size + 1)
        missing_color_positions = expected_colors[neighbor_colors != expected_colors]
        if missing_color_positions.size:
            colors_by_label[connected_labels[index]] = int(missing_color_positions[0])
        else:
            colors_by_label[connected_labels[index]] = int(neighbor_colors.size + 1)
    return colors_by_label[label_array]


@njit(cache=True)
def _has_touching_foreground_labels_numba(labels: np.ndarray) -> bool:
    height, width = labels.shape
    for y in range(height):
        for x in range(width):
            label = labels[y, x]
            if label <= 0:
                continue
            if x + 1 < width:
                neighbor = labels[y, x + 1]
                if neighbor > 0 and neighbor != label:
                    return True
            if y + 1 < height:
                neighbor = labels[y + 1, x]
                if neighbor > 0 and neighbor != label:
                    return True
                if x + 1 < width:
                    neighbor = labels[y + 1, x + 1]
                    if neighbor > 0 and neighbor != label:
                        return True
                if x > 0:
                    neighbor = labels[y + 1, x - 1]
                    if neighbor > 0 and neighbor != label:
                        return True
    return False


def _find_label_neighbors_numpy(
    labels: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return per-label 8-connected neighboring label lists."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.size == 0:
        return (np.zeros(0, dtype=int), np.zeros(0, dtype=int), np.zeros(0, dtype=int))
    max_label = int(np.max(label_array))
    padded = np.zeros(np.asarray(label_array.shape) + 2, dtype=np.int32)
    padded[1:-1, 1:-1] = label_array
    adjacent_y, adjacent_x = np.argwhere(_adjacent_label_mask_numpy(padded)).transpose()
    if adjacent_y.size == 0:
        return (
            np.zeros(max_label, dtype=int),
            np.zeros(max_label, dtype=int),
            np.zeros(0, dtype=int),
        )
    repeated_labels = np.hstack([padded[adjacent_y, adjacent_x]] * 8)
    neighbor_values = np.zeros(adjacent_y.size * 8, dtype=int)
    offset = 0
    for dy, dx in (
        (-1, -1),
        (-1, 0),
        (-1, 1),
        (0, -1),
        (0, 1),
        (1, -1),
        (1, 0),
        (1, 1),
    ):
        neighbor_values[offset : offset + adjacent_y.size] = padded[
            adjacent_y + dy, adjacent_x + dx
        ]
        offset += adjacent_y.size
    sort_order = np.lexsort((neighbor_values, repeated_labels))
    repeated_labels = repeated_labels[sort_order]
    neighbor_values = neighbor_values[sort_order]
    first_occurrence = np.ones(repeated_labels.size, dtype=bool)
    first_occurrence[1:] = (repeated_labels[1:] != repeated_labels[:-1]) | (
        neighbor_values[1:] != neighbor_values[:-1]
    )
    repeated_labels = repeated_labels[first_occurrence]
    neighbor_values = neighbor_values[first_occurrence]
    keep = (repeated_labels != neighbor_values) & (neighbor_values != 0)
    repeated_labels = repeated_labels[keep]
    neighbor_values = neighbor_values[keep]
    neighbor_counts = np.bincount(repeated_labels, minlength=max_label + 1)[1:].astype(
        int
    )
    neighbor_starts = np.cumsum(neighbor_counts)
    if neighbor_starts.size:
        neighbor_starts[1:] = neighbor_starts[:-1]
        neighbor_starts[0] = 0
    return (neighbor_counts, neighbor_starts, neighbor_values)


def _adjacent_label_mask_numpy(labels: np.ndarray) -> np.ndarray:
    """Return foreground labels touching a different 8-connected label."""

    label_array = labels.astype(np.int32, copy=False)
    high = int(label_array.max()) + 1 if label_array.size else 1
    image_with_high_background = label_array.copy()
    image_with_high_background[label_array == 0] = high
    footprint = np.ones((3, 3), dtype=bool)
    minimum_label = scipy.ndimage.minimum_filter(
        image_with_high_background, footprint=footprint, mode="constant", cval=high
    )
    maximum_label = scipy.ndimage.maximum_filter(
        label_array, footprint=footprint, mode="constant", cval=0
    )
    return (minimum_label != maximum_label) & (label_array > 0)
