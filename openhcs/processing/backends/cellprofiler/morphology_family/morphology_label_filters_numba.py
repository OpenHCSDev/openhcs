from __future__ import annotations

import numpy as np

from openhcs.core.util.numba_runtime import njit


@njit(cache=True)
def _max_label_2d_numba(labels: np.ndarray) -> int:
    height, width = labels.shape
    max_label = 0
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > max_label:
                max_label = label
    return max_label


@njit(cache=True)
def _labels_are_points_numba(labels: np.ndarray) -> bool:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    if max_label <= 0:
        return True
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            counts[label] += 1
            if counts[label] > 1:
                return False
    return True


@njit(cache=True)
def _expand_point_labels_defined_pixels_numba(
    labels: np.ndarray, radius: int
) -> np.ndarray:
    height, width = labels.shape
    output = labels.copy()
    radius_squared = radius * radius
    initial_distance = radius_squared + 1
    best_distance = np.full(labels.shape, initial_distance, dtype=np.int32)
    best_y = np.full(labels.shape, 2147483647, dtype=np.int32)
    best_x = np.full(labels.shape, 2147483647, dtype=np.int32)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            for dy in range(-radius, radius + 1):
                yy = y + dy
                if yy < 0 or yy >= height:
                    continue
                for dx in range(-radius, radius + 1):
                    xx = x + dx
                    if xx < 0 or xx >= width:
                        continue
                    distance = dy * dy + dx * dx
                    if distance > radius_squared:
                        continue
                    if distance < best_distance[yy, xx] or (
                        distance == best_distance[yy, xx]
                        and (
                            x < best_x[yy, xx]
                            or (x == best_x[yy, xx] and y < best_y[yy, xx])
                        )
                    ):
                        best_distance[yy, xx] = distance
                        best_y[yy, xx] = y
                        best_x[yy, xx] = x
                        output[yy, xx] = label
    return output


@njit(cache=True)
def _shrink_to_point_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    y_sums = np.zeros(max_label + 1, dtype=np.float64)
    x_sums = np.zeros(max_label + 1, dtype=np.float64)
    counts = np.zeros(max_label + 1, dtype=np.int64)
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0:
                continue
            y_sums[label] += float(y)
            x_sums[label] += float(x)
            counts[label] += 1
    result = np.zeros(labels.shape, dtype=np.int32)
    for label in range(1, max_label + 1):
        count = counts[label]
        if count <= 0:
            continue
        cy = int(y_sums[label] / float(count))
        cx = int(x_sums[label] / float(count))
        if cy < 0:
            cy = 0
        elif cy >= height:
            cy = height - 1
        if cx < 0:
            cx = 0
        elif cx >= width:
            cx = width - 1
        result[cy, cx] = label
    return result


def filter_labels_by_area_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    if labels.ndim == 2:
        return _filter_labels_by_area_2d_numba(labels, areas, min_area, max_area)
    if labels.ndim == 3:
        return _filter_labels_by_area_3d_numba(labels, areas, min_area, max_area)
    raise ValueError(
        f"IdentifyPrimaryObjects area filtering expects 2-D planes or stacked planes, got shape {labels.shape!r}."
    )


@njit(cache=True)
def _filter_labels_by_area_2d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    output = labels.copy()
    height, width = labels.shape
    for row in range(height):
        for col in range(width):
            label = int(labels[row, col])
            if label <= 0:
                continue
            area = float(areas[label])
            if area < min_area or area > max_area:
                output[row, col] = 0
    return output


@njit(cache=True)
def _filter_labels_by_area_3d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> np.ndarray:
    output = labels.copy()
    plane_count, height, width = labels.shape
    for plane_index in range(plane_count):
        for row in range(height):
            for col in range(width):
                label = int(labels[plane_index, row, col])
                if label <= 0:
                    continue
                area = float(areas[label])
                if area < min_area or area > max_area:
                    output[plane_index, row, col] = 0
    return output


def filter_labels_by_diameter_range_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    if labels.ndim == 2:
        return _filter_labels_by_diameter_range_2d_numba(
            labels, areas, min_area, max_area
        )
    if labels.ndim == 3:
        return _filter_labels_by_diameter_range_3d_numba(
            labels, areas, min_area, max_area
        )
    raise ValueError(
        f"IdentifyPrimaryObjects size filtering expects 2-D planes or stacked planes, got shape {labels.shape!r}."
    )


@njit(cache=True)
def _filter_labels_by_diameter_range_2d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    small_removed = labels.copy()
    final = labels.copy()
    height, width = labels.shape
    for row in range(height):
        for col in range(width):
            label = int(labels[row, col])
            if label <= 0:
                continue
            area = float(areas[label])
            if area < min_area:
                small_removed[row, col] = 0
                final[row, col] = 0
            elif area > max_area:
                final[row, col] = 0
    return (small_removed, final)


@njit(cache=True)
def _filter_labels_by_diameter_range_3d_numba(
    labels: np.ndarray, areas: np.ndarray, min_area: float, max_area: float
) -> tuple[np.ndarray, np.ndarray]:
    small_removed = labels.copy()
    final = labels.copy()
    plane_count, height, width = labels.shape
    for plane_index in range(plane_count):
        for row in range(height):
            for col in range(width):
                label = int(labels[plane_index, row, col])
                if label <= 0:
                    continue
                area = float(areas[label])
                if area < min_area:
                    small_removed[plane_index, row, col] = 0
                    final[plane_index, row, col] = 0
                elif area > max_area:
                    final[plane_index, row, col] = 0
    return (small_removed, final)


@njit(cache=True)
def filter_physical_border_objects_numba(
    labels: np.ndarray, top: bool, bottom: bool, left: bool, right: bool
) -> tuple[np.ndarray, bool]:
    height, width = labels.shape
    max_label = _max_label_2d_numba(labels)
    if max_label <= 0:
        return (labels, False)
    remove = np.zeros(max_label + 1, dtype=np.bool_)
    if top and height > 0:
        for x in range(width):
            label = int(labels[0, x])
            if label > 0:
                remove[label] = True
    if bottom and height > 0:
        for x in range(width):
            label = int(labels[height - 1, x])
            if label > 0:
                remove[label] = True
    if left and width > 0:
        for y in range(height):
            label = int(labels[y, 0])
            if label > 0:
                remove[label] = True
    if right and width > 0:
        for y in range(height):
            label = int(labels[y, width - 1])
            if label > 0:
                remove[label] = True
    any_removed = False
    for label in range(1, max_label + 1):
        if remove[label]:
            any_removed = True
            break
    if not any_removed:
        return (labels, False)
    output = labels.copy()
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label > 0 and remove[label]:
                output[y, x] = 0
    return (output, True)
