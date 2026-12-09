"""Shared geometry helpers for absorbed CellProfiler worm modules."""

from __future__ import annotations


import numpy as np
from openhcs.core.util.numba_runtime import njit
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
    _cellprofiler_skeletonize,
    endpoints,
)


def skeletonize_worm_mask(binary_image: np.ndarray) -> np.ndarray:
    """Skeletonize a worm mask using CellProfiler's ordered thinning semantics."""
    return _cellprofiler_skeletonize(binary_image > 0)


def trace_skeleton_path(skeleton: np.ndarray) -> np.ndarray:
    """Trace a stable path through a skeleton."""
    if not np.any(skeleton):
        return np.zeros((0, 2), dtype=int)

    endpoint_coords = np.argwhere(endpoints(skeleton))
    start = endpoint_coords[0] if len(endpoint_coords) else np.argwhere(skeleton)[0]
    path = [tuple(start)]
    visited = set(path)
    current = start

    while True:
        neighbors = tuple(
            (current[0] + row_delta, current[1] + column_delta)
            for row_delta in (-1, 0, 1)
            for column_delta in (-1, 0, 1)
            if (row_delta, column_delta) != (0, 0)
        )
        next_points = tuple(
            point
            for point in neighbors
            if (
                0 <= point[0] < skeleton.shape[0]
                and 0 <= point[1] < skeleton.shape[1]
                and skeleton[point]
                and point not in visited
            )
        )
        if not next_points:
            break
        current = np.array(next_points[0])
        path.append(tuple(current))
        visited.add(tuple(current))

    return np.array(path)


def calculate_cumulative_lengths(path_coords: np.ndarray) -> np.ndarray:
    """Return cumulative path length for Nx2 path coordinates."""
    if len(path_coords) < 2:
        return np.zeros(len(path_coords))
    diffs = path_coords[1:] - path_coords[:-1]
    segment_lengths = np.sqrt(np.sum(diffs**2, axis=1))
    return np.hstack(([0.0], np.cumsum(segment_lengths)))


def sample_control_points(
    path_coords: np.ndarray,
    cumul_lengths: np.ndarray,
    num_control_points: int,
) -> np.ndarray:
    """Sample exactly N control points using CellProfiler's path indexing."""
    from scipy.interpolate import interp1d

    if num_control_points <= 0:
        raise ValueError("num_control_points must be positive.")
    if len(path_coords) == 0:
        return np.zeros((num_control_points, 2), dtype=float)
    if len(path_coords) == 1:
        return np.repeat(path_coords.astype(float), num_control_points, axis=0)

    path_coords = path_coords.astype(float)
    cumul_lengths = cumul_lengths.astype(float)
    unique_mask = np.hstack(([True], cumul_lengths[1:] != cumul_lengths[:-1]))
    path_coords = path_coords[unique_mask]
    cumul_lengths = cumul_lengths[unique_mask]
    if len(path_coords) == 1 or cumul_lengths[-1] <= 0:
        return np.repeat(path_coords[:1], num_control_points, axis=0)
    if num_control_points == 1:
        return path_coords[:1]

    first = float(cumul_lengths[-1]) / float(num_control_points - 1)
    last = float(cumul_lengths[-1]) - first
    if num_control_points == 2:
        return path_coords[[0, -1]]

    path_index_for_distance = interp1d(
        cumul_lengths,
        np.linspace(0.0, float(len(path_coords) - 1), len(path_coords)),
    )
    fractional_indexes = path_index_for_distance(
        np.linspace(first, last, num_control_points - 2)
    )
    indexes = fractional_indexes.astype(int)
    fractions = fractional_indexes - indexes
    sampled = (
        path_coords[indexes, :] * (1 - fractions[:, np.newaxis])
        + path_coords[indexes + 1, :] * fractions[:, np.newaxis]
    )
    return np.vstack((path_coords[:1, :], sampled, path_coords[-1:, :]))


@njit(cache=True)
def _fill_cellprofiler_line_points_numba(
    row: int,
    column: int,
    end_row: int,
    end_column: int,
    rows: np.ndarray,
    columns: np.ndarray,
    output_index: int,
) -> int:
    """Fill one inclusive segment with CP's Bresenham endpoint and tie rules."""
    row_delta = abs(row - end_row)
    column_delta = abs(column - end_column)
    count = max(row_delta, column_delta) + 1
    rows[output_index] = row
    columns[output_index] = column
    step_row = 1 if end_row > row else -1
    step_column = 1 if end_column > column else -1
    if row_delta >= column_delta:
        remainder = 2 * column_delta - row_delta
        for offset in range(1, count):
            if remainder >= 0:
                column += step_column
                remainder -= 2 * row_delta
            row += step_row
            remainder += 2 * column_delta
            rows[output_index + offset] = row
            columns[output_index + offset] = column
    else:
        remainder = 2 * row_delta - column_delta
        for offset in range(1, count):
            if remainder >= 0:
                row += step_row
                remainder -= 2 * column_delta
            column += step_column
            remainder += 2 * row_delta
            rows[output_index + offset] = row
            columns[output_index + offset] = column
    return count


def _cellprofiler_line_points(
    start_rows: np.ndarray,
    start_columns: np.ndarray,
    end_rows: np.ndarray,
    end_columns: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Rasterize line segments with CellProfiler's endpoint and tie semantics."""
    row0 = np.asarray(start_rows, dtype=int)
    column0 = np.asarray(start_columns, dtype=int)
    row1 = np.asarray(end_rows, dtype=int)
    column1 = np.asarray(end_columns, dtype=int)
    if not (len(row0) == len(column0) == len(row1) == len(column1)):
        raise ValueError("Line endpoint arrays must have equal lengths.")

    row_delta = np.abs(row0 - row1)
    column_delta = np.abs(column0 - column1)
    count = np.maximum(row_delta, column_delta) + 1
    index = np.cumsum(count) - count
    rows = np.empty(int(np.sum(count)), dtype=int)
    columns = np.empty(rows.size, dtype=int)

    for segment in range(len(count)):
        _fill_cellprofiler_line_points_numba(
            int(row0[segment]),
            int(column0[segment]),
            int(row1[segment]),
            int(column1[segment]),
            rows,
            columns,
            int(index[segment]),
        )

    return index, count, rows, columns


def rebuild_worm_from_control_points_approx(
    control_coords: np.ndarray,
    worm_radii: np.ndarray,
    shape: tuple[int, int],
) -> tuple[np.ndarray, np.ndarray]:
    """Rebuild a worm using CellProfiler's canonical line rasterization."""
    if len(control_coords) < 2:
        return np.zeros(0, dtype=int), np.zeros(0, dtype=int)
    control_coords = np.asarray(control_coords, dtype=np.float64)
    radii = np.asarray(worm_radii, dtype=np.float64)
    if len(radii) < len(control_coords):
        radii = np.pad(radii, (0, len(control_coords) - len(radii)), mode="edge")

    index, count, rows, columns = _cellprofiler_line_points(
        control_coords[:-1, 0],
        control_coords[:-1, 1],
        control_coords[1:, 0],
        control_coords[1:, 1],
    )
    rows = np.delete(rows, index[1:])
    columns = np.delete(columns, index[1:])
    index = index - np.arange(len(index))
    count -= 1

    nonempty_segments = count != 0
    index = index[nonempty_segments]
    count = count[nonempty_segments]

    segment_labels = np.zeros(len(rows), dtype=int)
    segment_labels[index[1:]] = 1
    segment_labels = np.cumsum(segment_labels)
    order_within_segment = np.arange(len(rows)) - index[segment_labels]
    fractions = order_within_segment.astype(float) / count[segment_labels].astype(float)
    point_radii = (
        radii[segment_labels] * (1.0 - fractions)
        + radii[segment_labels + 1] * fractions
    )

    max_radius = int(np.max(np.ceil(point_radii)))
    row_offsets, column_offsets = np.mgrid[
        -max_radius : max_radius + 1,
        -max_radius : max_radius + 1,
    ]
    distances = np.sqrt((row_offsets**2 + column_offsets**2).astype(float))
    disk_mask = row_offsets**2 + column_offsets**2 <= max_radius**2
    row_offsets = row_offsets[disk_mask]
    column_offsets = column_offsets[disk_mask]
    distances = distances[disk_mask]

    rows = (rows[:, np.newaxis] + row_offsets[np.newaxis, :]).flatten()
    columns = (columns[:, np.newaxis] + column_offsets[np.newaxis, :]).flatten()
    radius_mask = (point_radii[:, np.newaxis] >= distances[np.newaxis, :]).flatten()
    rows = rows[radius_mask]
    columns = columns[radius_mask]

    order = np.lexsort((rows, columns))
    rows = rows[order]
    columns = columns[order]
    unique_mask = np.hstack(
        ([True], (rows[:-1] != rows[1:]) | (columns[:-1] != columns[1:]))
    )
    rows = rows[unique_mask]
    columns = columns[unique_mask]

    height, width = shape
    in_bounds = (
        (rows >= 0) & (columns >= 0) & (rows < int(height)) & (columns < int(width))
    )
    return rows[in_bounds], columns[in_bounds]


def control_points_for_label_image(
    labels: np.ndarray,
    num_control_points: int,
) -> np.ndarray:
    """Derive CellProfiler-style control points from a label image."""
    label_image = np.asarray(labels)
    object_numbers = np.unique(label_image)
    object_numbers = object_numbers[object_numbers > 0]
    if len(object_numbers) == 0:
        return np.zeros((0, 2, num_control_points), dtype=float)

    return np.stack(
        tuple(
            _control_points_for_object(label_image == object_number, num_control_points)
            for object_number in object_numbers
        ),
        axis=0,
    )


def _control_points_for_object(
    mask: np.ndarray,
    num_control_points: int,
) -> np.ndarray:
    path_coords = trace_skeleton_path(skeletonize_worm_mask(mask))
    if len(path_coords) < 2:
        path_coords = _fallback_object_path(mask)
    cumul_lengths = calculate_cumulative_lengths(path_coords)
    return sample_control_points(
        path_coords,
        cumul_lengths,
        num_control_points,
    ).T


def _fallback_object_path(mask: np.ndarray) -> np.ndarray:
    coords = np.argwhere(mask)
    if len(coords) == 0:
        return np.zeros((1, 2), dtype=float)
    if len(coords) == 1:
        return coords.astype(float)

    centered = coords - np.mean(coords, axis=0)
    _, _, vh = np.linalg.svd(centered, full_matrices=False)
    projection = centered @ vh[0]
    order = np.argsort(projection)
    return coords[order[[0, -1]]].astype(float)
