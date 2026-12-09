from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from openhcs.core.util.numba_runtime import njit


def feret_diameters_from_labels(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Return CP-compatible minimum and maximum Feret diameters."""
    label_array = np.asarray(labels, dtype=np.int32)
    if label_array.ndim != 2:
        raise ValueError(
            f"Feret diameters require 2-D labels, got {label_array.ndim}D."
        )
    return _feret_diameters_from_labels_numba(
        np.ascontiguousarray(label_array),
        np.asarray(label_ids, dtype=np.int32),
    )


@dataclass(frozen=True, slots=True)
class CellProfilerLabelHull:
    """Grouped outline geometry with CellProfiler's exact envelope ordering."""

    label_ids: np.ndarray
    point_offsets: np.ndarray
    point_rows: np.ndarray
    point_columns: np.ndarray

    @classmethod
    def from_labels(
        cls, labels: np.ndarray, label_ids: np.ndarray
    ) -> CellProfilerLabelHull:
        """Group outline pixels in the caller's original label-ID domain."""
        indexes = np.asarray(label_ids, dtype=np.int32)
        _counts, offsets, rows, columns = _outline_points_by_label_numba(
            np.ascontiguousarray(labels, dtype=np.int32), indexes
        )
        return cls(indexes, offsets, rows, columns)

    @classmethod
    def from_requested_positions(
        cls, labels: np.ndarray, requested_indexes: np.ndarray
    ) -> CellProfilerLabelHull:
        """Project outlines onto CP's requested row ordinals without a new frame."""
        requested = np.asarray(requested_indexes, dtype=np.int32)
        positive_positions = np.flatnonzero(requested > 0)
        sorted_positions = positive_positions[np.argsort(requested[positive_positions])]
        _counts, offsets, rows, columns = _outline_points_at_positions_numba(
            np.ascontiguousarray(labels, dtype=np.int32),
            requested[sorted_positions],
            sorted_positions,
            requested.size,
        )
        indexes = np.arange(1, requested.size + 1, dtype=np.int32)
        return cls(indexes, offsets, rows, columns)

    def vertices(self) -> tuple[np.ndarray, np.ndarray]:
        """Return exact ordered vertex rows and per-label counts."""
        return _cellprofiler_hull_vertices_numba(
            self.label_ids, self.point_offsets, self.point_rows, self.point_columns
        )


@njit(cache=True)
def _outline_points_at_positions_numba(
    labels: np.ndarray,
    sorted_labels: np.ndarray,
    sorted_positions: np.ndarray,
    object_count: int,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Group selected outlines directly in their original row-major order."""
    counts = np.zeros(object_count, np.int64)
    offsets = np.zeros(object_count + 1, np.int64)
    if sorted_labels.size == 0:
        return counts, offsets, np.empty(0, np.int64), np.empty(0, np.int64)
    height, width = labels.shape
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or not _is_label_outline_pixel_numba(labels, y, x, label):
                continue
            index = np.searchsorted(sorted_labels, label)
            if index < sorted_labels.size and int(sorted_labels[index]) == label:
                counts[sorted_positions[index]] += 1
    for i in range(object_count):
        offsets[i + 1] = offsets[i] + counts[i]
    ys = np.empty(offsets[-1], np.int64)
    xs = np.empty(offsets[-1], np.int64)
    cursor = offsets.copy()
    for y in range(height):
        for x in range(width):
            label = int(labels[y, x])
            if label <= 0 or not _is_label_outline_pixel_numba(labels, y, x, label):
                continue
            index = np.searchsorted(sorted_labels, label)
            if index >= sorted_labels.size or int(sorted_labels[index]) != label:
                continue
            object_index = sorted_positions[index]
            position = cursor[object_index]
            ys[position] = y
            xs[position] = x
            cursor[object_index] += 1
    return counts, offsets, ys, xs


@njit(cache=True)
def _cellprofiler_column_envelope_vertices_numba(
    row_minimum: np.ndarray,
    row_maximum: np.ndarray,
    column_offset: int,
    vertices: np.ndarray,
) -> int:
    """Fill caller-owned vertices using CP's exact ordered envelope walk."""
    columns = np.flatnonzero(row_minimum != np.iinfo(np.int64).max)
    vertex_count = 0
    for k in range(2 * columns.size):
        if k < columns.size:
            col = columns[k]
            y = row_minimum[col]
        else:
            col = columns[2 * columns.size - 1 - k]
            y = row_maximum[col]
        x = col + column_offset
        if (
            vertex_count
            and vertices[vertex_count - 1, 0] == y
            and vertices[vertex_count - 1, 1] == x
        ):
            continue
        while vertex_count >= 2:
            previous_y = vertices[vertex_count - 2, 0]
            previous_x = vertices[vertex_count - 2, 1]
            middle_y = vertices[vertex_count - 1, 0]
            middle_x = vertices[vertex_count - 1, 1]
            cross = (middle_x - previous_x) * (y - middle_y) - (x - middle_x) * (
                middle_y - previous_y
            )
            if cross > 0 or (cross == 0 and middle_x > previous_x and middle_x > x):
                break
            vertex_count -= 1
        vertices[vertex_count, 0] = y
        vertices[vertex_count, 1] = x
        vertex_count += 1
    if (
        vertex_count > 1
        and vertices[vertex_count - 1, 0] == vertices[0, 0]
        and vertices[vertex_count - 1, 1] == vertices[0, 1]
    ):
        vertex_count -= 1
    return vertex_count


@njit(cache=True)
def _cellprofiler_hull_vertices_numba(
    indexes: np.ndarray,
    offsets: np.ndarray,
    point_y: np.ndarray,
    point_x: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Project column envelopes through the exact CP ordered stack walk."""
    hull_counts = np.zeros(indexes.size, np.int32)
    # Each occupied column contributes at most two input candidates.
    output = np.empty((2 * point_y.size, 3), np.int32)
    output_count = 0
    for object_index in range(indexes.size):
        start = offsets[object_index]
        stop = offsets[object_index + 1]
        if start == stop:
            continue
        first = point_x[start]
        last = first
        for p in range(start + 1, stop):
            first = min(first, point_x[p])
            last = max(last, point_x[p])
        row_minimum = np.full(last - first + 1, np.iinfo(np.int64).max, np.int64)
        row_maximum = np.full(last - first + 1, np.iinfo(np.int64).min, np.int64)
        for p in range(start, stop):
            col = point_x[p] - first
            y = point_y[p]
            row_minimum[col] = min(row_minimum[col], y)
            row_maximum[col] = max(row_maximum[col], y)
        column_count = np.count_nonzero(row_minimum != np.iinfo(np.int64).max)
        vertices = np.empty((2 * column_count, 2), np.int64)
        vertex_count = _cellprofiler_column_envelope_vertices_numba(
            row_minimum, row_maximum, first, vertices
        )
        hull_counts[object_index] = vertex_count
        for p in range(vertex_count):
            output[output_count, 0] = indexes[object_index]
            output[output_count, 1] = vertices[p, 0]
            output[output_count, 2] = vertices[p, 1]
            output_count += 1
    return output[:output_count].copy(), hull_counts


@njit(cache=True)
def _feret_diameters_from_labels_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    object_count = label_ids.size
    min_diameters = np.zeros(object_count, dtype=np.float64)
    max_diameters = np.zeros(object_count, dtype=np.float64)
    if object_count == 0:
        return min_diameters, max_diameters

    counts, offsets, point_y, point_x = _outline_points_by_label_numba(
        labels,
        label_ids,
    )
    if point_y.size == 0:
        return min_diameters, max_diameters

    for object_index in range(object_count):
        count = counts[object_index]
        if count <= 1:
            continue
        hull_y = np.empty(count * 2, dtype=np.int64)
        hull_x = np.empty(count * 2, dtype=np.int64)
        hull_count = _monotone_label_hull_numba(
            point_y,
            point_x,
            offsets[object_index],
            count,
            hull_y,
            hull_x,
        )
        min_diameter, max_diameter = _feret_diameters_from_hull_numba(
            hull_y,
            hull_x,
            hull_count,
        )
        min_diameters[object_index] = min_diameter
        max_diameters[object_index] = max_diameter
    return min_diameters, max_diameters


@njit(cache=True)
def _outline_points_by_label_numba(
    labels: np.ndarray,
    label_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Derive raw-label output positions for the shared outline projection."""
    sorted_output_indexes = np.argsort(label_ids)
    return _outline_points_at_positions_numba(
        labels, label_ids[sorted_output_indexes], sorted_output_indexes, label_ids.size
    )


@njit(cache=True)
def _is_label_outline_pixel_numba(
    labels: np.ndarray,
    y: int,
    x: int,
    label_id: int,
) -> bool:
    if y == 0 or x == 0 or y == labels.shape[0] - 1 or x == labels.shape[1] - 1:
        return True
    for dy in range(-1, 2):
        for dx in range(-1, 2):
            if dy == 0 and dx == 0:
                continue
            if int(labels[y + dy, x + dx]) != label_id:
                return True
    return False


@njit(cache=True)
def _monotone_label_hull_numba(
    point_y: np.ndarray,
    point_x: np.ndarray,
    start: int,
    count: int,
    hull_y: np.ndarray,
    hull_x: np.ndarray,
) -> int:
    if count <= 1:
        if count == 1:
            hull_y[0] = point_y[start]
            hull_x[0] = point_x[start]
        return count

    hull_count = 0
    for offset in range(count):
        py = point_y[start + offset]
        px = point_x[start + offset]
        while (
            hull_count >= 2
            and _cross_label_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1

    lower_count = hull_count
    for offset in range(count - 2, -1, -1):
        py = point_y[start + offset]
        px = point_x[start + offset]
        while (
            hull_count > lower_count
            and _cross_label_hull_points_numba(
                hull_y[hull_count - 2],
                hull_x[hull_count - 2],
                hull_y[hull_count - 1],
                hull_x[hull_count - 1],
                py,
                px,
            )
            <= 0
        ):
            hull_count -= 1
        hull_y[hull_count] = py
        hull_x[hull_count] = px
        hull_count += 1

    if hull_count > 1:
        hull_count -= 1
    return hull_count


@njit(cache=True)
def _cross_label_hull_points_numba(
    ay: int,
    ax: int,
    by: int,
    bx: int,
    cy: int,
    cx: int,
) -> int:
    return (by - ay) * (cx - ax) - (bx - ax) * (cy - ay)


@njit(cache=True)
def _feret_diameters_from_hull_numba(
    hull_y: np.ndarray,
    hull_x: np.ndarray,
    hull_count: int,
) -> tuple[float, float]:
    if hull_count <= 1:
        return 0.0, 0.0

    max_distance_sq = 0.0
    for first_index in range(hull_count):
        first_y = float(hull_y[first_index])
        first_x = float(hull_x[first_index])
        for second_index in range(first_index + 1, hull_count):
            dy = float(hull_y[second_index]) - first_y
            dx = float(hull_x[second_index]) - first_x
            distance_sq = dy * dy + dx * dx
            if distance_sq > max_distance_sq:
                max_distance_sq = distance_sq

    if hull_count == 2:
        return 0.0, np.sqrt(max_distance_sq)

    min_width_sq = np.inf
    for edge_index in range(hull_count):
        next_index = 0 if edge_index == hull_count - 1 else edge_index + 1
        y0 = float(hull_y[edge_index])
        x0 = float(hull_x[edge_index])
        edge_y = float(hull_y[next_index]) - y0
        edge_x = float(hull_x[next_index]) - x0
        edge_length_sq = edge_y * edge_y + edge_x * edge_x
        if edge_length_sq == 0.0:
            continue

        edge_width_sq = 0.0
        for point_index in range(hull_count):
            point_y = float(hull_y[point_index]) - y0
            point_x = float(hull_x[point_index]) - x0
            cross = edge_y * point_x - edge_x * point_y
            distance_sq = (cross * cross) / edge_length_sq
            if distance_sq > edge_width_sq:
                edge_width_sq = distance_sq
        if edge_width_sq < min_width_sq:
            min_width_sq = edge_width_sq

    if not np.isfinite(min_width_sq):
        min_width_sq = 0.0
    return np.sqrt(min_width_sq), np.sqrt(max_distance_sq)
