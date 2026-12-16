from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import scipy.ndimage
from scipy.ndimage import label

from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import (
    ZERO_PROPAGATION_IMAGE,
    _propagate_labels_and_distances_numba,
)
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import calculate_cumulative_lengths
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
    eight_connectivity,
    endpoints,
)


@dataclass(frozen=True, slots=True)
class WormGraphPath:
    """Ordered path through a CP worm graph."""

    segments: tuple[int, ...]
    branch_areas: tuple[int, ...]

    def to_pixel_coords(self, graph: WormGraph) -> np.ndarray:
        if len(self.segments) == 1:
            return graph.segments[self.segments[0]][0]
        direction = graph.incidence_directions[self.branch_areas[0], self.segments[0]]
        result = [graph.segments[self.segments[0]][int(direction)]]
        for branch_area, segment in zip(
            self.branch_areas, self.segments[1:], strict=True
        ):
            direction = not graph.incidence_directions[branch_area, segment]
            result.append(graph.segments[segment][int(direction)])
        return np.vstack(result)


@dataclass(frozen=True, slots=True)
class WormGraph:
    """CP worm branch-area graph with path enumeration semantics."""

    segments: tuple[tuple[np.ndarray, np.ndarray], ...]
    segment_lengths: np.ndarray
    incidence_matrix: np.ndarray
    incidence_directions: np.ndarray
    incident_branch_areas: tuple[np.ndarray, ...]
    incident_segments: tuple[np.ndarray, ...]

    def paths_between_lengths(
        self, *, min_length: float, max_length: float
    ) -> list[WormGraphPath]:
        paths: list[WormGraphPath] = []
        for segment_index, current_length in enumerate(self.segment_lengths):
            if current_length >= min_length:
                paths.append(WormGraphPath((segment_index,), ()))
            unfinished_branches = tuple(
                (
                    (int(branch_index),)
                    for branch_index in self.incident_branch_areas[segment_index]
                )
            )
            paths.extend(
                self._paths_from(
                    unfinished_segments=(segment_index,),
                    unfinished_branch_areas=unfinished_branches,
                    current_length=float(current_length),
                    min_length=min_length,
                    max_length=max_length,
                )
            )
        return paths

    def _paths_from(
        self,
        *,
        unfinished_segments: tuple[int, ...],
        unfinished_branch_areas: tuple[tuple[int, ...], ...],
        current_length: float,
        min_length: float,
        max_length: float,
    ) -> list[WormGraphPath]:
        if not unfinished_segments:
            return []
        paths: list[WormGraphPath] = []
        last_segment = unfinished_segments[-1]
        for unfinished_branch in unfinished_branch_areas:
            end_branch = unfinished_branch[-1]
            direction = self.incidence_directions[end_branch, last_segment]
            last_coord = self.segments[last_segment][int(direction)][-1]
            for segment_index in self.incident_segments[end_branch]:
                segment_index = int(segment_index)
                if segment_index in unfinished_segments:
                    continue
                direction = not self.incidence_directions[end_branch, segment_index]
                first_coord = self.segments[segment_index][int(direction)][0]
                gap_length = float(np.sqrt(np.sum((last_coord - first_coord) ** 2)))
                next_length = (
                    current_length + gap_length + self.segment_lengths[segment_index]
                )
                if next_length > max_length:
                    continue
                next_segments = (*unfinished_segments, segment_index)
                if segment_index > unfinished_segments[0] and next_length >= min_length:
                    paths.append(WormGraphPath(next_segments, unfinished_branch))
                next_branches = tuple(
                    (
                        (*unfinished_branch, int(branch_index))
                        for branch_index in self.incident_branch_areas[segment_index]
                        if int(branch_index) != end_branch
                        and int(branch_index) not in unfinished_branch
                    )
                )
                paths.extend(
                    self._paths_from(
                        unfinished_segments=next_segments,
                        unfinished_branch_areas=next_branches,
                        current_length=float(next_length),
                        min_length=min_length,
                        max_length=max_length,
                    )
                )
        return paths


@dataclass(frozen=True, slots=True)
class WormSegmentTrace:
    """Ordered pixels, labels, and distances for traced worm graph segments."""

    rows: np.ndarray
    columns: np.ndarray
    labels: np.ndarray
    order: np.ndarray
    distance: np.ndarray
    segment_count: int

    @classmethod
    def from_segments(cls, segments: np.ndarray) -> WormSegmentTrace:
        segment_labels, segment_count = label(segments, structure=eight_connectivity())
        if segment_count == 0:
            empty_i = np.zeros(0, dtype=int)
            empty_distance = np.zeros(0, dtype=float)
            return cls(empty_i, empty_i, empty_i, empty_i, empty_distance, 0)

        endpoint_mask = endpoints(segments)
        order_image = np.arange(np.prod(segments.shape))
        order_image.shape = segments.shape
        order_image[~endpoint_mask] += np.prod(segments.shape)
        label_range = np.arange(segment_count + 1).astype(int)
        endpoint_loc = np.array(
            scipy.ndimage.minimum_position(order_image, segment_labels, label_range),
            dtype=int,
        )
        endpoint_labels = np.zeros(segment_labels.shape, dtype=np.int16)
        endpoint_labels[endpoint_loc[:, 0], endpoint_loc[:, 1]] = segment_labels[
            endpoint_loc[:, 0], endpoint_loc[:, 1]
        ]

        loops = ~endpoint_mask[endpoint_loc[1:, 0], endpoint_loc[1:, 1]]
        if np.any(loops):
            dilated_endpoint_labels = scipy.ndimage.grey_dilation(
                endpoint_labels,
                footprint=np.ones((3, 3), bool),
            )
            dilated_endpoint_labels[dilated_endpoint_labels != segment_labels] = 0
            loop_endpoints = np.array(
                scipy.ndimage.maximum_position(
                    order_image,
                    dilated_endpoint_labels.astype(int),
                    label_range[1:][loops],
                ),
                dtype=int,
            )
            traced_segments = segments.copy()
            traced_segments[loop_endpoints[:, 0], loop_endpoints[:, 1]] = False
        else:
            traced_segments = segments

        _propagated, distances = _propagate_labels_and_distances_numba(
            ZERO_PROPAGATION_IMAGE,
            np.ascontiguousarray(endpoint_labels, dtype=np.int32),
            np.ascontiguousarray(traced_segments, dtype=np.bool_),
            1.0,
            -1.0,
            True,
        )
        if np.any(loops):
            distances[loop_endpoints[:, 0], loop_endpoints[:, 1]] = np.inf

        rows, columns = np.mgrid[0 : segments.shape[0], 0 : segments.shape[1]]
        rows = rows[segments]
        columns = columns[segments]
        labels = segment_labels[segments]
        distance_values = distances[segments]
        sort_order = np.lexsort((distance_values, labels))
        rows = rows[sort_order]
        columns = columns[sort_order]
        labels = labels[sort_order]
        distance_values = distance_values[sort_order]
        segment_order = np.arange(len(rows), dtype=int)
        areas = np.bincount(labels)
        indexes = np.cumsum(areas) - areas
        segment_order -= indexes[labels]
        return cls(
            rows.astype(int),
            columns.astype(int),
            labels.astype(int),
            segment_order,
            distance_values,
            segment_count,
        )


def _worm_graph_from_branching_areas(
    branch_areas: np.ndarray, segments: np.ndarray
) -> WormGraph:
    branch_labels, branch_count = label(branch_areas, structure=eight_connectivity())
    trace = WormSegmentTrace.from_segments(segments)
    if trace.segment_count == 0:
        empty_incidence = np.zeros((branch_count, 0), dtype=bool)
        return WormGraph(
            segments=(),
            segment_lengths=np.zeros(0, dtype=float),
            incidence_matrix=empty_incidence,
            incidence_directions=empty_incidence.copy(),
            incident_branch_areas=(),
            incident_segments=tuple(
                (np.zeros(0, dtype=int) for _ in range(branch_count))
            ),
        )
    sort_order = np.lexsort((trace.order, trace.labels))
    i = trace.rows[sort_order]
    j = trace.columns[sort_order]
    labels = trace.labels[sort_order]
    order = trace.order[sort_order]
    segment_count = trace.segment_count
    counts = np.bincount(labels)[1:]
    indexes = np.cumsum(counts) - counts
    coords = np.column_stack((i, j))
    graph_segments = tuple(
        (
            (
                coords[indexes[index] : indexes[index] + counts[index]],
                coords[indexes[index] : indexes[index] + counts[index]][::-1],
            )
            for index in range(len(counts))
        )
    )
    start_labels = np.zeros(segments.shape, dtype=int)
    starts = order == 0
    start_labels[i[starts], j[starts]] = labels[starts]
    ends = np.cumsum(counts) - 1
    end_labels = np.zeros(segments.shape, dtype=int)
    end_labels[i[ends], j[ends]] = labels[ends]
    incidence_directions = _incidence_matrix(
        branch_labels, branch_count, start_labels, segment_count
    )
    incidence_matrix = _incidence_matrix(
        branch_labels, branch_count, end_labels, segment_count
    )
    incidence_matrix |= incidence_directions
    segment_lengths = np.array(
        [calculate_cumulative_lengths(segment[0])[-1] for segment in graph_segments],
        dtype=float,
    )
    incident_segments = tuple(
        (
            np.flatnonzero(incidence_matrix[branch_index, :])
            for branch_index in range(branch_count)
        )
    )
    incident_branch_areas = tuple(
        (
            np.flatnonzero(incidence_matrix[:, segment_index])
            for segment_index in range(segment_count)
        )
    )
    return WormGraph(
        segments=graph_segments,
        segment_lengths=segment_lengths,
        incidence_matrix=incidence_matrix,
        incidence_directions=incidence_directions,
        incident_branch_areas=incident_branch_areas,
        incident_segments=incident_segments,
    )


def _incidence_matrix(
    branch_labels: np.ndarray,
    branch_count: int,
    endpoint_labels: np.ndarray,
    segment_count: int,
) -> np.ndarray:
    incidence = np.zeros((branch_count, segment_count), dtype=bool)
    if branch_count == 0 or segment_count == 0:
        return incidence
    rows, columns = np.nonzero(branch_labels)
    height, width = branch_labels.shape
    for row, column in zip(rows, columns, strict=True):
        branch_id = int(branch_labels[row, column])
        for row_delta in (-1, 0, 1):
            neighbor_row = row + row_delta
            if neighbor_row < 0 or neighbor_row >= height:
                continue
            for column_delta in (-1, 0, 1):
                neighbor_column = column + column_delta
                if neighbor_column < 0 or neighbor_column >= width:
                    continue
                segment_id = int(endpoint_labels[neighbor_row, neighbor_column])
                if segment_id > 0:
                    incidence[branch_id - 1, segment_id - 1] = True
    return incidence
