from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np
import scipy.ndimage
from scipy.ndimage import label

from openhcs.core.object_labels.label_declarations import ObjectLabelRepresentation
from openhcs.core.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from openhcs.core.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import _propagate_labels_and_distances_zero_image_numba
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    calculate_cumulative_lengths,
    eight_connectivity,
    endpoints,
    rebuild_worm_from_control_points_approx,
    sample_control_points,
)

MAX_CLUSTER_PATHS = 400


MAX_CLUSTER_PATH_SETS_CONSIDERED = 50_000


@dataclass(frozen=True, slots=True)
class WormControlPointGeometry:
    """CP-compatible geometry derived from sampled worm control points."""

    control_coords: np.ndarray
    path_length: float

    @classmethod
    def from_path_coords(
        cls,
        path_coords: np.ndarray,
        cumulative_lengths: np.ndarray,
        *,
        num_control_points: int,
    ) -> WormControlPointGeometry:
        """Sample one path once for all downstream worm geometry consumers."""

        if len(path_coords) < 2:
            return cls(
                np.zeros((num_control_points, 2), dtype=float),
                0.0,
            )
        return cls(
            sample_control_points(
                path_coords,
                cumulative_lengths,
                num_control_points,
            ),
            float(cumulative_lengths[-1]),
        )

    @property
    def angles(self) -> np.ndarray:
        """Extract angles at each interior control point."""
        if len(self.control_coords) < 3:
            return np.array([])
        segments_delta = self.control_coords[1:] - self.control_coords[:-1]
        segment_bearings = np.arctan2(segments_delta[:, 0], segments_delta[:, 1])
        angles = segment_bearings[1:] - segment_bearings[:-1]
        angles[angles > np.pi] -= 2 * np.pi
        angles[angles < -np.pi] += 2 * np.pi
        return angles


@dataclass(frozen=True, slots=True)
class WormLabelCandidates:
    """The two semantic object-label roles produced by worm untangling."""

    overlapping: ObjectLabelValue
    nonoverlapping: ObjectLabelPayload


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

        _propagated, distances = _propagate_labels_and_distances_zero_image_numba(
            np.ascontiguousarray(endpoint_labels, dtype=np.int32),
            np.ascontiguousarray(traced_segments, dtype=np.bool_),
            1.0,
            -1.0,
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


@dataclass(frozen=True, slots=True)
class WormClusterPathSelectionPolicy:
    """Shape and coverage policy for selecting candidate paths in a worm cluster."""

    median_worm_area: float | None
    component_area: int
    num_control_points: int
    mean_angles: np.ndarray
    inv_angles_covariance_matrix: np.ndarray
    cost_threshold: float
    overlap_weight: float
    leftover_weight: float
    min_path_length: float
    max_path_length: float

    def select(self, graph: WormGraph, paths: list[WormGraphPath]) -> list[np.ndarray]:
        paths_costs_and_coords: list[tuple[WormGraphPath, float, np.ndarray]] = []
        for path in paths:
            coords = path.to_pixel_coords(graph)
            cumulative_lengths = calculate_cumulative_lengths(coords)
            total_length = float(cumulative_lengths[-1])
            if (
                total_length > self.max_path_length
                or total_length < self.min_path_length
            ):
                continue
            cost = WormShapeCostRequest(
                geometry=WormControlPointGeometry.from_path_coords(
                    coords,
                    cumulative_lengths,
                    num_control_points=self.num_control_points,
                ),
                mean_angles=self.mean_angles,
                inv_angles_covariance_matrix=self.inv_angles_covariance_matrix,
            ).cost
            if cost < self.cost_threshold:
                paths_costs_and_coords.append((path, cost, coords))
        if not paths_costs_and_coords:
            return []
        costs = np.asarray(
            [cost for _path, cost, _coords in paths_costs_and_coords],
            dtype=float,
        )
        order = np.lexsort([costs])
        if len(order) > MAX_CLUSTER_PATHS:
            order = order[:MAX_CLUSTER_PATHS]
        costs = costs[order]
        path_segment_matrix = np.zeros((len(graph.segments), len(order)), dtype=bool)
        for column, ordered_index in enumerate(order):
            path = paths_costs_and_coords[int(ordered_index)][0]
            path_segment_matrix[list(path.segments), column] = True
        selected_indexes = WormPathSubsetSelectionContext(
            costs=costs,
            path_segment_matrix=path_segment_matrix,
            segment_lengths=graph.segment_lengths,
            overlap_weight=self.overlap_weight,
            leftover_weight=self.leftover_weight,
            max_worms=_cluster_max_worms(
                self.component_area, median_worm_area=MedianWormAreaPresence.from_optional(self.median_worm_area)
            ),
        ).select()
        return [
            paths_costs_and_coords[int(order[selected_index])][2]
            for selected_index in selected_indexes
        ]


class MedianWormAreaPresence(ABC):
    """Presence family for median_worm_area in _cluster_max_worms."""

    @abstractmethod
    def for_median_worm_area_cluster_max_worms(self, component_area: int) -> int:
        """Apply median_worm_area presence in _cluster_max_worms."""
        ...

    @classmethod
    def from_optional(cls, value: object) -> MedianWormAreaPresence:
        return AbsentMedianWormAreaPresence() if value is None else HeldMedianWormAreaPresence(value)


@dataclass(frozen=True)
class AbsentMedianWormAreaPresence(MedianWormAreaPresence):
    """Absent `MedianWormAreaPresence` carrying no value."""

    def for_median_worm_area_cluster_max_worms(self, component_area: int) -> int:
        return 1


@dataclass(frozen=True)
class HeldMedianWormAreaPresence(MedianWormAreaPresence):
    """Held `MedianWormAreaPresence` carrying its present value."""

    value: float

    def for_median_worm_area_cluster_max_worms(self, component_area: int) -> int:
        if self.value <= 0:
            return 1
        return max(1, int(np.ceil(component_area / self.value)))


def _cluster_max_worms(component_area: int, *, median_worm_area: MedianWormAreaPresence) -> int:
    return median_worm_area.for_median_worm_area_cluster_max_worms(component_area)


@dataclass(frozen=True, slots=True)
class WormPathSelectionState:
    """Mutable-search state returned immutably between path selection levels."""

    best_subset: list[int]
    best_cost: float
    path_segment_matrix: np.ndarray
    path_choices: np.ndarray


@dataclass(frozen=True, slots=True)
class WormPathSubsetSelectionContext:
    """CP path coverage objective for selecting non-overlapping worm paths."""

    costs: np.ndarray
    path_segment_matrix: np.ndarray
    segment_lengths: np.ndarray
    overlap_weight: float
    leftover_weight: float
    max_worms: int

    def select(self) -> list[int]:
        state = WormPathSelectionState(
            best_subset=[],
            best_cost=float(np.sum(self.segment_lengths) * self.leftover_weight),
            path_segment_matrix=self.path_segment_matrix.astype(int),
            path_choices=np.eye(len(self.costs), dtype=bool),
        )
        for _level in range(min(self.max_worms, len(self.costs))):
            state = self._select_one_level(state)
            if np.prod(state.path_choices.shape) == 0:
                break
        return state.best_subset

    def _select_one_level(
        self, state: WormPathSelectionState
    ) -> WormPathSelectionState:
        partial_costs = (
            np.sum(self.costs[:, np.newaxis] * state.path_choices, axis=0)
            + np.sum(
                np.maximum(state.path_segment_matrix - 1, 0)
                * self.segment_lengths[:, np.newaxis],
                axis=0,
            )
            * self.overlap_weight
        )
        total_costs = (
            partial_costs
            + np.sum(
                (state.path_segment_matrix == 0) * self.segment_lengths[:, np.newaxis],
                axis=0,
            )
            * self.leftover_weight
        )
        order = np.lexsort([total_costs])
        best_subset = state.best_subset
        best_cost = state.best_cost
        if len(order) and total_costs[order[0]] < best_cost:
            best_subset = np.flatnonzero(state.path_choices[:, order[0]]).tolist()
            best_cost = float(total_costs[order[0]])
        mask = partial_costs < best_cost
        if not np.any(mask):
            return self._empty_state(best_subset, best_cost)
        order = order[mask[order]]
        if len(order) * len(self.costs) > MAX_CLUSTER_PATH_SETS_CONSIDERED:
            order = order[: 1 + MAX_CLUSTER_PATH_SETS_CONSIDERED // len(self.costs)]
        path_segment_matrix = state.path_segment_matrix[:, order]
        path_choices = state.path_choices[:, order]
        i, j = np.mgrid[0 : len(self.costs), 0 : len(self.costs)]
        disallow = i >= j
        allowed = np.dot(disallow, path_choices) == 0
        if not np.any(allowed):
            return self._empty_state(best_subset, best_cost)
        i, j = np.argwhere(allowed).transpose()
        return WormPathSelectionState(
            best_subset=best_subset,
            best_cost=best_cost,
            path_segment_matrix=self.path_segment_matrix[:, i]
            + path_segment_matrix[:, j],
            path_choices=np.eye(len(self.costs), dtype=bool)[:, i] | path_choices[:, j],
        )

    def _empty_state(
        self, best_subset: list[int], best_cost: float
    ) -> WormPathSelectionState:
        return WormPathSelectionState(
            best_subset=best_subset,
            best_cost=best_cost,
            path_segment_matrix=np.zeros((len(self.costs), 0), dtype=int),
            path_choices=np.zeros((len(self.costs), 0), dtype=bool),
        )


def _worm_label_outputs(
    worm_geometries: Sequence[WormControlPointGeometry],
    *,
    source_image: object,
    image_shape: tuple[int, int],
    radii_from_training: np.ndarray,
) -> WormLabelCandidates:
    ijv_parts: list[np.ndarray] = []
    overlap_hits = np.zeros(image_shape, dtype=np.int16)
    overlapping = np.zeros(image_shape, dtype=np.int32)
    for object_number, geometry in enumerate(worm_geometries, start=1):
        rows, cols = _reconstructed_worm_pixels(
            geometry,
            image_shape=image_shape,
            radii_from_training=radii_from_training,
        )
        if len(rows) == 0:
            continue
        ijv_parts.append(
            np.column_stack(
                (
                    rows.astype(np.int32, copy=False),
                    cols.astype(np.int32, copy=False),
                    np.full(len(rows), object_number, dtype=np.int32),
                )
            )
        )
        overlap_hits[rows, cols] += 1
        overlapping[rows, cols] = object_number
    nonoverlapping = overlapping.copy()
    nonoverlapping[overlap_hits != 1] = 0
    ijv = (
        np.vstack(ijv_parts).astype(np.int32, copy=False)
        if ijv_parts
        else np.zeros((0, 3), dtype=np.int32)
    )
    sparse_overlapping = SourceImageObjectLabelBuildRequest(
        image=source_image, labels=SparseIJVLabelRows(ijv)
    ).payload(
        representation=ObjectLabelRepresentation.SPARSE_IJV,
    )
    nonoverlapping_payload = SourceImageObjectLabelBuildRequest(
        image=source_image,
        labels=nonoverlapping,
    ).payload()
    return WormLabelCandidates(
        overlapping=sparse_overlapping,
        nonoverlapping=nonoverlapping_payload,
    )


def _reconstructed_worm_pixels(
    geometry: WormControlPointGeometry,
    *,
    image_shape: tuple[int, int],
    radii_from_training: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    if len(geometry.control_coords) < 2:
        return (np.zeros(0, dtype=int), np.zeros(0, dtype=int))
    return rebuild_worm_from_control_points_approx(
        geometry.control_coords,
        radii_from_training,
        image_shape,
    )


@dataclass(frozen=True, slots=True)
class WormShapeCostRequest:
    """Mahalanobis-style CP worm shape cost for one candidate path."""

    geometry: WormControlPointGeometry
    mean_angles: np.ndarray
    inv_angles_covariance_matrix: np.ndarray

    @property
    def cost(self) -> float:
        num_control_points = len(self.geometry.control_coords)
        if len(self.mean_angles) != num_control_points - 1:
            return 0.0
        expected_shape = (num_control_points - 1, num_control_points - 1)
        if self.inv_angles_covariance_matrix.shape != expected_shape:
            return 0.0
        feature_vector = (
            np.hstack((self.geometry.angles, [self.geometry.path_length]))
            - self.mean_angles
        )
        return float(
            feature_vector @ self.inv_angles_covariance_matrix @ feature_vector
        )

    def passes(self, cost_threshold: float) -> bool:
        return self.cost < cost_threshold
