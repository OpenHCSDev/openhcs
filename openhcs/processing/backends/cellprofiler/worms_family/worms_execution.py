from __future__ import annotations

import re
from dataclasses import dataclass
from enum import Enum
from typing import TypeVar

import numpy as np
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from scipy.ndimage import binary_erosion, find_objects, label

from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    calculate_cumulative_lengths,
    skeletonize_worm_mask,
)
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import eight_connectivity
from collections.abc import Sequence
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.object_labels.object_label_storage import (
    object_label_dense_array,
    object_label_sparse_ijv_rows,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from scipy.ndimage import binary_dilation, binary_opening
from openhcs.interop.cellprofiler.worm_measurements import WormControlPointMeasurementSchema
from openhcs.processing.backends.cellprofiler.object_analysis.object_images import ImageMode
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
    branchpoints,
)
from skimage.segmentation import find_boundaries

from arraypipe.object_labels.label_declarations import ObjectLabelRepresentation
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_sparse_labels import SparseIJVLabelRows
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    rebuild_worm_from_control_points_approx,
    sample_control_points,
)

import scipy.ndimage
from openhcs.processing.backends.cellprofiler.shared.distance_propagation_numba import (
    ZERO_PROPAGATION_IMAGE,
    _propagate_labels_and_distances_numba,
)
from openhcs.processing.backends.cellprofiler.shared.worm_skeleton_tables import (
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

def select_worm_cluster_paths(
    graph: WormGraph,
    paths: list[WormGraphPath],
    *,
    mean_angles: np.ndarray,
    inv_angles_covariance_matrix: np.ndarray,
    overlap_weight: float,
    leftover_weight: float,
    max_worms: int,
    num_control_points: int,
    cost_threshold: float,
    min_path_length: float,
    max_path_length: float,
) -> list[np.ndarray]:
    """Select candidate worm paths in a cluster by shape cost and segment coverage."""
    paths_costs_and_coords: list[tuple[WormGraphPath, float, np.ndarray]] = []
    for path in paths:
        coords = path.to_pixel_coords(graph)
        cumulative_lengths = calculate_cumulative_lengths(coords)
        total_length = float(cumulative_lengths[-1])
        if total_length > max_path_length or total_length < min_path_length:
            continue
        cost = worm_shape_cost(
            WormControlPointGeometry.from_path_coords(
                coords,
                cumulative_lengths,
                num_control_points=num_control_points,
            ),
            mean_angles=mean_angles,
            inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        )
        if cost < cost_threshold:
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
    selected_indexes = _select_worm_path_subset(
        costs=costs,
        path_segment_matrix=path_segment_matrix,
        segment_lengths=graph.segment_lengths,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        max_worms=max_worms,
    )
    return [
        paths_costs_and_coords[int(order[selected_index])][2]
        for selected_index in selected_indexes
    ]

def _cluster_max_worms(
    component_area: int, *, median_worm_area: float
) -> int:
    if median_worm_area <= 0:
        return 1
    return max(1, int(np.ceil(component_area / median_worm_area)))

def _select_worm_path_subset(
    *,
    costs: np.ndarray,
    path_segment_matrix: np.ndarray,
    segment_lengths: np.ndarray,
    overlap_weight: float,
    leftover_weight: float,
    max_worms: int,
) -> list[int]:
    """CP path coverage objective for selecting non-overlapping worm paths."""
    best_subset: list[int] = []
    best_cost = float(np.sum(segment_lengths) * leftover_weight)
    level_segments = path_segment_matrix.astype(int)
    path_choices = np.eye(len(costs), dtype=bool)
    num_paths = len(costs)
    for _level in range(min(max_worms, num_paths)):
        partial_costs = (
            np.sum(costs[:, np.newaxis] * path_choices, axis=0)
            + np.sum(
                np.maximum(level_segments - 1, 0) * segment_lengths[:, np.newaxis],
                axis=0,
            )
            * overlap_weight
        )
        total_costs = (
            partial_costs
            + np.sum(
                (level_segments == 0) * segment_lengths[:, np.newaxis],
                axis=0,
            )
            * leftover_weight
        )
        order = np.lexsort([total_costs])
        if len(order) and total_costs[order[0]] < best_cost:
            best_subset = np.flatnonzero(path_choices[:, order[0]]).tolist()
            best_cost = float(total_costs[order[0]])
        mask = partial_costs < best_cost
        if not np.any(mask):
            break
        order = order[mask[order]]
        if len(order) * num_paths > MAX_CLUSTER_PATH_SETS_CONSIDERED:
            order = order[: 1 + MAX_CLUSTER_PATH_SETS_CONSIDERED // num_paths]
        level_segments = level_segments[:, order]
        path_choices = path_choices[:, order]
        i, j = np.mgrid[0:num_paths, 0:num_paths]
        allowed = np.dot(i >= j, path_choices) == 0
        if not np.any(allowed):
            break
        i, j = np.argwhere(allowed).transpose()
        level_segments = path_segment_matrix[:, i] + level_segments[:, j]
        path_choices = np.eye(num_paths, dtype=bool)[:, i] | path_choices[:, j]
        if np.prod(path_choices.shape) == 0:
            break
    return best_subset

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

def worm_shape_cost(
    geometry: WormControlPointGeometry,
    *,
    mean_angles: np.ndarray,
    inv_angles_covariance_matrix: np.ndarray,
) -> float:
    """Mahalanobis-style CP worm shape cost for one candidate path."""
    num_control_points = len(geometry.control_coords)
    if len(mean_angles) != num_control_points - 1:
        return 0.0
    expected_shape = (num_control_points - 1, num_control_points - 1)
    if inv_angles_covariance_matrix.shape != expected_shape:
        return 0.0
    feature_vector = (
        np.hstack((geometry.angles, [geometry.path_length])) - mean_angles
    )
    return float(feature_vector @ inv_angles_covariance_matrix @ feature_vector)



def build_worm_graph_from_binary(
    binary_image: np.ndarray,
    skeleton: np.ndarray,
    *,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
) -> WormGraph:
    """Build a CP-style worm branch-area/segment graph from binary mask and skeleton."""
    branch_areas = branchpoints(skeleton)
    if max_radius is not None:
        far = binary_erosion(
            binary_image, structure=_cellprofiler_strel_disk(max_radius)
        )
        far = binary_opening(far, structure=eight_connectivity())
        far_labels, _count = label(far)
        if far_labels.size:
            far_counts = np.bincount(
                far_labels.ravel(), weights=branch_areas.ravel().astype(float)
            )
            far[far_counts[far_labels] < 2] = False
            branch_areas |= far
    branch_areas = binary_dilation(branch_areas, structure=eight_connectivity())
    segments = skeleton & ~branch_areas
    if max_skel_length is not None and np.any(segments):
        segments, branch_areas = _insert_long_segment_breakpoints(
            segments,
            branch_areas,
            max_skel_length=max(int(max_skel_length), 2),
        )
    return _worm_graph_from_branching_areas(branch_areas, segments)

def _insert_long_segment_breakpoints(
    segments: np.ndarray, branch_areas: np.ndarray, *, max_skel_length: int
) -> tuple[np.ndarray, np.ndarray]:
    trace = WormSegmentTrace.from_segments(segments)
    if trace.segment_count == 0:
        return (segments, branch_areas)
    max_order = np.zeros(trace.segment_count + 1, dtype=int)
    for label_id in range(1, trace.segment_count + 1):
        label_orders = trace.order[trace.labels == label_id]
        if len(label_orders):
            max_order[label_id] = int(np.max(label_orders))
    big_segment = max_order >= max_skel_length
    segment_count_per_label = np.maximum(
        ((max_order + max_skel_length - 1) / max_skel_length).astype(int), 1
    )
    segment_length = np.maximum(
        ((max_order + 1) / segment_count_per_label).astype(int), 1
    )
    new_breakpoints = (
        (trace.order % segment_length[trace.labels] == segment_length[trace.labels] - 1)
        & (trace.order != max_order[trace.labels])
        & big_segment[trace.labels]
    )
    if not np.any(new_breakpoints):
        return (segments, branch_areas)
    new_branch_areas = np.zeros(segments.shape, dtype=bool)
    new_branch_areas[trace.rows[new_breakpoints], trace.columns[new_breakpoints]] = True
    new_branch_areas = binary_dilation(new_branch_areas, structure=eight_connectivity())
    return (segments & ~new_branch_areas, branch_areas | new_branch_areas)

def _cellprofiler_strel_disk(radius: float) -> np.ndarray:
    """Return CellProfiler/centrosome's disk footprint semantics."""
    integer_radius = int(radius)
    rows, columns = np.mgrid[
        -integer_radius : integer_radius + 1, -integer_radius : integer_radius + 1
    ]
    return rows * rows + columns * columns <= radius * radius

def _offset_path_coords(
    coords: np.ndarray, *, row_offset: int, column_offset: int
) -> np.ndarray:
    if len(coords) == 0:
        return coords
    offset = np.array((row_offset, column_offset), dtype=coords.dtype)
    return coords + offset

def _longest_worm_graph_path_coords(
    binary_image: np.ndarray, skeleton: np.ndarray, *, max_length: float
) -> np.ndarray:
    graph = build_worm_graph_from_binary(binary_image, skeleton)
    longest_coords = np.zeros((0, 2), dtype=int)
    longest_length = 0.0
    for path in graph.paths_between_lengths(min_length=0.0, max_length=max_length):
        coords = path.to_pixel_coords(graph)
        path_length = float(calculate_cumulative_lengths(coords)[-1])
        if path_length >= longest_length:
            longest_coords = coords
            longest_length = path_length
    return longest_coords

def _overlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
    colormap_name: str,
) -> RuntimeArrayData:
    """Render per-worm inner outlines without erasing sparse overlaps."""


    rows = object_label_sparse_ijv_rows(labels)
    row_array = rows.as_array()
    image_shape = tuple(np.asarray(source_image).shape[-2:])
    max_label = int(np.max(row_array[:, rows.label_column])) if row_array.size else 0
    resolved_colormap = (
        "viridis" if colormap_name.strip().casefold() == "default" else colormap_name
    )
    colors = ImageMode.palette(resolved_colormap, max_label)
    output = np.zeros((*image_shape, 3), dtype=np.float32)
    label_ids = row_array[:, rows.label_column].astype(int, copy=False)
    for label_id in np.unique(label_ids[label_ids > 0]):
        label_rows = row_array[label_ids == label_id]
        label_y = label_rows[:, rows.y_column].astype(int, copy=False)
        label_x = label_rows[:, rows.x_column].astype(int, copy=False)
        y_start = max(int(np.min(label_y)) - 1, 0)
        y_stop = min(int(np.max(label_y)) + 2, image_shape[0])
        x_start = max(int(np.min(label_x)) - 1, 0)
        x_stop = min(int(np.max(label_x)) + 2, image_shape[1])
        local_mask = np.zeros((y_stop - y_start, x_stop - x_start), dtype=bool)
        local_mask[label_y - y_start, label_x - x_start] = True
        local_outline = find_boundaries(local_mask, mode="inner")
        output[y_start:y_stop, x_start:x_stop][local_outline] = colors[label_id]
    return source_image.with_pixels(output,
        metadata=source_image.metadata.with_axis(ColourSampleAxisSpec(), -1),)

def _nonoverlapping_worm_outline(
    source_image: RuntimeArrayData,
    labels: ObjectLabelValue,
) -> RuntimeArrayData:
    """Render the binary inner outline of exclusive worm labels."""


    outline = find_boundaries(
        object_label_dense_array(labels, dtype=np.int32),
        mode="inner",
    )
    return source_image.with_pixels(outline,
        metadata=source_image.metadata.without_axis(ColourAxis),)

def _coerce_mean_angles(
    mean_angles: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not mean_angles:
        return np.zeros(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(mean_angles, dtype=float)

def _coerce_inverse_covariance(
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    num_control_points: int,
) -> np.ndarray:
    if not inv_angles_covariance_matrix:
        return np.eye(max(num_control_points - 1, 0), dtype=float)
    return np.asarray(inv_angles_covariance_matrix, dtype=float)

def _coerce_worm_radii(
    radii_from_training: tuple[float, ...], num_control_points: int
) -> np.ndarray:
    if not radii_from_training:
        return np.ones(num_control_points, dtype=float)
    radii = np.asarray(radii_from_training, dtype=float)
    if len(radii) == num_control_points:
        return radii
    if len(radii) == 0:
        return np.ones(num_control_points, dtype=float)
    if len(radii) < num_control_points:
        return np.pad(radii, (0, num_control_points - len(radii)), mode="edge")
    return radii[:num_control_points]

def _worm_descriptor_rows(
    worm_geometries: Sequence[WormControlPointGeometry],
    *,
    num_control_points: int,
) -> MeasurementSparseColumnarRows:
    """Return CellProfiler-compatible per-object worm descriptor rows."""
    schema = WormControlPointMeasurementSchema(num_control_points=num_control_points)
    control_point_fields = tuple(
        schema.row_fields(np.zeros((num_control_points, 2), dtype=float))
    )
    return MeasurementSparseColumnarRows.from_rows(
        tuple(
            _worm_descriptor_row(
                geometry,
                object_number=object_number,
            )
            for object_number, geometry in enumerate(worm_geometries, start=1)
        ),
        fields=(
            FieldSpec(MeasurementRowAxisField.OBJECT_NUMBER.value, int),
            FieldSpec("worm_length", float),
            *(
                FieldSpec(f"worm_angle_{index}", float)
                for index in range(1, max(num_control_points - 2, 0) + 1)
            ),
            *(FieldSpec(field_name, float) for field_name in control_point_fields),
        ),
    )

def _worm_descriptor_row(
    geometry: WormControlPointGeometry,
    *,
    object_number: int,
) -> dict[str, float | int]:
    row: dict[str, float | int] = {
        "object_number": object_number,
        "worm_length": geometry.path_length,
    }
    for index, angle in enumerate(geometry.angles, start=1):
        row[f"worm_angle_{index}"] = float(angle)
    row.update(
        WormControlPointMeasurementSchema(
            num_control_points=len(geometry.control_coords)
        ).row_fields(geometry.control_coords)
    )
    return row



class OverlapStyle(str, Enum):
    callable_name: str

    def __new__(cls, value: str, callable_name: str) -> OverlapStyle:
        member = str.__new__(cls, value)
        member._value_ = value
        member.callable_name = callable_name
        return member

    WITH_OVERLAP = ("with_overlap", "untangle_worms_with_overlap")
    WITHOUT_OVERLAP = ("without_overlap", "untangle_worms")
    BOTH = ("both", "untangle_worms_both")

    def select(
        self,
        *,
        overlapping: WormOutput,
        nonoverlapping: WormOutput,
    ) -> tuple[WormOutput, ...]:
        """Select ordered values from the two declared object roles."""
        if self is OverlapStyle.WITH_OVERLAP:
            return (overlapping,)
        if self is OverlapStyle.WITHOUT_OVERLAP:
            return (nonoverlapping,)
        return (overlapping, nonoverlapping)


WormOutput = TypeVar("WormOutput")


@dataclass(frozen=True, slots=True)
class UntangleWormsExecution:
    """Shared algorithm result lowered by the three public output ABIs."""

    image: RuntimeArrayData
    measurements: MeasurementSparseColumnarRows
    labels: WormLabelCandidates

    def canonical_image_output(
        self,
        *,
        overlap_style: OverlapStyle,
        retain_overlapping_outline: bool,
        retain_nonoverlapping_outline: bool,
        overlapping_outline_colormap: str,
    ) -> RuntimeArrayData | AlignedImageStack:
        selected = overlap_style.select(
            overlapping=(
                _overlapping_worm_outline(
                    self.image,
                    self.labels.overlapping,
                    overlapping_outline_colormap,
                )
                if retain_overlapping_outline
                else None
            ),
            nonoverlapping=(
                _nonoverlapping_worm_outline(
                    self.image,
                    self.labels.nonoverlapping,
                )
                if retain_nonoverlapping_outline
                else None
            ),
        )
        retained = tuple(output for output in selected if output is not None)
        return pack_aligned_image_outputs(retained) if retained else self.image


def _execute_untangle_worms(
    image: RuntimeArrayData,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
) -> UntangleWormsExecution:
    """
    Untangle overlapping worms in a binary image.

    This function takes a binary image where foreground indicates worm shapes
    and attempts to identify and separate individual worms, even when they
    overlap or cross each other.

    Args:
        min_worm_area: Minimum accepted worm area in square pixels.
        max_worm_area: Maximum accepted worm area in square pixels.
        num_control_points: Number of points sampled along each candidate worm.
        cost_threshold: Maximum model-assignment cost accepted for a candidate worm.
        min_path_length: Minimum skeleton-path length in pixels.
        max_path_length: Maximum skeleton-path length in pixels.
        overlap_weight: Cost penalty for pixels assigned to overlapping worms.
        leftover_weight: Cost penalty for foreground pixels left unassigned.
        median_worm_area: Training-set median worm area in square pixels.
        max_radius: Maximum training-model radius in pixels.
        max_skel_length: Maximum accepted skeleton length in pixels.
        mean_angles: Training-set mean angle at each interior control point.
        inv_angles_covariance_matrix: Inverse covariance matrix for the training angles.
        radii_from_training: Training-set worm radii sampled at the control points.

    Returns the complete semantic result before output-topology projection.
    """
    mean_angles_array = _coerce_mean_angles(mean_angles, num_control_points)
    inv_angles_covariance_array = _coerce_inverse_covariance(
        inv_angles_covariance_matrix, num_control_points
    )
    radii_array = _coerce_worm_radii(radii_from_training, num_control_points)
    binary = image > 0
    labels, count = label(binary, structure=eight_connectivity())
    if count == 0:
        return UntangleWormsExecution(
            image=image,
            measurements=_worm_descriptor_rows(
                [],
                num_control_points=num_control_points,
            ),
            labels=_worm_label_outputs(
                [],
                source_image=image,
                image_shape=image.shape,
                radii_from_training=radii_array,
            ),
        )
    skeleton = skeletonize_worm_mask(binary)
    eroded = binary_erosion(binary, structure=eight_connectivity())
    skeleton = skeletonize_worm_mask(skeleton & eroded)
    areas = np.bincount(labels.ravel())
    component_slices = find_objects(labels)
    all_path_coords: list[np.ndarray] = []
    for i, object_slice in enumerate(component_slices, start=1):
        if object_slice is None:
            continue
        component_area = areas[i]
        if component_area < min_worm_area:
            continue
        row_slice, column_slice = object_slice
        local_labels = labels[object_slice]
        mask = local_labels == i
        component_skeleton = skeleton[object_slice] & mask
        if not np.any(component_skeleton):
            continue
        if component_area <= max_worm_area:
            path_coords = _longest_worm_graph_path_coords(
                mask, component_skeleton, max_length=max_path_length
            )
            if len(path_coords) < 2:
                continue
            cumul_lengths = calculate_cumulative_lengths(path_coords)
            if not (
                worm_shape_cost(
                    WormControlPointGeometry.from_path_coords(
                        path_coords,
                        cumul_lengths,
                        num_control_points=num_control_points,
                    ),
                    mean_angles=mean_angles_array,
                    inv_angles_covariance_matrix=inv_angles_covariance_array,
                )
                < cost_threshold
            ):
                continue
            all_path_coords.append(
                _offset_path_coords(
                    path_coords,
                    row_offset=row_slice.start,
                    column_offset=column_slice.start,
                )
            )
        else:
            graph = build_worm_graph_from_binary(
                mask,
                component_skeleton,
                max_radius=max_radius,
                max_skel_length=max_skel_length,
            )
            paths = graph.paths_between_lengths(
                min_length=min_path_length, max_length=max_path_length
            )
            all_path_coords.extend(
                (
                    _offset_path_coords(
                        path_coords,
                        row_offset=row_slice.start,
                        column_offset=column_slice.start,
                    )
                    for path_coords in select_worm_cluster_paths(
                        graph,
                        paths,
                        max_worms=(
                            1
                            if median_worm_area is None
                            else _cluster_max_worms(
                                int(component_area),
                                median_worm_area=median_worm_area,
                            )
                        ),
                        num_control_points=num_control_points,
                        mean_angles=mean_angles_array,
                        inv_angles_covariance_matrix=inv_angles_covariance_array,
                        cost_threshold=cost_threshold,
                        overlap_weight=overlap_weight,
                        leftover_weight=leftover_weight,
                        min_path_length=min_path_length,
                        max_path_length=max_path_length,
                    )
                )
            )
    worm_geometries = tuple(
        WormControlPointGeometry.from_path_coords(
            path_coords,
            calculate_cumulative_lengths(path_coords),
            num_control_points=num_control_points,
        )
        for path_coords in all_path_coords
    )
    return UntangleWormsExecution(
        image=image,
        measurements=_worm_descriptor_rows(
            worm_geometries,
            num_control_points=num_control_points,
        ),
        labels=_worm_label_outputs(
            worm_geometries,
            source_image=image,
            image_shape=image.shape,
            radii_from_training=radii_array,
        ),
    )


def coerce_overlap_style(value: str | OverlapStyle) -> OverlapStyle:
    """Normalize CellProfiler overlap-style literals into the typed enum."""
    if isinstance(value, OverlapStyle):
        return value
    normalized = re.sub("[^a-z0-9]+", "_", str(value).strip().lower()).strip("_")
    for style in OverlapStyle:
        literals = (style.name.lower(), style.value, style.value.replace("_", ""))
        if normalized in literals:
            return style
    raise ValueError(
        f"overlap_style must be one of {', '.join((style.value for style in OverlapStyle))}; got {value!r}."
    )


def _untangle_worms_output(
    image: RuntimeArrayData,
    *,
    expected_style: OverlapStyle,
    overlap_style: OverlapStyle,
    min_worm_area: float,
    max_worm_area: float,
    num_control_points: int,
    cost_threshold: float,
    min_path_length: float,
    max_path_length: float,
    overlap_weight: float,
    leftover_weight: float,
    median_worm_area: float | None,
    max_radius: float | None,
    max_skel_length: float | None,
    mean_angles: tuple[float, ...],
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...],
    radii_from_training: tuple[float, ...],
    retain_overlapping_outline: bool,
    retain_nonoverlapping_outline: bool,
    overlapping_outline_colormap: str,
) -> tuple[
    RuntimeArrayData
    | AlignedImageStack
    | MeasurementSparseColumnarRows
    | ObjectLabelValue,
    ...,
]:
    """Execute once and lower through the statically selected public ABI."""

    resolved_style = coerce_overlap_style(overlap_style)
    if resolved_style is not expected_style:
        raise ValueError(
            f"{expected_style.callable_name} "
            f"requires overlap_style={expected_style.value!r}, got "
            f"{resolved_style.value!r}."
        )
    execution = _execute_untangle_worms(
        image,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
    )
    labels = resolved_style.select(
        overlapping=execution.labels.overlapping,
        nonoverlapping=execution.labels.nonoverlapping,
    )
    return (
        execution.canonical_image_output(
            overlap_style=resolved_style,
            retain_overlapping_outline=retain_overlapping_outline,
            retain_nonoverlapping_outline=retain_nonoverlapping_outline,
            overlapping_outline_colormap=overlapping_outline_colormap,
        ),
        execution.measurements,
        *labels,
    )


@numpy(contract=Pure2DContract)
def untangle_worms(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITHOUT_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelPayload,
]:
    """Untangle worms while excluding pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITHOUT_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_with_overlap(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.WITH_OVERLAP,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
]:
    """Untangle worms while retaining pixels shared by multiple worms."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.WITH_OVERLAP,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2])


@numpy(contract=Pure2DContract)
def untangle_worms_both(
    image: ImagePayload,
    overlap_style: OverlapStyle = OverlapStyle.BOTH,
    min_worm_area: float = 100.0,
    max_worm_area: float = 5000.0,
    num_control_points: int = 21,
    cost_threshold: float = 100.0,
    min_path_length: float = 50.0,
    max_path_length: float = 500.0,
    overlap_weight: float = 5.0,
    leftover_weight: float = 10.0,
    median_worm_area: float | None = None,
    max_radius: float | None = None,
    max_skel_length: float | None = None,
    mean_angles: tuple[float, ...] = (),
    inv_angles_covariance_matrix: tuple[tuple[float, ...], ...] = (),
    radii_from_training: tuple[float, ...] = (),
    retain_overlapping_outline: bool = False,
    retain_nonoverlapping_outline: bool = False,
    overlapping_outline_colormap: str = "viridis",
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    MeasurementSparseColumnarRows,
    ObjectLabelValue,
    ObjectLabelPayload,
]:
    """Untangle worms and return both overlapping and exclusive object sets."""

    output = _untangle_worms_output(
        image,
        expected_style=OverlapStyle.BOTH,
        overlap_style=overlap_style,
        min_worm_area=min_worm_area,
        max_worm_area=max_worm_area,
        num_control_points=num_control_points,
        cost_threshold=cost_threshold,
        min_path_length=min_path_length,
        max_path_length=max_path_length,
        overlap_weight=overlap_weight,
        leftover_weight=leftover_weight,
        median_worm_area=median_worm_area,
        max_radius=max_radius,
        max_skel_length=max_skel_length,
        mean_angles=mean_angles,
        inv_angles_covariance_matrix=inv_angles_covariance_matrix,
        radii_from_training=radii_from_training,
        retain_overlapping_outline=retain_overlapping_outline,
        retain_nonoverlapping_outline=retain_nonoverlapping_outline,
        overlapping_outline_colormap=overlapping_outline_colormap,
    )
    return (output[0], output[1], output[2], output[3])


@processing_prepare(untangle_worms, untangle_worms_with_overlap, untangle_worms_both)
def prepare_untangle_worms() -> None:
    """Compile the ordered-thinning kernel before a worm pipeline runs."""
    mask = np.zeros((16, 16), dtype=bool)
    mask[4:12, 3:13] = True
    skeletonize_worm_mask(mask)
