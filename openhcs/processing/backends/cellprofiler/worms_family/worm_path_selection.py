from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np
from arraypipe.object_labels.label_declarations import ObjectLabelRepresentation
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
)
from arraypipe.object_labels.runtime_sparse_labels import SparseIJVLabelRows

from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    calculate_cumulative_lengths,
    rebuild_worm_from_control_points_approx,
    sample_control_points,
)
from openhcs.processing.backends.cellprofiler.worms_family.worm_graph import (
    WormGraph,
    WormGraphPath,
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


@dataclass(frozen=True, slots=True, kw_only=True)
class WormClusterPathSelectionPolicy:
    """Shape and coverage policy for selecting candidate paths in a worm cluster."""

    mean_angles: np.ndarray
    inv_angles_covariance_matrix: np.ndarray
    overlap_weight: float
    leftover_weight: float
    median_worm_area: float | None
    component_area: int
    num_control_points: int
    cost_threshold: float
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
            cost = worm_shape_cost(
                WormControlPointGeometry.from_path_coords(
                    coords,
                    cumulative_lengths,
                    num_control_points=self.num_control_points,
                ),
                mean_angles=self.mean_angles,
                inv_angles_covariance_matrix=self.inv_angles_covariance_matrix,
            )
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
        selected_indexes = _select_worm_path_subset(
            costs=costs,
            path_segment_matrix=path_segment_matrix,
            segment_lengths=graph.segment_lengths,
            overlap_weight=self.overlap_weight,
            leftover_weight=self.leftover_weight,
            max_worms=(
                1
                if self.median_worm_area is None
                else _cluster_max_worms(
                    self.component_area, median_worm_area=self.median_worm_area
                )
            ),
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
