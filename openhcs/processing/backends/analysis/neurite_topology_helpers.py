from __future__ import annotations

import heapq
from typing import Iterable, Mapping, Sequence

import numpy as np
from scipy import ndimage as ndi

from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult


def _remove_three_pixel_cycles(
    skeleton: np.ndarray,
    connectivity: np.ndarray,
) -> np.ndarray:
    """Remove endpoint-free three-pixel components that cannot encode a path."""

    component_labels, component_count = ndi.label(
        skeleton,
        structure=connectivity,
    )
    if component_count == 0:
        return skeleton

    component_sizes = np.bincount(component_labels.ravel())
    candidate_labels = np.flatnonzero(component_sizes == 3)
    candidate_labels = candidate_labels[candidate_labels != 0]
    if len(candidate_labels) == 0:
        return skeleton

    neighborhood = connectivity.copy()
    neighborhood[(1,) * skeleton.ndim] = False
    pixel_degrees = ndi.convolve(
        skeleton.astype(np.uint8, copy=False),
        neighborhood.astype(np.uint8, copy=False),
        mode="constant",
        cval=0,
    )
    cycle_labels = tuple(
        int(component_label)
        for component_label in candidate_labels
        if np.all(pixel_degrees[component_labels == component_label] == 2)
    )
    if not cycle_labels:
        return skeleton
    return skeleton & ~np.isin(component_labels, cycle_labels)


def _empty_topology() -> _TopologyResult:
    return _TopologyResult(
        path_owners=np.zeros(0, dtype=np.int32),
        path_distances=np.zeros(0, dtype=float),
        coordinate_scale=1.0,
        path_coordinates=(),
        path_endpoint_groups=(),
        path_branch_types=np.zeros(0, dtype=np.int32),
        endpoint_group_coordinates={},
        transitions={},
        root_paths_by_cell={},
        branch_nodes_by_cell={},
        resolved_crossings=(),
    )


def _crossing_pairs(
    incident_endpoints: Sequence[tuple[int, int]],
    path_coordinates: Sequence[np.ndarray],
    lookahead: int,
) -> (
    tuple[
        tuple[tuple[int, int], tuple[int, int]],
        tuple[tuple[int, int], tuple[int, int]],
    ]
    | None
):
    if len(incident_endpoints) != 4:
        return None

    directions = []
    for path_index, endpoint_index in incident_endpoints:
        coordinates = path_coordinates[path_index]
        if len(coordinates) < 2:
            return None
        outward = coordinates if endpoint_index == 0 else coordinates[::-1]
        far = min(2 * lookahead, len(outward) - 1)
        vector = outward[far].astype(float) - outward[max(0, far - lookahead)].astype(float)
        norm = np.linalg.norm(vector)
        if norm == 0:
            return None
        directions.append(vector / norm)

    pairings = (
        ((0, 1), (2, 3)),
        ((0, 2), (1, 3)),
        ((0, 3), (1, 2)),
    )
    scored_pairings = []
    for pairing in pairings:
        opposite_scores = tuple(
            -float(np.dot(directions[first], directions[second]))
            for first, second in pairing
        )
        scored_pairings.append((min(opposite_scores), sum(opposite_scores), pairing))

    minimum_score, _, best_pairing = max(scored_pairings)
    if minimum_score < np.cos(np.deg2rad(30.0)):
        return None
    return tuple(
        (incident_endpoints[first], incident_endpoints[second])
        for first, second in best_pairing
    )  # type: ignore[return-value]


def _junction_node_clusters(
    junction_nodes: set[int],
    path_endpoint_nodes: Sequence[tuple[int, int]],
    path_lengths: np.ndarray,
    *,
    maximum_internal_length: float,
) -> tuple[frozenset[int], ...]:
    """Group junction pixels joined within one declared neurite width."""

    neighbors: dict[int, set[int]] = {node: set() for node in junction_nodes}
    for path_index, (source, destination) in enumerate(path_endpoint_nodes):
        if (
            source == destination
            or path_lengths[path_index] > maximum_internal_length
        ):
            continue
        if source in junction_nodes and destination in junction_nodes:
            neighbors[source].add(destination)
            neighbors[destination].add(source)

    remaining = set(junction_nodes)
    clusters = []
    while remaining:
        seed = min(remaining)
        cluster = {seed}
        frontier = [seed]
        remaining.remove(seed)
        while frontier:
            current = frontier.pop()
            adjacent = neighbors[current] & remaining
            remaining.difference_update(adjacent)
            cluster.update(adjacent)
            frontier.extend(sorted(adjacent, reverse=True))
        clusters.append(frozenset(cluster))
    return tuple(clusters)


def _retain_soma_rooted_path_owners(
    path_owners: np.ndarray,
    path_distances: np.ndarray,
    transitions: Mapping[int, Iterable[int]],
    roots_by_cell: Mapping[int, Sequence[int]],
) -> None:
    """Discard assigned path labels outside their logical soma component."""

    rooted_paths: set[int] = set()
    for owner, roots in roots_by_cell.items():
        frontier = list(roots)
        while frontier:
            path_index = frontier.pop()
            if path_index in rooted_paths or path_owners[path_index] != owner:
                continue
            rooted_paths.add(path_index)
            frontier.extend(transitions[path_index])
    detached_paths = [
        path_index
        for path_index, owner in enumerate(path_owners)
        if owner > 0 and path_index not in rooted_paths
    ]
    if detached_paths:
        path_owners[detached_paths] = 0
        path_distances[detached_paths] = np.inf


def _propagate_path_owners(
    path_lengths: np.ndarray,
    transitions: Mapping[int, Iterable[int]],
    root_labels_by_path: Mapping[int, Sequence[int]],
) -> tuple[np.ndarray, np.ndarray]:
    path_owners = np.zeros(len(path_lengths), dtype=np.int32)
    distances = np.full(len(path_lengths), np.inf, dtype=float)
    queue: list[tuple[float, int, int]] = []
    for path_index, labels in root_labels_by_path.items():
        for label in labels:
            heapq.heappush(queue, (0.0, int(label), path_index))

    while queue:
        distance, owner, path_index = heapq.heappop(queue)
        if distance > distances[path_index]:
            continue
        if distance == distances[path_index] and path_owners[path_index] <= owner:
            continue
        distances[path_index] = distance
        path_owners[path_index] = owner
        for neighbor in transitions[path_index]:
            neighbor_distance = distance + 0.5 * (
                path_lengths[path_index] + path_lengths[neighbor]
            )
            if neighbor_distance <= distances[neighbor]:
                heapq.heappush(queue, (neighbor_distance, owner, neighbor))
    return path_owners, distances
