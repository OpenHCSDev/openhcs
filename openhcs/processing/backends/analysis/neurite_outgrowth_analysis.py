from __future__ import annotations

import heapq
from collections import Counter, defaultdict
from dataclasses import replace
from itertools import combinations
from typing import Iterable, Mapping, Sequence

import numpy as np
from scipy import ndimage as ndi
from skimage.measure import regionprops

from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    _ResolvedCrossing,
    _TopologyResult,
)
from openhcs.utils.skan_runtime import SKAN_RUNTIME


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


def _analyze_topology(
    skeleton: np.ndarray,
    cell_body_labels: np.ndarray,
    coordinate_scale: float,
    outgrowth_width_px: float,
    *,
    branch_support: np.ndarray,
    assigned_path_labels: np.ndarray | None = None,
) -> _TopologyResult:
    if branch_support.shape != skeleton.shape:
        raise ValueError("branch_support must have the same shape as the skeleton")
    if (
        assigned_path_labels is not None
        and assigned_path_labels.shape != skeleton.shape
    ):
        raise ValueError(
            "assigned_path_labels must have the same shape as the skeleton"
        )
    # A neurite path requires an edge, not merely a foreground pixel. Skan's
    # full-neighborhood pixel graph has no paths for isolated vertices, and its
    # constructor builds the path CSR before exposing n_paths.
    connectivity = ndi.generate_binary_structure(skeleton.ndim, skeleton.ndim)
    neighborhood = connectivity.copy()
    neighborhood[(1,) * skeleton.ndim] = False
    skeleton = np.asarray(skeleton, dtype=bool) & ndi.binary_dilation(
        skeleton, structure=neighborhood
    )
    # Three mutually adjacent pixels form an endpoint-free cycle. They carry no
    # neurite path, and Skan 0.13 cannot construct a path CSR for that graph.
    skeleton = _remove_three_pixel_cycles(skeleton, connectivity)
    if not skeleton.any():
        return _empty_topology()

    skeleton_graph = SKAN_RUNTIME.create_skeleton(skeleton, spacing=coordinate_scale)
    branch_table = SKAN_RUNTIME.summarize_skeleton(
        skeleton_graph, separator="_"
    ).reset_index(drop=True)
    path_count = skeleton_graph.n_paths
    if path_count == 0:
        return _empty_topology()

    path_coordinates = tuple(
        np.asarray(skeleton_graph.path_coordinates(path_index), dtype=int)
        for path_index in range(path_count)
    )
    path_lengths = branch_table["branch_distance"].to_numpy(dtype=float)
    node_incidence: dict[int, list[int]] = defaultdict(list)
    node_endpoints: dict[int, list[tuple[int, int]]] = defaultdict(list)
    path_endpoint_nodes: list[tuple[int, int]] = []
    for path_index, row in branch_table.iterrows():
        source = int(row["node_id_src"])
        destination = int(row["node_id_dst"])
        path_endpoint_nodes.append((source, destination))
        node_incidence[source].append(path_index)
        node_incidence[destination].append(path_index)
        node_endpoints[source].append((path_index, 0))
        node_endpoints[destination].append((path_index, 1))

    transitions: dict[int, set[int]] = {
        path_index: set() for path_index in range(path_count)
    }
    crossing_nodes: set[int] = set()
    path_endpoint_groups = [[0, 0] for _ in range(path_count)]
    endpoint_group_coordinates: dict[int, tuple[float, float]] = {}
    next_endpoint_group = 1
    lookahead = _TopologyResult.crossing_lookahead(outgrowth_width_px)
    junction_nodes = {
        node
        for node, incident_paths in node_incidence.items()
        if len(set(incident_paths)) >= 3
    }
    crossing_clusters: dict[
        int,
        tuple[
            tuple[tuple[tuple[int, int], tuple[int, int]], ...],
            tuple[tuple[int, int], ...],
        ],
    ] = {}
    crossing_cluster_nodes: set[int] = set()
    crossing_core_paths: set[int] = set()
    crossing_arms_by_node: dict[int, tuple[tuple[int, int], ...]] = {}
    crossing_core_paths_by_node: dict[int, tuple[int, ...]] = {}
    for cluster in _junction_node_clusters(
        junction_nodes,
        path_endpoint_nodes,
        path_lengths,
        maximum_internal_length=(
            max(1.0, np.sqrt(2.0) * outgrowth_width_px) * coordinate_scale
        ),
    ):
        external_endpoints = tuple(
            sorted(
                endpoint
                for node in cluster
                for endpoint in node_endpoints[node]
                if path_endpoint_nodes[endpoint[0]][1 - endpoint[1]] not in cluster
            )
        )
        crossing_pairs = _crossing_pairs(
            external_endpoints,
            path_coordinates,
            lookahead,
        )
        if crossing_pairs is None:
            continue
        internal_paths = tuple(
            sorted(
                path_index
                for path_index, (source, destination) in enumerate(path_endpoint_nodes)
                if source in cluster and destination in cluster
            )
        )
        internal_endpoints = tuple(
            (path_index, endpoint_index)
            for path_index in internal_paths
            for endpoint_index in (0, 1)
        )
        anchor = min(cluster)
        crossing_clusters[anchor] = (crossing_pairs, internal_endpoints)
        crossing_cluster_nodes.update(cluster)
        crossing_core_paths.update(internal_paths)
        crossing_arms_by_node[anchor] = external_endpoints
        crossing_core_paths_by_node[anchor] = internal_paths

    for node in sorted(node_incidence):
        if node in crossing_clusters:
            crossing_nodes.add(node)
            crossing_pairs, internal_endpoints = crossing_clusters[node]
            endpoint_groups = crossing_pairs + tuple(
                (endpoint,) for endpoint in internal_endpoints
            )
        elif node in crossing_cluster_nodes:
            continue
        else:
            endpoint_groups = (tuple(node_endpoints[node]),)

        for endpoint_group in endpoint_groups:
            group_id = next_endpoint_group
            next_endpoint_group += 1
            group_paths = sorted({path_index for path_index, _ in endpoint_group})
            for path_index, endpoint_index in endpoint_group:
                path_endpoint_groups[path_index][endpoint_index] = group_id
            endpoint_coordinates = np.asarray(
                [
                    path_coordinates[path_index][0 if endpoint_index == 0 else -1]
                    for path_index, endpoint_index in endpoint_group
                ],
                dtype=float,
            )
            coordinate = endpoint_coordinates.mean(axis=0)
            endpoint_group_coordinates[group_id] = tuple(
                float(value) for value in coordinate
            )
            for first, second in combinations(group_paths, 2):
                transitions[first].add(second)
                transitions[second].add(first)

    root_labels_by_path = _TopologyResult.soma_ownership_seeds(
        cell_body_labels, outgrowth_width_px, path_coordinates,
    )

    path_owners, path_distances = _propagate_path_owners(
        path_lengths,
        transitions,
        root_labels_by_path,
    )
    if crossing_core_paths:
        path_owners[list(crossing_core_paths)] = 0
        path_distances[list(crossing_core_paths)] = np.inf
    if assigned_path_labels is not None:
        for path_index, coordinates in enumerate(path_coordinates):
            if path_index in crossing_core_paths:
                continue
            labels = assigned_path_labels[tuple(coordinates.T)]
            labels = labels[labels > 0]
            if labels.size:
                path_owners[path_index] = Counter(
                    int(label) for label in labels
                ).most_common(1)[0][0]

    # Geometric pairing is only provisional until nominal ownership is known.
    # When same-owner arms were placed in different geometric pairs, connect
    # those arms and give their endpoints one owner-qualified node identity.
    # Two arms remain a crossover path; three or more arms are a branch for
    # that owner. This prevents an apparent crossing from silently severing a
    # soma-rooted neurite that the preceding ownership stage already proved.
    for node, (crossing_pairs, _) in crossing_clusters.items():
        endpoints_by_owner: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for endpoint in (endpoint for pair in crossing_pairs for endpoint in pair):
            owner = int(path_owners[endpoint[0]])
            if owner > 0:
                endpoints_by_owner[owner].append(endpoint)
        for owner, endpoints in endpoints_by_owner.items():
            endpoint_groups = {
                path_endpoint_groups[path_index][endpoint_index]
                for path_index, endpoint_index in endpoints
            }
            if len(endpoint_groups) <= 1:
                continue
            owner_paths = sorted({path_index for path_index, _ in endpoints})
            for first, second in combinations(owner_paths, 2):
                transitions[first].add(second)
                transitions[second].add(first)
            merged_group = min(endpoint_groups)
            for path_index, endpoint_index in endpoints:
                path_endpoint_groups[path_index][endpoint_index] = merged_group
    roots_by_cell: dict[int, list[int]] = defaultdict(list)
    for path_index, labels in root_labels_by_path.items():
        owner = int(path_owners[path_index])
        if owner > 0 and owner in labels:
            roots_by_cell[owner].append(path_index)
    _retain_soma_rooted_path_owners(
        path_owners,
        path_distances,
        transitions,
        roots_by_cell,
    )
    process_roots = _TopologyResult.soma_process_roots(
        cell_body_labels, outgrowth_width_px, path_coordinates, transitions, path_owners,
    )
    resolved_crossings = tuple(
        _ResolvedCrossing(node, crossing_arms_by_node[node],
                          crossing_core_paths_by_node[node])
        for node in sorted(crossing_nodes)
    )
    topology = _TopologyResult(
        path_owners=path_owners,
        path_distances=path_distances,
        coordinate_scale=coordinate_scale,
        path_coordinates=path_coordinates,
        path_endpoint_groups=tuple(
            tuple(endpoint_groups) for endpoint_groups in path_endpoint_groups
        ),
        path_branch_types=np.zeros(path_count, dtype=np.int32),
        endpoint_group_coordinates=endpoint_group_coordinates,
        transitions={key: tuple(sorted(value)) for key, value in transitions.items()},
        root_paths_by_cell=process_roots,
        branch_nodes_by_cell={},
        resolved_crossings=tuple(
            crossing for crossing in resolved_crossings
            if crossing.crossover_paths(path_owners)
        ),
    )
    path_branch_types, branch_nodes_by_cell = topology.classify_owned_endpoints(
        branch_support=branch_support, cell_body_labels=cell_body_labels,
        outgrowth_width_px=outgrowth_width_px, merge_radius=max(1.0, outgrowth_width_px),
    )
    return replace(topology, path_branch_types=path_branch_types, branch_nodes_by_cell=branch_nodes_by_cell)


def _analyze_owned_topology(
    owner_skeleton: np.ndarray,
    cell_body_labels: np.ndarray,
    coordinate_scale: float,
    outgrowth_width_px: float,
    *,
    crossing_topology: _TopologyResult,
    branch_support: np.ndarray,
) -> _TopologyResult:
    """Analyze each nominal owner without erasing ownership at shared borders.

    A binary union of all owned skeletons reconnects adjacent pixels belonging
    to different neurons. Assigning that union back to one owner per Skan path
    then discards valid segments by majority vote. Each owner is therefore
    analyzed within its own bounded spatial crop and the resulting topologies
    are combined only after their nominal identity has been preserved.
    """

    owned = np.asarray(owner_skeleton, dtype=np.int32)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if owned.shape != bodies.shape or owned.shape != branch_support.shape:
        raise ValueError("owner_skeleton and cell_body_labels must have the same shape")
    if not np.any(owned > 0):
        return _empty_topology()

    body_regions = {int(region.label): region for region in regionprops(bodies)}
    owned_regions = {int(region.label): region for region in regionprops(owned)}
    margin = _TopologyResult.soma_attachment_radius(outgrowth_width_px)

    path_owners: list[np.ndarray] = []
    path_distances: list[np.ndarray] = []
    path_coordinates: list[np.ndarray] = []
    path_endpoint_groups: list[tuple[int, int]] = []
    path_branch_types: list[np.ndarray] = []
    endpoint_group_coordinates: dict[int, tuple[float, float]] = {}
    transitions: dict[int, tuple[int, ...]] = {}
    root_paths_by_cell: dict[int, tuple[int, ...]] = {}
    branch_nodes_by_cell: dict[int, tuple[int, ...]] = {}
    resolved_crossings: list[_ResolvedCrossing] = []
    path_offset = 0
    endpoint_group_offset = 0
    node_offset = 0

    for owner in sorted(owned_regions):
        owned_region = owned_regions[owner]
        bounds = [owned_region.bbox]
        body_region = body_regions.get(owner)
        if body_region is not None:
            bounds.append(body_region.bbox)
        owner_slice = (
            slice(
                max(0, min(bound[0] for bound in bounds) - margin),
                min(owned.shape[0], max(bound[2] for bound in bounds) + margin),
            ),
            slice(
                max(0, min(bound[1] for bound in bounds) - margin),
                min(owned.shape[1], max(bound[3] for bound in bounds) + margin),
            ),
        )
        replaced, routes = crossing_topology.crossing_routes(
            owned, owner=owner, outgrowth_width_px=outgrowth_width_px,
            region=owner_slice,
        )
        local_bodies = bodies[owner_slice]
        local_owner_mask = ((owned[owner_slice] == owner) & ~replaced) | (
            routes & ((local_bodies == 0) | (local_bodies == owner))
        )
        local_owned = np.where(local_owner_mask, owner, 0).astype(
            np.int32,
            copy=False,
        )
        local = _analyze_topology(
            local_owned > 0,
            bodies[owner_slice],
            coordinate_scale,
            outgrowth_width_px,
            assigned_path_labels=local_owned,
            branch_support=branch_support[owner_slice],
        )
        local_path_count = len(local.path_owners)
        if local_path_count == 0:
            continue

        spatial_offset = np.array(
            [owner_slice[0].start, owner_slice[1].start],
            dtype=int,
        )
        path_owners.append(local.path_owners)
        path_distances.append(local.path_distances)
        path_coordinates.extend(
            coordinates + spatial_offset for coordinates in local.path_coordinates
        )
        path_branch_types.append(local.path_branch_types)

        local_group_ids = set(local.endpoint_group_coordinates)
        group_mapping = {
            group_id: group_id + endpoint_group_offset for group_id in local_group_ids
        }
        path_endpoint_groups.extend(
            tuple(group_mapping[group_id] for group_id in groups)
            for groups in local.path_endpoint_groups
        )
        endpoint_group_coordinates.update(
            {
                group_mapping[group_id]: tuple(
                    coordinate + spatial_offset[axis]
                    for axis, coordinate in enumerate(coordinates)
                )
                for group_id, coordinates in local.endpoint_group_coordinates.items()
            }
        )
        transitions.update(
            {
                path_index
                + path_offset: tuple(neighbor + path_offset for neighbor in neighbors)
                for path_index, neighbors in local.transitions.items()
            }
        )
        for cell, roots in local.root_paths_by_cell.items():
            root_paths_by_cell[int(cell)] = tuple(root + path_offset for root in roots)

        local_node_ids = set(local.crossing_nodes)
        branch_nodes_by_cell.update(
            {
                int(cell): tuple(group_mapping[group] for group in nodes)
                for cell, nodes in local.branch_nodes_by_cell.items()
            }
        )
        resolved_crossings.extend(
            crossing.shifted(path_offset=path_offset, node_offset=node_offset)
            for crossing in local.resolved_crossings
        )

        path_offset += local_path_count
        if local_group_ids:
            endpoint_group_offset += max(local_group_ids)
        if local_node_ids:
            node_offset += max(local_node_ids) + 1

    if not path_owners:
        return _empty_topology()
    return _TopologyResult(
        path_owners=np.concatenate(path_owners),
        path_distances=np.concatenate(path_distances),
        coordinate_scale=coordinate_scale,
        path_coordinates=tuple(path_coordinates),
        path_endpoint_groups=tuple(path_endpoint_groups),
        path_branch_types=np.concatenate(path_branch_types),
        endpoint_group_coordinates=endpoint_group_coordinates,
        transitions=transitions,
        root_paths_by_cell=root_paths_by_cell,
        branch_nodes_by_cell=branch_nodes_by_cell,
        resolved_crossings=tuple(resolved_crossings),
    )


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
