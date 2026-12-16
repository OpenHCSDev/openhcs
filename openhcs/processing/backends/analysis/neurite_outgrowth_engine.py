"""CellProfiler neurite-outgrowth analysis engine execution."""

from __future__ import annotations

from dataclasses import dataclass, replace

import numpy as np
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_building import (
    SourceImageObjectLabelBuildRequest,
)
from arraypipe.payload.projected_image_output import SelectedPlaneImageOutput
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing

from openhcs.processing.backends.analysis.metaxpress_round_object_stages import (
    segment_metaxpress_round_objects,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_detection import (
    _derive_signal_cell_bodies,
    _identify_cell_bodies_cellprofiler,
    _identify_cell_body_growth_regions_cellprofiler,
    _identify_neurites_cellprofiler,
    _identify_nuclear_supported_cell_bodies_cellprofiler,
    _propagate_neurite_owner_regions,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_results import (
    NeuriteOutgrowthCellResult,
    NeuriteOutgrowthSummary,
    NeuriteOwnershipPlanes,
    NeuriteTopologyClass,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_segmentation import (
    _adopt_secondary_owned_path_segments,
    _physically_soma_rooted_owner_mask,
    _qualify_nuclear_cell_bodies,
    _relabel,
    _render_crossing_support,
    _render_topology_path_mask,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_settings import (
    CellProfilerNeuriteEngineProfileBase,
    MetaXpressCellBodySettings,
    MetaXpressNuclearSettings,
    MetaXpressOutgrowthSettings,
    NeuriteIllumination,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    _render_owned_skeleton,
    _TopologyResult,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology_primitives import (
    _expand_skeleton_ownership,
)
from skimage.measure import regionprops
from openhcs.processing.backends.analysis.neurite_outgrowth_topology_primitives import _ResolvedCrossing

from collections import defaultdict
from scipy import ndimage as ndi
from skimage.graph import MCP_Geometric
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    NeuriteAdmissionResult,
)

import heapq
from typing import Sequence
from arraypipe.source.source_voxel_spacing import (
    SourceVoxelSpacingUnit,
)

from arraypipe.measurements.runtime_spatial_graph import SpatialGraph
from arraypipe.measurements.runtime_spatial_graph_elements import (
    SpatialGraphEdge,
    SpatialGraphNode,
)
from scipy.spatial import cKDTree
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import NEURITE_MORPHOLOGY_OUTPUT

from collections import Counter
from itertools import combinations
from typing import Iterable, Mapping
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
        return _TopologyResult.empty()

    skeleton_graph = SKAN_RUNTIME.create_skeleton(skeleton, spacing=coordinate_scale)
    branch_table = SKAN_RUNTIME.summarize_skeleton(
        skeleton_graph, separator="_"
    ).reset_index(drop=True)
    path_count = skeleton_graph.n_paths
    if path_count == 0:
        return _TopologyResult.empty()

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

    soma_neighborhood = _TopologyResult.soma_neighborhood(
        cell_body_labels, outgrowth_width_px,
    )
    root_labels_by_path = soma_neighborhood.ownership_seeds(path_coordinates)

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
    process_roots = soma_neighborhood.process_roots(
        path_coordinates, transitions, path_owners,
    )
    resolved_crossings = tuple(
        _ResolvedCrossing(node, crossing_arms_by_node[node],
                          crossing_core_paths_by_node[node])
        for node in sorted(crossing_nodes)
    )
    topology = _TopologyResult.build(
        path_owners=path_owners,
        path_distances=path_distances,
        coordinate_scale=coordinate_scale,
        path_coordinates=path_coordinates,
        path_endpoint_groups=tuple(
            (int(endpoint_groups[0]), int(endpoint_groups[1]))
            for endpoint_groups in path_endpoint_groups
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


def _build_neurite_morphology_graph(
    topology: _TopologyResult,
    cell_body_labels: np.ndarray,
    *,
    coordinate_spacing: SourceVoxelSpacing,
    outgrowth_width_px: float,
) -> SpatialGraph:
    """Project owned Skan paths into deterministic soma-rooted forests."""

    coordinate_scale = coordinate_spacing.isotropic_xy_spacing
    path_lengths = topology.path_lengths
    path_euclidean_lengths = topology.path_euclidean_lengths
    paths_by_owner: dict[int, list[int]] = defaultdict(list)
    for path_index, owner in enumerate(topology.path_owners):
        if path_index in topology.crossing_core_paths:
            continue
        if owner > 0:
            paths_by_owner[int(owner)].append(path_index)

    graph_nodes: list[SpatialGraphNode] = []
    graph_edges: list[SpatialGraphEdge] = []
    next_node_id = 1
    next_edge_id = 1
    process_radius = max(
        coordinate_scale / 2.0,
        outgrowth_width_px * coordinate_scale / 2.0,
    )
    body_regions = {
        int(region.label): region for region in regionprops(cell_body_labels)
    }

    for owner in sorted(paths_by_owner):
        owner_paths = tuple(sorted(paths_by_owner[owner]))
        adjacency: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for path_index in owner_paths:
            first_group, second_group = topology.path_endpoint_groups[path_index]
            adjacency[first_group].append((path_index, second_group))
            adjacency[second_group].append((path_index, first_group))
        for incident_paths in adjacency.values():
            incident_paths.sort()

        try:
            body_region = body_regions[owner]
        except KeyError as error:
            raise ValueError(
                f"Neurite topology owner {owner} has no corresponding cell body."
            ) from error
        body_coordinates = body_region.coords
        body_centroid = body_coordinates.mean(axis=0)
        soma_coordinate = tuple(
            float(value)
            for value in body_coordinates[
                np.argmin(np.sum((body_coordinates - body_centroid) ** 2, axis=1))
            ]
        )
        body_area = float(body_region.area) * coordinate_scale**2
        soma_tree = cKDTree(body_coordinates)
        soma_radius = max(
            process_radius,
            float(np.sqrt(body_area / np.pi)),
        )
        primary_root_group = min(
            adjacency,
            key=lambda group_id: (
                sum(
                    (
                        topology.endpoint_group_coordinates[group_id][axis]
                        - soma_coordinate[axis]
                    )
                    ** 2
                    for axis in range(2)
                ),
                group_id,
            ),
        )
        remaining_groups = set(adjacency)

        while remaining_groups:
            component_seed = min(remaining_groups)
            component_groups: set[int] = set()
            component_paths: set[int] = set()
            frontier = [component_seed]
            while frontier:
                group_id = frontier.pop()
                if group_id in component_groups:
                    continue
                component_groups.add(group_id)
                for path_index, neighbor_group in adjacency[group_id]:
                    component_paths.add(path_index)
                    if neighbor_group not in component_groups:
                        frontier.append(neighbor_group)
            remaining_groups.difference_update(component_groups)

            root_group = min(
                component_groups,
                key=lambda group_id: (
                    sum(
                        (
                            topology.endpoint_group_coordinates[group_id][axis]
                            - soma_coordinate[axis]
                        )
                        ** 2
                        for axis in range(2)
                    ),
                    group_id,
                ),
            )
            is_soma_component = root_group == primary_root_group
            root_coordinate = topology.endpoint_group_coordinates[root_group]
            root_index = tuple(
                int(np.clip(round(value), 0, cell_body_labels.shape[axis] - 1))
                for axis, value in enumerate(root_coordinate)
            )
            root_inside_soma = cell_body_labels[root_index] == owner
            soma_attachment_distance = max(
                1.0,
                outgrowth_width_px / 2.0 + 0.5,
            )
            root_touches_soma = any(
                np.any(
                    soma_tree.query(
                        topology.path_coordinates[path_index],
                        distance_upper_bound=soma_attachment_distance,
                    )[0]
                    <= soma_attachment_distance
                )
                for path_index in component_paths
            )
            soma_connected = root_inside_soma or root_touches_soma
            if root_inside_soma and is_soma_component:
                root_role = "soma_root"
            elif root_touches_soma:
                root_role = "soma_attachment_root"
            else:
                root_role = "disconnected_root"
            root_node = SpatialGraphNode.from_features(
                node_id=next_node_id,
                coordinates=root_coordinate,
                radius=(
                    soma_radius if root_role == "soma_root" else process_radius
                ),
                features={
                    "label": owner,
                    "neuron_label": owner,
                    "node_role": root_role,
                },
            )
            next_node_id += 1
            graph_nodes.append(root_node)
            nodes_by_group: dict[int, SpatialGraphNode] = {root_group: root_node}
            for group_id in sorted(component_groups):
                if group_id == root_group:
                    continue
                node = SpatialGraphNode.from_features(
                    node_id=next_node_id,
                    coordinates=topology.endpoint_group_coordinates[group_id],
                    radius=process_radius,
                    features={
                        "label": owner,
                        "neuron_label": owner,
                        "node_role": "neurite",
                    },
                )
                next_node_id += 1
                graph_nodes.append(node)
                nodes_by_group[group_id] = node

            node_distances = {root_group: 0.0}
            visited_groups = {root_group}
            emitted_paths: set[int] = set()
            candidate_edges: list[tuple[float, int, int, int]] = []

            def enqueue_from(group_id: int) -> None:
                for path_index, neighbor_group in adjacency[group_id]:
                    if path_index not in component_paths:
                        continue
                    candidate_distance = node_distances[group_id] + float(
                        path_lengths[path_index]
                    )
                    heapq.heappush(
                        candidate_edges,
                        (
                            candidate_distance,
                            path_index,
                            group_id,
                            neighbor_group,
                        ),
                    )

            enqueue_from(root_group)
            while candidate_edges:
                (
                    target_distance,
                    path_index,
                    source_group,
                    target_group,
                ) = heapq.heappop(candidate_edges)
                if path_index in emitted_paths:
                    continue

                endpoint_groups = topology.path_endpoint_groups[path_index]
                coordinates = topology.path_centerline(path_index)
                if endpoint_groups != (source_group, target_group):
                    coordinates = coordinates[::-1]
                target_is_cycle_break = target_group in visited_groups
                if target_is_cycle_break:
                    target_node = SpatialGraphNode.from_features(
                        node_id=next_node_id,
                        coordinates=coordinates[-1],
                        radius=process_radius,
                        features={
                            "label": owner,
                            "neuron_label": owner,
                            "node_role": "cycle_break",
                        },
                    )
                    next_node_id += 1
                    graph_nodes.append(target_node)
                else:
                    visited_groups.add(target_group)
                    node_distances[target_group] = target_distance
                    target_node = nodes_by_group[target_group]
                branch_distance = float(path_lengths[path_index])
                euclidean_distance = float(
                    path_euclidean_lengths[path_index]
                )
                graph_edges.append(
                    SpatialGraphEdge.from_features(
                        edge_id=next_edge_id,
                        source=nodes_by_group[source_group],
                        target=target_node,
                        coordinates=coordinates,
                        features={
                            "label": owner,
                            "neuron_label": owner,
                            "coordinate_unit": coordinate_spacing.unit.value,
                            "branch_distance": branch_distance,
                            "euclidean_distance": euclidean_distance,
                            "tortuosity": (
                                max(
                                    1.0,
                                    branch_distance / euclidean_distance,
                                )
                                if euclidean_distance > 0
                                else 0.0
                            ),
                            "distance_from_soma": (
                                node_distances[source_group]
                                if soma_connected
                                else float("nan")
                            ),
                            "branch_type": int(topology.path_branch_types[path_index]),
                        },
                    )
                )
                next_edge_id += 1
                emitted_paths.add(path_index)
                if not target_is_cycle_break:
                    enqueue_from(target_group)

    graph = SpatialGraph(
        name=NEURITE_MORPHOLOGY_OUTPUT.name,
        nodes=tuple(graph_nodes),
        edges=tuple(graph_edges),
        coordinate_spacing=coordinate_spacing,
    )
    graph.require_directed_forest()
    return graph


def _build_cell_results(
    cell_body_labels: np.ndarray,
    neurite_skeleton: np.ndarray,
    owner_outgrowth: np.ndarray,
    neurite_image: np.ndarray,
    topology: _TopologyResult,
    significant_growth_threshold: float,
    coordinate_spacing: SourceVoxelSpacing,
    *,
    slice_index: int,
) -> list[NeuriteOutgrowthCellResult]:
    coordinate_scale = coordinate_spacing.isotropic_xy_spacing
    cell_count = int(cell_body_labels.max())
    body_areas = np.bincount(cell_body_labels.ravel(), minlength=cell_count + 1).astype(
        float
    )
    body_areas *= coordinate_scale**2
    outgrowth_labels = owner_outgrowth.ravel()
    outgrowth_pixel_counts = np.bincount(
        outgrowth_labels,
        minlength=cell_count + 1,
    )
    outgrowth_intensity_sums = np.bincount(
        outgrowth_labels,
        weights=np.asarray(neurite_image, dtype=float).ravel(),
        minlength=cell_count + 1,
    )
    # The label image draws a shared crossing pixel, and the outgrowth nearest
    # to it, for one owner. Every neuron whose path traverses that pixel
    # carries the signal there, so it counts for each of them.
    shared_trace_owners = topology.shared_trace_owners()
    if shared_trace_owners:
        _, nearest = ndi.distance_transform_edt(
            neurite_skeleton == 0, return_indices=True,
        )
        shared_pixels = np.array(list(shared_trace_owners))
        shared_trace = np.zeros(neurite_skeleton.shape, dtype=np.int64)
        shared_trace[tuple(shared_pixels.T)] = np.arange(1, len(shared_pixels) + 1)
        nearest_shared = np.where(owner_outgrowth > 0, shared_trace[tuple(nearest)], 0)
        for index in np.flatnonzero(nearest_shared.ravel()):
            pixel = tuple(shared_pixels[nearest_shared.flat[index] - 1])
            for owner in shared_trace_owners[pixel]:
                if owner != outgrowth_labels[index] and owner <= cell_count:
                    outgrowth_pixel_counts[owner] += 1
                    outgrowth_intensity_sums[owner] += float(neurite_image.flat[index])
    results = []
    path_lengths = topology.path_lengths
    path_euclidean_lengths = topology.path_euclidean_lengths

    for cell in range(1, cell_count + 1):
        path_indexes = np.flatnonzero(topology.path_owners == cell)
        roots = topology.root_paths_by_cell.get(cell, ())
        process_lengths = _measure_process_lengths(cell, roots, topology, path_lengths)
        total_outgrowth = float(np.sum(process_lengths))
        process_count = len(process_lengths)
        curve_length = float(np.sum(path_lengths[path_indexes]))
        euclidean_length = float(np.sum(path_euclidean_lengths[path_indexes]))
        straightness = euclidean_length / curve_length if curve_length else 0.0
        mean_intensity = (
            float(outgrowth_intensity_sums[cell] / outgrowth_pixel_counts[cell])
            if outgrowth_pixel_counts[cell]
            else 0.0
        )
        results.append(
            NeuriteOutgrowthCellResult(
                slice_index=slice_index,
                cell=cell,
                coordinate_unit=coordinate_spacing.unit,
                total_outgrowth=total_outgrowth,
                processes=process_count,
                mean_process_length=(
                    total_outgrowth / process_count if process_count else 0.0
                ),
                median_process_length=(
                    float(np.median(process_lengths)) if process_lengths else 0.0
                ),
                max_process_length=(
                    float(np.max(process_lengths)) if process_lengths else 0.0
                ),
                branches=len(topology.branch_nodes_by_cell.get(cell, ())),
                straightness=straightness,
                cell_body_area=float(body_areas[cell]),
                mean_outgrowth_intensity=mean_intensity,
                significant_growth=(total_outgrowth > significant_growth_threshold),
            )
        )
    return results

def _measure_process_lengths(
    cell: int,
    roots: Sequence[int],
    topology: _TopologyResult,
    path_lengths: np.ndarray,
) -> list[float]:
    if not roots:
        return []
    root_owner = np.full(len(path_lengths), -1, dtype=int)
    distances = np.full(len(path_lengths), np.inf, dtype=float)
    queue: list[tuple[float, int, int]] = []
    for root_number, path_index in enumerate(sorted(set(roots))):
        heapq.heappush(queue, (0.0, root_number, path_index))

    while queue:
        distance, process, path_index = heapq.heappop(queue)
        if topology.path_owners[path_index] != cell:
            continue
        if distance > distances[path_index]:
            continue
        if distance == distances[path_index] and root_owner[path_index] <= process:
            continue
        distances[path_index] = distance
        root_owner[path_index] = process
        for neighbor in topology.transitions[path_index]:
            if topology.path_owners[neighbor] != cell:
                continue
            next_distance = distance + 0.5 * (
                path_lengths[path_index] + path_lengths[neighbor]
            )
            if next_distance <= distances[neighbor]:
                heapq.heappush(queue, (next_distance, process, neighbor))

    process_lengths = np.zeros(len(set(roots)), dtype=float)
    for path_index, process in enumerate(root_owner):
        if process >= 0:
            process_lengths[process] += path_lengths[path_index]
    return [float(length) for length in process_lengths if length > 0]

def _build_summary(
    cell_results: Sequence[NeuriteOutgrowthCellResult],
    *,
    coordinate_unit: SourceVoxelSpacingUnit,
    neurite_channel_index: int,
    cell_body_channel_index: int,
    nuclear_channel_index: int,
    resolved_crossovers: int,
    mean_outgrowth_average_intensity: float,
    candidate_trace_pixels: int,
    rooted_candidate_trace_pixels: int,
    unrooted_candidate_trace_pixels: int,
    rooted_candidate_trace_yield: float,
    initial_topology_owned_trace_pixels: int,
    secondary_adopted_trace_pixels: int,
    signal_repaired_trace_pixels: int,
    crossing_core_trace_pixels: int,
    final_topology_dropped_trace_pixels: int,
    final_topology_dropped_crossing_support_trace_pixels: int,
    final_topology_dropped_unrooted_path_trace_pixels: int,
    final_topology_dropped_physically_rooted_path_trace_pixels: int,
    final_topology_dropped_physically_unrooted_path_trace_pixels: int,
    final_topology_dropped_unrepresented_trace_pixels: int,
    final_topology_added_trace_pixels: int,
    final_topology_owned_trace_pixels: int,
    branch_pruned_trace_pixels: int,
    published_owned_trace_pixels: int,
    secondary_owned_unrooted_trace_pixels: int,
    secondary_unowned_unrooted_trace_pixels: int,
    candidate_mask_pixels: int,
    rooted_candidate_mask_pixels: int,
    unrooted_residual_pixels: int,
    secondary_owned_residual_pixels: int,
    secondary_unowned_residual_pixels: int,
    secondary_owned_residual_fraction: float,
) -> NeuriteOutgrowthSummary:
    cell_count = len(cell_results)
    total_outgrowth = float(sum(row.total_outgrowth for row in cell_results))
    total_processes = int(sum(row.processes for row in cell_results))
    total_branches = int(sum(row.branches for row in cell_results))
    total_body_area = float(sum(row.cell_body_area for row in cell_results))
    significant_count = sum(row.significant_growth for row in cell_results)
    return NeuriteOutgrowthSummary(
        neurite_channel_index=neurite_channel_index,
        cell_body_channel_index=cell_body_channel_index,
        nuclear_channel_index=nuclear_channel_index,
        number_of_cells=cell_count,
        coordinate_unit=coordinate_unit,
        total_outgrowth=total_outgrowth,
        mean_outgrowth_per_cell=(
            total_outgrowth / cell_count if cell_count else 0.0
        ),
        total_processes=total_processes,
        mean_processes_per_cell=(total_processes / cell_count if cell_count else 0.0),
        total_branches=total_branches,
        mean_branches_per_cell=(total_branches / cell_count if cell_count else 0.0),
        total_cell_body_area=total_body_area,
        mean_cell_body_area=(total_body_area / cell_count if cell_count else 0.0),
        straightness=(
            float(np.mean([row.straightness for row in cell_results]))
            if cell_results
            else 0.0
        ),
        cells_significant_growth=int(significant_count),
        percent_cells_significant_growth=(
            100.0 * significant_count / cell_count if cell_count else 0.0
        ),
        mean_outgrowth_average_intensity=mean_outgrowth_average_intensity,
        resolved_crossovers=resolved_crossovers,
        candidate_trace_pixels=candidate_trace_pixels,
        rooted_candidate_trace_pixels=rooted_candidate_trace_pixels,
        unrooted_candidate_trace_pixels=unrooted_candidate_trace_pixels,
        rooted_candidate_trace_yield=rooted_candidate_trace_yield,
        initial_topology_owned_trace_pixels=initial_topology_owned_trace_pixels,
        secondary_adopted_trace_pixels=secondary_adopted_trace_pixels,
        signal_repaired_trace_pixels=signal_repaired_trace_pixels,
        crossing_core_trace_pixels=crossing_core_trace_pixels,
        final_topology_dropped_trace_pixels=final_topology_dropped_trace_pixels,
        final_topology_dropped_crossing_support_trace_pixels=(
            final_topology_dropped_crossing_support_trace_pixels
        ),
        final_topology_dropped_unrooted_path_trace_pixels=(
            final_topology_dropped_unrooted_path_trace_pixels
        ),
        final_topology_dropped_physically_rooted_path_trace_pixels=(
            final_topology_dropped_physically_rooted_path_trace_pixels
        ),
        final_topology_dropped_physically_unrooted_path_trace_pixels=(
            final_topology_dropped_physically_unrooted_path_trace_pixels
        ),
        final_topology_dropped_unrepresented_trace_pixels=(
            final_topology_dropped_unrepresented_trace_pixels
        ),
        final_topology_added_trace_pixels=final_topology_added_trace_pixels,
        final_topology_owned_trace_pixels=final_topology_owned_trace_pixels,
        branch_pruned_trace_pixels=branch_pruned_trace_pixels,
        published_owned_trace_pixels=published_owned_trace_pixels,
        secondary_owned_unrooted_trace_pixels=(secondary_owned_unrooted_trace_pixels),
        secondary_unowned_unrooted_trace_pixels=(
            secondary_unowned_unrooted_trace_pixels
        ),
        candidate_mask_pixels=candidate_mask_pixels,
        rooted_candidate_mask_pixels=rooted_candidate_mask_pixels,
        unrooted_residual_pixels=unrooted_residual_pixels,
        secondary_owned_residual_pixels=secondary_owned_residual_pixels,
        secondary_unowned_residual_pixels=secondary_unowned_residual_pixels,
        secondary_owned_residual_fraction=secondary_owned_residual_fraction,
    )


def _repair_signal_supported_skeleton(
    labels: np.ndarray,
    admission: NeuriteAdmissionResult,
    owner_regions: np.ndarray,
    cell_body_labels: np.ndarray,
    *,
    minimum_response: float,
    crossing_topology: _TopologyResult,
) -> np.ndarray:
    """Connect owned fragments only through continuous same-owner image evidence.

    Each owner starts at a point inside its cell body. A deterministic
    multi-source least-cost search may traverse that body, already accepted
    skeleton pixels, or admitted shaft pixels belonging to the owner's
    propagated region. Local intensity alone does not establish shaft support:
    the original enhancement/admission owner decides it. Resolved crossings
    retain their separately qualified shared core. Unsupported or foreign-owner
    fragments are removed instead of receiving inferred chords.
    """

    repaired = np.asarray(labels, dtype=np.int32).copy()
    response = np.asarray(admission.response, dtype=float)
    shaft_support = np.asarray(admission.mask, dtype=bool)
    regions = np.asarray(owner_regions, dtype=np.int32)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if not repaired.shape == response.shape == shaft_support.shape == regions.shape == bodies.shape:
        raise ValueError(
            "labels, admission, owner_regions, and cell_body_labels must "
            "have the same shape"
        )
    if not np.isfinite(minimum_response) or minimum_response < 0:
        raise ValueError("minimum_response must be finite and >= 0")

    soma_attachments = admission.soma_attachment_labels(bodies, minimum_response)

    connectivity = np.ones((3, 3), dtype=bool)
    owner_bounds: dict[int, list[tuple[int, int, int, int]]] = defaultdict(list)
    for owner_source in (repaired, regions, bodies):
        for owner_region in regionprops(owner_source):
            owner_bounds[int(owner_region.label)].append(owner_region.bbox)
    owners = sorted(int(region.label) for region in regionprops(repaired))
    for owner in owners:
        bounds = owner_bounds[owner]
        core_coordinates = crossing_topology.crossing_core_coordinates(owner=owner)
        if len(core_coordinates):
            low = core_coordinates.min(axis=0)
            high = core_coordinates.max(axis=0) + 1
            bounds.append((int(low[0]), int(low[1]), int(high[0]), int(high[1])))
        owner_slice = (
            slice(
                min(bound[0] for bound in bounds),
                max(bound[2] for bound in bounds),
            ),
            slice(
                min(bound[1] for bound in bounds),
                max(bound[3] for bound in bounds),
            ),
        )
        local_repaired = repaired[owner_slice].copy()
        local_response = response[owner_slice]
        local_shaft_support = shaft_support[owner_slice]
        local_regions = regions[owner_slice]
        local_bodies = bodies[owner_slice]
        body_mask = local_bodies == owner
        foreign_body = (local_bodies > 0) & ~body_mask
        # A pre-existing topology assignment cannot grant passage through a
        # different accepted soma, even before the final interior stripping.
        local_repaired[(local_repaired == owner) & foreign_body] = 0
        original_owner = (local_repaired == owner) & ~body_mask
        origin = (owner_slice[0].start, owner_slice[1].start)
        local_core = crossing_topology.crossing_core_mask(
            local_repaired.shape, origin=origin,
        )
        local_shared_core = crossing_topology.crossing_support_mask(
            labels[owner_slice], owner=owner, origin=origin,
        )
        original_core_values = local_repaired[local_shared_core].copy()
        shared_signal_support = (
            local_shared_core & (local_response >= minimum_response)
            & ((local_bodies == 0) | body_mask)
        )
        local_repaired[(local_repaired == owner) & body_mask] = 0
        if not np.any(original_owner):
            repaired[owner_slice] = local_repaired
            continue
        body_coordinates = np.argwhere(body_mask)
        if not len(body_coordinates):
            raise ValueError(
                f"Neurite topology owner {owner} has no corresponding cell body."
            )
        body_centroid = body_coordinates.mean(axis=0)
        soma_coordinate = tuple(
            int(value)
            for value in body_coordinates[
                np.argmin(np.sum((body_coordinates - body_centroid) ** 2, axis=1))
            ]
        )
        local_repaired[soma_coordinate] = owner
        # The topology has already paired this owner's logical arms. Use their
        # signal-qualified shared core temporarily, without giving the pixel a
        # permanent exclusive neuron identity or crossing foreign bodies.
        local_repaired[shared_signal_support] = owner
        occupied_by_other_owner = (local_repaired > 0) & (local_repaired != owner)
        signal_support = local_shaft_support & (local_regions == owner)
        root_support = soma_attachments[owner_slice] == owner
        allowed = (
            signal_support | original_owner | body_mask | shared_signal_support | root_support
        ) & ~occupied_by_other_owner & ~foreign_body & (
            ~local_core | shared_signal_support | original_owner | body_mask
        )

        while True:
            components, _ = ndi.label(
                local_repaired == owner,
                structure=connectivity,
            )
            root_component = int(components[soma_coordinate])
            connected = components == root_component
            targets = original_owner & ~connected
            if not np.any(targets):
                break
            path = _least_cost_supported_path(
                allowed,
                local_response,
                connected,
                targets,
                preferred=(original_owner | body_mask),
                minimum_response=minimum_response,
            )
            if path is None:
                break
            local_repaired[tuple(path.T)] = owner

        components, _ = ndi.label(
            local_repaired == owner,
            structure=connectivity,
        )
        root_component = int(components[soma_coordinate])
        local_repaired[(local_repaired == owner) & (components != root_component)] = 0
        local_repaired[local_shared_core] = original_core_values
        repaired[owner_slice] = local_repaired
    return repaired

def _least_cost_supported_path(
    allowed: np.ndarray,
    signal_response: np.ndarray,
    starts: np.ndarray,
    targets: np.ndarray,
    *,
    preferred: np.ndarray,
    minimum_response: float,
) -> np.ndarray | None:
    """Return one deterministic 8-connected path over accepted support pixels."""

    pixel_cost = np.full(allowed.shape, np.inf, dtype=float)
    if minimum_response > 0:
        supported_response = np.maximum(signal_response, minimum_response)
        pixel_cost[allowed] = 1.0 + (minimum_response / supported_response[allowed])
    else:
        pixel_cost[allowed] = 1.0
    pixel_cost[preferred & allowed] = 0.5

    start_coordinates = [
        tuple(int(value) for value in coordinate)
        for coordinate in np.argwhere(starts & allowed)
    ]
    target_coordinates = [
        tuple(int(value) for value in coordinate)
        for coordinate in np.argwhere(targets & allowed)
    ]
    if not start_coordinates or not target_coordinates:
        return None
    path_finder = MCP_Geometric(pixel_cost, fully_connected=True)
    cumulative_costs, _ = path_finder.find_costs(
        starts=start_coordinates,
        ends=target_coordinates,
        find_all_ends=False,
    )
    reachable_targets = [
        coordinate
        for coordinate in target_coordinates
        if np.isfinite(cumulative_costs[coordinate])
    ]
    if not reachable_targets:
        return None
    destination = min(
        reachable_targets,
        key=lambda coordinate: (cumulative_costs[coordinate], *coordinate),
    )
    return np.asarray(path_finder.traceback(destination), dtype=np.int32)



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
        return _TopologyResult.empty()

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
        return _TopologyResult.empty()
    return _TopologyResult.build(
        path_owners=np.concatenate(path_owners),
        path_distances=np.concatenate(path_distances),
        coordinate_scale=coordinate_scale,
        path_coordinates=path_coordinates,
        path_endpoint_groups=path_endpoint_groups,
        path_branch_types=np.concatenate(path_branch_types),
        endpoint_group_coordinates=endpoint_group_coordinates,
        transitions=transitions,
        root_paths_by_cell=root_paths_by_cell,
        branch_nodes_by_cell=branch_nodes_by_cell,
        resolved_crossings=resolved_crossings,
    )



@dataclass(frozen=True)
class CellProfilerNeuriteEngineProfile(CellProfilerNeuriteEngineProfileBase):
    """Authoritative CP settings and end-to-end neurite-outgrowth analysis engine."""

    def analyze(
        self,
        image: np.ndarray,
        *,
        neurite_channel_index: int,
        illumination: NeuriteIllumination,
        cell_body: MetaXpressCellBodySettings,
        outgrowth: MetaXpressOutgrowthSettings,
        use_nuclear_stain: bool,
        nuclear_stain: MetaXpressNuclearSettings,
        coordinate_spacing: SourceVoxelSpacing,
    ) -> tuple[object, ...]:
        """One recipe with isotropic XY metrics supplied by the callable declaration."""
        image_array = np.asarray(image)
        if image_array.ndim != 3:
            raise ValueError(
                f"Expected a 2D channel stack with shape (C, Y, X), got "
                f"shape {image_array.shape}"
            )
        if not 0 <= neurite_channel_index < image_array.shape[0]:
            raise ValueError("neurite_channel_index is outside the input stack")

        illumination = NeuriteIllumination(illumination)
        cell_body.validate()
        outgrowth.validate()
        coordinate_scale = coordinate_spacing.isotropic_xy_spacing
        if coordinate_scale is None:
            raise ValueError("coordinate_spacing requires isotropic XY spacing")

        body_channel_index = cell_body.for_cell_body_analyze(neurite_channel_index)
        if not 0 <= body_channel_index < image_array.shape[0]:
            raise ValueError("cell_body.channel_index is outside the input stack")

        nuclei_labels = np.zeros(image_array.shape[1:], dtype=np.int32)
        if use_nuclear_stain:
            nuclear_stain.validate("nuclear_stain")
            if not 0 <= nuclear_stain.channel_index < image_array.shape[0]:
                raise ValueError(
                    "nuclear_stain.channel_index is outside the input stack"
                )
            if nuclear_stain.channel_index == neurite_channel_index:
                raise ValueError(
                    "nuclear_stain.channel_index must differ from neurite_channel_index"
                )
            nuclei_labels = segment_metaxpress_round_objects(
                image_array[nuclear_stain.channel_index],
                nuclear_stain,
                coordinate_scale,
            )

        bright_objects = illumination == NeuriteIllumination.FLUORESCENCE
        nuclear_seeded_signal_body_mode = (
            use_nuclear_stain and body_channel_index == neurite_channel_index
        )
        body_detection_channel_index = (
            int(nuclear_stain.channel_index)
            if nuclear_seeded_signal_body_mode
            else body_channel_index
        )
        body_image = image_array[body_detection_channel_index]
        neurite_image = image_array[neurite_channel_index]
        if nuclear_seeded_signal_body_mode:
            signal_cell_bodies = _derive_signal_cell_bodies(
                nuclei_labels,
                neurite_image,
                cell_body,
                coordinate_scale,
                bright_objects=bright_objects,
                maximum_shaft_width_px=outgrowth.at_scale(
                    coordinate_scale
                ).maximum_width_px,
            )
            keep_signal_body = (
                np.bincount(
                    signal_cell_bodies.ravel(),
                    minlength=int(nuclei_labels.max()) + 1,
                )
                > 0
            )
            keep_signal_body[0] = False
            cell_body_labels = _relabel(signal_cell_bodies, keep_signal_body)
            cell_body_payload = SourceImageObjectLabelBuildRequest(
                image=neurite_image,
                labels=cell_body_labels,
            ).payload()
        else:
            if use_nuclear_stain:
                cell_body_payload = _identify_nuclear_supported_cell_bodies_cellprofiler(
                    body_image,
                    cell_body,
                    coordinate_scale,
                    bright_objects=bright_objects,
                    nuclei_labels=nuclei_labels,
                )
            else:
                cell_body_payload = _identify_cell_bodies_cellprofiler(
                    body_image,
                    cell_body,
                    coordinate_scale,
                    bright_objects=bright_objects,
                )
            cell_body_labels = object_label_dense_array(
                cell_body_payload,
                dtype=np.int32,
            )

        admission = _identify_neurites_cellprofiler(
            neurite_image,
            cell_body,
            outgrowth,
            coordinate_scale,
            bright_objects=bright_objects,
        )
        outgrowth_binary = admission.mask
        outgrowth_width_px = outgrowth.at_scale(coordinate_scale).maximum_width_px
        nuclear_seed_mode = use_nuclear_stain and body_detection_channel_index == int(
            nuclear_stain.channel_index
        )
        if nuclear_seed_mode and not nuclear_seeded_signal_body_mode:
            body_growth_regions = _identify_cell_body_growth_regions_cellprofiler(
                neurite_image,
                cell_body_payload,
                body_width_px=cell_body.at_scale(coordinate_scale).maximum_width_px,
                bright_objects=bright_objects,
            )
            cell_body_payload = _qualify_nuclear_cell_bodies(
                cell_body_payload,
                cell_body_labels,
                body_growth_regions,
            )
            cell_body_labels = object_label_dense_array(
                cell_body_payload,
                dtype=np.int32,
            )
        # Once bodies are accepted, every detection route propagates ownership
        # through the same admitted shaft support. A second intensity threshold
        # here can remove a continuous shaft that the detector already retained.
        secondary_owner_regions = _propagate_neurite_owner_regions(
            admission,
            cell_body_labels,
            minimum_response=outgrowth.intensity_above_local_background,
        )

        outgrowth_skeleton = admission.skeleton_for(cell_body_labels)
        topology = _analyze_topology(
            outgrowth_skeleton,
            cell_body_labels,
            coordinate_scale,
            outgrowth_width_px,
            branch_support=admission.mask,
        )
        owner_skeleton = _render_owned_skeleton(
            outgrowth_skeleton.shape,
            topology,
        )
        initial_owned_trace = owner_skeleton.copy()
        initial_topology_owned_trace_pixels = int(
            np.count_nonzero((owner_skeleton > 0) & (cell_body_labels == 0))
        )
        if nuclear_seed_mode:
            owner_skeleton = _adopt_secondary_owned_path_segments(
                topology,
                owner_skeleton,
                secondary_owner_regions,
            )
        secondary_adopted_trace_pixels = int(
            np.count_nonzero((owner_skeleton > 0) & (cell_body_labels == 0))
        )
        adopted_owned_trace = owner_skeleton.copy()
        crossing_support = _render_crossing_support(
            outgrowth_skeleton.shape,
            topology,
        )
        crossing_core_mask = topology.crossing_core_mask(outgrowth_skeleton.shape)
        crossing_span_mask = topology.crossing_span_mask(
            outgrowth_skeleton.shape, outgrowth_width_px
        )
        resolved_crossovers = topology.multi_owner_crossing_count
        owner_skeleton = _repair_signal_supported_skeleton(
            owner_skeleton,
            admission,
            secondary_owner_regions,
            cell_body_labels,
            minimum_response=outgrowth.intensity_above_local_background,
            crossing_topology=topology,
        )
        owner_skeleton = np.where(
            crossing_support > 0,
            crossing_support,
            owner_skeleton,
        ).astype(np.int32, copy=False)
        signal_repaired_trace_pixels = int(
            np.count_nonzero((owner_skeleton > 0) & (cell_body_labels == 0))
        )
        pre_topology_owner_skeleton = owner_skeleton.copy()
        pre_topology_owner_skeleton[cell_body_labels > 0] = 0
        topology = _analyze_owned_topology(
            pre_topology_owner_skeleton,
            cell_body_labels,
            coordinate_scale,
            outgrowth_width_px,
            crossing_topology=topology,
            branch_support=admission.mask,
        )
        topology = replace(
            topology,
            centerline_smoothing_sigma_px=outgrowth.centerline_smoothing_sigma_px,
        )
        topology_trace = _render_owned_skeleton(
            pre_topology_owner_skeleton.shape, topology
        )
        topology = topology.prune_short_branches(
            outgrowth.minimum_branch_length,
            minimum_soma_extension=outgrowth.minimum_soma_extension,
            cell_body_labels=cell_body_labels,
            branch_support=admission.mask,
            outgrowth_width_px=outgrowth_width_px,
        )
        neurite_skeleton = _render_owned_skeleton(
            pre_topology_owner_skeleton.shape,
            topology,
        )
        topology_path_mask = _render_topology_path_mask(
            pre_topology_owner_skeleton.shape,
            topology,
        )
        physically_soma_rooted_trace = _physically_soma_rooted_owner_mask(
            pre_topology_owner_skeleton,
            cell_body_labels,
            maximum_root_distance=_TopologyResult.soma_attachment_radius(
                outgrowth_width_px
            ),
        )
        topology_dropped_trace = (
            (pre_topology_owner_skeleton > 0)
            & (topology_trace == 0)
            & ~crossing_span_mask
        )
        topology_added_trace = (topology_trace > 0) & (
            pre_topology_owner_skeleton == 0
        )
        final_topology_owned_trace_pixels = int(np.count_nonzero(topology_trace))
        # Intentional pruning is not a failure to root an image-supported path.
        branch_pruned_trace_pixels = int(
            np.count_nonzero((topology_trace > 0) & (neurite_skeleton == 0))
        )
        owner_outgrowth = _expand_skeleton_ownership(
            neurite_skeleton,
            outgrowth_binary,
            outgrowth_width_px,
        )
        owner_outgrowth[cell_body_labels > 0] = 0
        # Secondary propagation supplies foreground evidence during detection;
        # final neuron ownership comes from the same rooted topology as its traces
        # and measurements. Publishing the earlier propagation would reassign
        # crossing arms independently of that topology.
        unified_neuron_labels = np.where(
            cell_body_labels > 0,
            cell_body_labels,
            owner_outgrowth,
        ).astype(np.int32, copy=False)

        candidate_neurite_mask = outgrowth_binary & (cell_body_labels == 0)
        candidate_trace_mask = outgrowth_skeleton & (cell_body_labels == 0)
        rooted_mask = owner_outgrowth > 0
        rooted_trace_mask = neurite_skeleton > 0
        unrooted_residual = candidate_neurite_mask & ~rooted_mask
        secondary_owned_residual = unrooted_residual & (secondary_owner_regions > 0)
        candidate_trace_pixels = int(np.count_nonzero(candidate_trace_mask))
        rooted_candidate_trace_pixels = int(
            np.count_nonzero(candidate_trace_mask & rooted_trace_mask)
        )
        secondary_owned_unrooted_trace_pixels = int(
            np.count_nonzero(
                candidate_trace_mask
                & ~rooted_trace_mask
                & (secondary_owner_regions > 0)
            )
        )
        candidate_mask_pixels = int(np.count_nonzero(candidate_neurite_mask))
        rooted_candidate_mask_pixels = int(
            np.count_nonzero(candidate_neurite_mask & rooted_mask)
        )
        unrooted_residual_pixels = int(np.count_nonzero(unrooted_residual))
        secondary_owned_residual_pixels = int(
            np.count_nonzero(secondary_owned_residual)
        )

        cell_results = _build_cell_results(
            cell_body_labels,
            neurite_skeleton,
            owner_outgrowth,
            neurite_image,
            topology,
            outgrowth.minimum_cell_growth_to_log_as_significant,
            coordinate_spacing,
            slice_index=body_channel_index,
        )
        summary = _build_summary(
            cell_results,
            coordinate_unit=coordinate_spacing.unit,
            neurite_channel_index=neurite_channel_index,
            cell_body_channel_index=body_channel_index,
            nuclear_channel_index=(
                nuclear_stain.channel_index if use_nuclear_stain else -1
            ),
            resolved_crossovers=resolved_crossovers,
            mean_outgrowth_average_intensity=(
                float(np.mean(neurite_image[owner_outgrowth > 0]))
                if np.any(owner_outgrowth > 0)
                else 0.0
            ),
            candidate_trace_pixels=candidate_trace_pixels,
            rooted_candidate_trace_pixels=rooted_candidate_trace_pixels,
            unrooted_candidate_trace_pixels=(
                candidate_trace_pixels - rooted_candidate_trace_pixels
            ),
            rooted_candidate_trace_yield=(
                rooted_candidate_trace_pixels / candidate_trace_pixels
                if candidate_trace_pixels
                else 0.0
            ),
            initial_topology_owned_trace_pixels=initial_topology_owned_trace_pixels,
            secondary_adopted_trace_pixels=secondary_adopted_trace_pixels,
            signal_repaired_trace_pixels=signal_repaired_trace_pixels,
            crossing_core_trace_pixels=int(np.count_nonzero(crossing_core_mask)),
            final_topology_dropped_trace_pixels=int(
                np.count_nonzero(topology_dropped_trace)
            ),
            final_topology_dropped_crossing_support_trace_pixels=int(
                np.count_nonzero(topology_dropped_trace & (crossing_support > 0))
            ),
            final_topology_dropped_unrooted_path_trace_pixels=int(
                np.count_nonzero(topology_dropped_trace & topology_path_mask)
            ),
            final_topology_dropped_physically_rooted_path_trace_pixels=int(
                np.count_nonzero(
                    topology_dropped_trace
                    & topology_path_mask
                    & physically_soma_rooted_trace
                )
            ),
            final_topology_dropped_physically_unrooted_path_trace_pixels=int(
                np.count_nonzero(
                    topology_dropped_trace
                    & topology_path_mask
                    & ~physically_soma_rooted_trace
                )
            ),
            final_topology_dropped_unrepresented_trace_pixels=int(
                np.count_nonzero(topology_dropped_trace & ~topology_path_mask)
            ),
            final_topology_added_trace_pixels=int(
                np.count_nonzero(topology_added_trace)
            ),
            final_topology_owned_trace_pixels=final_topology_owned_trace_pixels,
            branch_pruned_trace_pixels=branch_pruned_trace_pixels,
            published_owned_trace_pixels=int(np.count_nonzero(rooted_trace_mask)),
            secondary_owned_unrooted_trace_pixels=secondary_owned_unrooted_trace_pixels,
            secondary_unowned_unrooted_trace_pixels=(
                candidate_trace_pixels
                - rooted_candidate_trace_pixels
                - secondary_owned_unrooted_trace_pixels
            ),
            candidate_mask_pixels=candidate_mask_pixels,
            rooted_candidate_mask_pixels=rooted_candidate_mask_pixels,
            unrooted_residual_pixels=unrooted_residual_pixels,
            secondary_owned_residual_pixels=secondary_owned_residual_pixels,
            secondary_unowned_residual_pixels=(
                unrooted_residual_pixels - secondary_owned_residual_pixels
            ),
            secondary_owned_residual_fraction=(
                secondary_owned_residual_pixels / unrooted_residual_pixels
                if unrooted_residual_pixels
                else 0.0
            ),
        )

        cell_body_stack = np.zeros(image_array.shape, dtype=np.int32)
        cell_body_stack[body_channel_index] = cell_body_labels
        neurite_stack = np.zeros(image_array.shape, dtype=np.int32)
        neurite_stack[neurite_channel_index] = neurite_skeleton
        unified_neuron_stack = np.zeros(image_array.shape, dtype=np.int32)
        unified_neuron_stack[neurite_channel_index] = unified_neuron_labels
        nuclei_stack = np.zeros(image_array.shape, dtype=np.int32)
        if use_nuclear_stain:
            nuclei_stack[nuclear_stain.channel_index] = nuclei_labels
        neurite_morphology = _build_neurite_morphology_graph(
            topology,
            cell_body_labels,
            coordinate_spacing=coordinate_spacing,
            outgrowth_width_px=outgrowth_width_px,
        )
        neurite_morphology = neurite_morphology.replace_fields(
            source_plane_index=neurite_channel_index
        )
        return (
            image,
            DataclassMeasurementColumnarRows(
                (summary,),
                row_type=NeuriteOutgrowthSummary,
            ),
            DataclassMeasurementColumnarRows(
                tuple(cell_results),
                row_type=NeuriteOutgrowthCellResult,
            ),
            cell_body_stack,
            neurite_stack,
            unified_neuron_stack,
            nuclei_stack,
            SelectedPlaneImageOutput(
                outgrowth_binary.astype(np.uint8, copy=False)[None],
                (neurite_channel_index,),
            ),
            SelectedPlaneImageOutput(
                unrooted_residual.astype(np.uint8, copy=False)[None],
                (neurite_channel_index,),
            ),
            SelectedPlaneImageOutput(
                secondary_owner_regions.astype(np.int32, copy=False)[None],
                (neurite_channel_index,),
            ),
            SelectedPlaneImageOutput(
                topology_dropped_trace.astype(np.uint8, copy=False)[None],
                (neurite_channel_index,),
            ),
            SelectedPlaneImageOutput(
                topology_added_trace.astype(np.uint8, copy=False)[None],
                (neurite_channel_index,),
            ),
            *admission.planes.selected_outputs(neurite_channel_index),
            *NeuriteOwnershipPlanes(
                initial_owned_trace,
                adopted_owned_trace,
                pre_topology_owner_skeleton,
                NeuriteTopologyClass.render(topology, cell_body_labels),
            ).selected_outputs(neurite_channel_index),
            neurite_morphology,
        )


CELLPROFILER_NEURITE_ENGINE_PROFILE = CellProfilerNeuriteEngineProfile()
