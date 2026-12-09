from __future__ import annotations

import heapq
from collections import defaultdict

import numpy as np
from scipy.spatial import cKDTree
from skimage.measure import regionprops

from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph
from openhcs.core.measurements.runtime_spatial_graph_elements import (
    SpatialGraphEdge,
    SpatialGraphNode,
)
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import NEURITE_MORPHOLOGY_OUTPUT
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult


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
