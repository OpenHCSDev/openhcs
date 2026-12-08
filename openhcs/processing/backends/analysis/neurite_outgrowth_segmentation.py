from __future__ import annotations

from typing import Sequence

import numpy as np
from scipy import ndimage as ndi
from skimage.measure import regionprops
from skimage.segmentation import expand_labels

from openhcs.core.object_labels.runtime_object_label_domains import PresentObjectLabelIdsDomainDeclaration
from openhcs.core.object_labels.runtime_object_labels import object_label_value_with_dense_labels
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult


def _cellprofiler_foreground_image(
    image: np.ndarray,
    *,
    bright_objects: bool,
) -> np.ndarray:
    """Present both illumination modes as bright foreground to CP leaves."""

    image_array = np.asarray(image)
    if bright_objects:
        return image_array
    return np.max(image_array) - image_array


def _cellprofiler_adaptive_window(
    reference_width_px: float,
    image_shape: Sequence[int],
) -> int:
    """Choose a stable CP threshold neighborhood from the declared body scale."""

    minimum_window = max(16, int(np.ceil(2.0 * reference_width_px)))
    scale_window = 1 << (minimum_window - 1).bit_length()
    maximum_window = max(1, min(int(size) for size in image_shape[:2]) // 2)
    return min(scale_window, maximum_window)


def _cell_body_contract_candidates(
    labels: np.ndarray,
    response: np.ndarray,
    *,
    minimum_area_px: float,
    minimum_inscribed_diameter_px: float,
    maximum_width_px: float,
    intensity_threshold: float,
) -> np.ndarray:
    """Return label-indexed MetaXpress soma-contract qualification."""

    keep = np.zeros(int(labels.max()) + 1, dtype=bool)
    for region in regionprops(labels):
        row_slice, column_slice = region.slice
        region_slice = (
            slice(
                max(0, row_slice.start - 1), min(labels.shape[0], row_slice.stop + 1)
            ),
            slice(
                max(0, column_slice.start - 1),
                min(labels.shape[1], column_slice.stop + 1),
            ),
        )
        region_mask = labels[region_slice] == region.label
        region_response = response[region_slice][region_mask]
        maximum_inscribed_diameter_px = (
            2.0 * float(np.max(ndi.distance_transform_edt(region_mask))) - 1.0
        )
        if (
            region.area < minimum_area_px
            or maximum_inscribed_diameter_px < minimum_inscribed_diameter_px
            or region.axis_minor_length > maximum_width_px
        ):
            continue
        if (
            region_response.size
            and float(np.mean(region_response)) >= intensity_threshold
        ):
            keep[region.label] = True
    return keep


def _nuclear_supported_body_candidates(
    detected_labels: np.ndarray,
    response: np.ndarray,
    nuclei_labels: np.ndarray,
    *,
    maximum_width_px: float,
    intensity_threshold: float,
) -> np.ndarray:
    """Map valid nuclear seeds onto contract-qualified CP body candidates."""

    supported = np.zeros(int(detected_labels.max()) + 1, dtype=bool)
    if not np.any(detected_labels):
        return supported
    distance, nearest = ndi.distance_transform_edt(
        detected_labels == 0, return_indices=True
    )
    foreground_distance = ndi.distance_transform_edt(
        response >= intensity_threshold
    )
    maximum_seed_distance = maximum_width_px / 2.0
    for nucleus in regionprops(nuclei_labels):
        centroid = tuple(
            int(np.clip(round(value), 0, detected_labels.shape[axis] - 1))
            for axis, value in enumerate(nucleus.centroid)
        )
        if distance[centroid] > maximum_seed_distance:
            continue
        foreground_radius = float(foreground_distance[centroid])
        if foreground_radius <= 0:
            continue
        local_foreground_width = 2.0 * foreground_radius - 1.0
        if local_foreground_width > maximum_width_px:
            continue
        nearest_position = tuple(indices[centroid] for indices in nearest)
        candidate = int(detected_labels[nearest_position])
        if candidate > 0:
            supported[candidate] = True
    return supported


def _seeded_candidate_components(
    candidate_mask: np.ndarray,
    seed_mask: np.ndarray,
) -> np.ndarray:
    """Retain permissive connected components containing stricter seed pixels."""

    candidates = np.asarray(candidate_mask, dtype=bool)
    seeds = np.asarray(seed_mask, dtype=bool)
    if candidates.shape != seeds.shape:
        raise ValueError("candidate_mask and seed_mask must have the same shape")
    candidate_labels, candidate_count = ndi.label(
        candidates,
        structure=np.ones((3, 3), dtype=bool),
    )
    if candidate_count == 0:
        return np.zeros(candidates.shape, dtype=bool)
    seeded_labels = np.unique(candidate_labels[seeds & candidates])
    keep = np.zeros(candidate_count + 1, dtype=bool)
    keep[seeded_labels] = True
    keep[0] = False
    return keep[candidate_labels]


def _adopt_secondary_owned_path_segments(
    topology: _TopologyResult,
    owner_skeleton: np.ndarray,
    secondary_owner_regions: np.ndarray,
) -> np.ndarray:
    """Partition unowned logical paths by secondary soma ownership.

    Raw connected components are not ownership units: a dense component can
    contain multiple branches or resolved crossing arms belonging to different
    neurons. The topology owns the first decomposition, while the propagated
    secondary labels own the finer boundary between soma territories along an
    otherwise uninterrupted path. Rooted paths retain their stronger topology
    assignment. Unowned path pixels adopt their positive secondary owner and
    are subsequently required to reconnect to that owner's soma through
    continuous signal support. Crossing cores remain temporary physical
    support and are never assigned here.
    """

    adopted = np.asarray(owner_skeleton, dtype=np.int32).copy()
    secondary = np.asarray(secondary_owner_regions, dtype=np.int32)
    if adopted.shape != secondary.shape:
        raise ValueError(
            "owner_skeleton and secondary_owner_regions must have the same shape"
        )

    for path_index, coordinates in enumerate(topology.path_coordinates):
        if path_index in topology.crossing_core_paths or not len(coordinates):
            continue
        path_owner = int(topology.path_owners[path_index])
        if path_owner > 0:
            continue
        secondary_path = secondary[tuple(coordinates.T)]
        current = adopted[tuple(coordinates.T)]
        assignable = (current == 0) & (secondary_path > 0)
        adopted[tuple(coordinates[assignable].T)] = secondary_path[assignable]
    return adopted


def _qualify_nuclear_cell_bodies(
    cell_body_payload,
    cell_body_labels: np.ndarray,
    secondary_owner_regions: np.ndarray,
):
    """Keep DAPI candidates that expand into declared neuronal cytoplasm."""

    label_count = int(cell_body_labels.max())
    body_areas = np.bincount(
        cell_body_labels.ravel(),
        minlength=label_count + 1,
    )
    secondary_areas = np.bincount(
        secondary_owner_regions.ravel(),
        minlength=label_count + 1,
    )
    keep = np.zeros(label_count + 1, dtype=bool)
    keep[1:] = secondary_areas[1:] > body_areas[1:]
    return object_label_value_with_dense_labels(
        cell_body_payload,
        _relabel(cell_body_labels, keep),
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
    )


def _relabel(labels: np.ndarray, keep: np.ndarray) -> np.ndarray:
    mapping = np.zeros(len(keep), dtype=np.int32)
    kept_labels = np.flatnonzero(keep)
    mapping[kept_labels] = np.arange(1, len(kept_labels) + 1, dtype=np.int32)
    return mapping[labels]


def _render_topology_path_mask(
    shape: tuple[int, int],
    topology: _TopologyResult,
) -> np.ndarray:
    """Render every graph path independently of its final rooted owner."""

    path_mask = np.zeros(shape, dtype=bool)
    for coordinates in topology.path_coordinates:
        path_mask[tuple(coordinates.T)] = True
    return path_mask


def _physically_soma_rooted_owner_mask(
    owner_skeleton: np.ndarray,
    cell_body_labels: np.ndarray,
    *,
    maximum_root_distance: int,
) -> np.ndarray:
    """Mark same-owner pixel components that reach their soma neighborhood."""

    owned = np.asarray(owner_skeleton, dtype=np.int32)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if owned.shape != bodies.shape:
        raise ValueError("owner_skeleton and cell_body_labels must have the same shape")
    if maximum_root_distance < 0:
        raise ValueError("maximum_root_distance must be >= 0")

    expanded_bodies = expand_labels(bodies, distance=maximum_root_distance)
    connectivity = np.ones((3, 3), dtype=bool)
    rooted = np.zeros(owned.shape, dtype=bool)
    body_regions = {int(region.label): region for region in regionprops(bodies)}
    for owner_region in regionprops(owned):
        owner = int(owner_region.label)
        bounds = [owner_region.bbox]
        body_region = body_regions.get(owner)
        if body_region is not None:
            bounds.append(body_region.bbox)
        owner_slice = (
            slice(
                max(0, min(bound[0] for bound in bounds) - maximum_root_distance),
                min(
                    owned.shape[0],
                    max(bound[2] for bound in bounds) + maximum_root_distance,
                ),
            ),
            slice(
                max(0, min(bound[1] for bound in bounds) - maximum_root_distance),
                min(
                    owned.shape[1],
                    max(bound[3] for bound in bounds) + maximum_root_distance,
                ),
            ),
        )
        local_components, _ = ndi.label(
            owned[owner_slice] == owner,
            structure=connectivity,
        )
        root_components = np.unique(
            local_components[expanded_bodies[owner_slice] == owner]
        )
        root_components = root_components[root_components > 0]
        if root_components.size:
            rooted[owner_slice] |= np.isin(local_components, root_components)
    return rooted


def _render_crossing_support(
    shape: tuple[int, int],
    topology: _TopologyResult,
) -> np.ndarray:
    """Render rooted crossover arms plus a temporary physical core."""

    support = np.zeros(shape, dtype=np.int32)
    for path_index in sorted(topology.crossing_paths):
        owner = int(topology.path_owners[path_index])
        if owner <= 0:
            continue
        coordinates = topology.path_coordinates[path_index]
        empty = support[tuple(coordinates.T)] == 0
        support[tuple(coordinates[empty].T)] = owner
    if not np.any(support) or not topology.crossing_core_paths:
        return support

    _, nearest = ndi.distance_transform_edt(
        support == 0,
        return_indices=True,
    )
    nearest_owner = support[tuple(nearest)]
    for path_index in sorted(topology.crossing_core_paths):
        coordinates = topology.path_coordinates[path_index]
        support[tuple(coordinates.T)] = nearest_owner[tuple(coordinates.T)]
    return support
