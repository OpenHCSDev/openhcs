"""Signal-supported skeleton path repair helpers for neurite outgrowth graphs."""

from __future__ import annotations

from collections import defaultdict

import numpy as np
from scipy import ndimage as ndi
from skimage.graph import MCP_Geometric
from skimage.measure import regionprops

from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    NeuriteAdmissionResult,
    _TopologyResult,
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
