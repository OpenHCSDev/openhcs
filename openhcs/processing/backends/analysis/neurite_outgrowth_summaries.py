from __future__ import annotations

import heapq
from typing import Sequence

import numpy as np
from scipy import ndimage as ndi

from openhcs.core.source.source_voxel_spacing import (
    SourceVoxelSpacing,
    SourceVoxelSpacingUnit,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_results import (
    NeuriteOutgrowthCellResult,
    NeuriteOutgrowthSummary,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import _TopologyResult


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
