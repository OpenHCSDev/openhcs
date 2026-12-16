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
from openhcs.processing.backends.analysis.neurite_outgrowth_analysis import (
    _analyze_topology,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_detection import (
    _derive_signal_cell_bodies,
    _identify_cell_bodies_cellprofiler,
    _identify_cell_body_growth_regions_cellprofiler,
    _identify_neurites_cellprofiler,
    _identify_nuclear_supported_cell_bodies_cellprofiler,
    _propagate_neurite_owner_regions,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_graph import (
    _build_neurite_morphology_graph,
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
from openhcs.processing.backends.analysis.neurite_outgrowth_skeleton_repair import (
    _repair_signal_supported_skeleton,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_summaries import (
    _build_cell_results,
    _build_summary,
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
