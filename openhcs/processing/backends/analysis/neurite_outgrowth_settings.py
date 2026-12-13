from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.payload_relations import (
    ArtifactMeasurementSubjectRelation,
    ObjectArtifactMemberSubjectRelation,
    ObjectMeasurementSubjectRelation,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.artifacts.streaming import OnDemandStreaming
from arraypipe.materialization.contracts import MaterializationSpec
from arraypipe.materialization.options import CsvOptions
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_label_domains import PresentObjectLabelIdsDomainDeclaration
from arraypipe.object_labels.runtime_object_labels import object_label_value_with_dense_labels
from arraypipe.payload.projected_image_output import SelectedPlaneImageOutput
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from scipy import ndimage as ndi
from skimage.measure import regionprops

from openhcs.processing.backends.analysis.metaxpress_round_object_stages import (
    MetaXpressPixelWidths,
    MetaXpressWavelengthSettings,
    MetaXpressWidthBoundedSettings,
    segment_metaxpress_round_objects,
)
from openhcs.processing.backends.analysis.metaxpress_utils import local_background_response
from openhcs.processing.backends.analysis.neurite_outgrowth_analysis import _analyze_topology
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import (
    NEURITE_MORPHOLOGY_OUTPUT,
    NEURITE_OBJECT_LABEL_MATERIALIZATION,
    UNIFIED_NEURONS_OUTPUT,
    NeuriteAdmissionPlanes,
    _neurite_qa_checkpoint_output,
    _raw_processing_leaf,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_graph import _build_neurite_morphology_graph
from openhcs.processing.backends.analysis.neurite_outgrowth_results import (
    NeuriteOutgrowthCellResult,
    NeuriteOutgrowthSummary,
    NeuriteOwnershipPlanes,
    NeuriteTopologyClass,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_segmentation import (
    _adopt_secondary_owned_path_segments,
    _cell_body_contract_candidates,
    _cellprofiler_adaptive_window,
    _cellprofiler_foreground_image,
    _nuclear_supported_body_candidates,
    _physically_soma_rooted_owner_mask,
    _qualify_nuclear_cell_bodies,
    _relabel,
    _render_crossing_support,
    _render_topology_path_mask,
    _seeded_candidate_components,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_skeleton_repair import _repair_signal_supported_skeleton
from openhcs.processing.backends.analysis.neurite_outgrowth_summaries import (
    _build_cell_results,
    _build_summary,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology import (
    NeuriteAdmissionResult,
    _render_owned_skeleton,
    _TopologyResult,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_topology_primitives import _expand_skeleton_ownership
from openhcs.processing.backends.analysis.neurite_owned_topology import _analyze_owned_topology
from openhcs.processing.backends.cellprofiler.enhancement.feature_enhancement import (
    EnhanceMethod,
    NeuriteMethod,
    OperationMethod,
    enhance_or_suppress_features,
)
from openhcs.processing.backends.cellprofiler.morphology_family.medial_axis import medialaxis
from openhcs.processing.backends.cellprofiler.segmentation.primary_objects_execution import identify_primary_objects
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import secondary_propagation_backend
from openhcs.processing.backends.cellprofiler.segmentation.secondary_execution import identify_secondary_objects
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import SecondaryMethod
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import CellProfilerThresholdMethod
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import CellProfilerThresholdScope
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import threshold


class NeuriteIllumination(str, Enum):
    """Documented neurite-image illumination modes."""

    FLUORESCENCE = "fluorescence"
    TRANSMISSION = "transmission"


@dataclass(frozen=True)
class CellProfilerNeuriteEngineProfile:
    """Authoritative CP settings shared by compact and modular workflows."""

    body_min_diameter_px: int = 12
    compact_body_min_diameter_px: int = 10
    body_max_diameter_px: int = 100
    adaptive_window_size_px: int = 64
    tubeness_smoothing_px: float = 1.5
    neurite_candidate_threshold_correction_factor: float = 0.85
    secondary_ownership_threshold_correction_factor: float = 0.85
    threshold_smoothing_px: float = 1.0
    secondary_regularization_factor: float = 0.05

    def body_detection_kwargs(
        self,
        *,
        adaptive_window_size: int | None = None,
        exclude_size: bool = True,
        min_diameter: int | None = None,
    ) -> dict[str, object]:
        return {
            "min_diameter": (
                self.body_min_diameter_px if min_diameter is None else min_diameter
            ),
            "max_diameter": self.body_max_diameter_px,
            "exclude_size": exclude_size,
            "exclude_border_objects": False,
            "threshold_scope": CellProfilerThresholdScope.ADAPTIVE,
            "threshold_method": CellProfilerThresholdMethod.OTSU,
            "adaptive_window_size": (
                self.adaptive_window_size_px
                if adaptive_window_size is None
                else adaptive_window_size
            ),
        }

    def compact_body_detection_kwargs(
        self,
        *,
        adaptive_window_size: int,
    ) -> dict[str, object]:
        """Candidate settings for MetaXpress predicates and CP propagation."""

        return self.body_detection_kwargs(
            adaptive_window_size=adaptive_window_size,
            exclude_size=False,
            min_diameter=self.compact_body_min_diameter_px,
        )

    def enhancement_kwargs(
        self,
        *,
        smoothing_value: float | None = None,
    ) -> dict[str, object]:
        return {
            "method": OperationMethod.ENHANCE,
            "enhance_method": EnhanceMethod.NEURITES,
            "neurite_method": NeuriteMethod.TUBENESS,
            "smoothing_value": (
                self.tubeness_smoothing_px
                if smoothing_value is None
                else smoothing_value
            ),
            "neurite_rescale": True,
        }

    def threshold_kwargs(
        self,
        *,
        window_size: int | None = None,
        smoothing: float | None = None,
        correction_factor: float | None = None,
    ) -> dict[str, object]:
        return {
            "threshold_scope": CellProfilerThresholdScope.ADAPTIVE,
            "threshold_method": CellProfilerThresholdMethod.OTSU,
            "threshold_correction_factor": (
                self.neurite_candidate_threshold_correction_factor
                if correction_factor is None
                else correction_factor
            ),
            "window_size": (
                self.adaptive_window_size_px if window_size is None else window_size
            ),
            "smoothing": (
                self.threshold_smoothing_px if smoothing is None else smoothing
            ),
        }

    def secondary_kwargs(
        self,
        *,
        adaptive_window_size: int | None = None,
    ) -> dict[str, object]:
        return {
            "method": SecondaryMethod.PROPAGATION,
            "threshold_scope": CellProfilerThresholdScope.ADAPTIVE,
            "threshold_method": CellProfilerThresholdMethod.OTSU,
            "threshold_correction_factor": (
                self.secondary_ownership_threshold_correction_factor
            ),
            "adaptive_window_size": (
                self.adaptive_window_size_px
                if adaptive_window_size is None
                else adaptive_window_size
            ),
            "regularization_factor": self.secondary_regularization_factor,
            "fill_holes": True,
            "discard_edge_objects": False,
        }

    @classmethod
    def morphology_output(cls) -> ArtifactSpec:
        """Declare the metric-compatible materialization at the recipe owner."""
        return NEURITE_MORPHOLOGY_OUTPUT

    @classmethod
    def artifact_outputs(cls) -> tuple[ArtifactSpec, ...]:
        """Derive both callable declarations from one owned output family."""
        return (
            NEURITE_SUMMARY_OUTPUT,
            NEURITE_CELLS_OUTPUT,
            CELL_BODIES_OUTPUT,
            NEURITE_LABELS_OUTPUT,
            UNIFIED_NEURONS_OUTPUT,
            NUCLEI_OUTPUT,
            NEURITE_CANDIDATE_MASK_OUTPUT,
            NEURITE_UNROOTED_RESIDUAL_OUTPUT,
            NEURITE_SECONDARY_OWNERSHIP_OUTPUT,
            NEURITE_TOPOLOGY_DROPPED_TRACE_OUTPUT,
            NEURITE_TOPOLOGY_ADDED_TRACE_OUTPUT,
            *NeuriteAdmissionPlanes.artifact_specs(),
            *NeuriteOwnershipPlanes.artifact_specs(),
            cls.morphology_output(),
        )

    def analyze(
        self,
        image,
        *,
        neurite_channel_index: int,
        illumination: NeuriteIllumination,
        cell_body: MetaXpressCellBodySettings,
        outgrowth: MetaXpressOutgrowthSettings,
        use_nuclear_stain: bool,
        nuclear_stain: MetaXpressNuclearSettings,
        coordinate_spacing: SourceVoxelSpacing,
    ) -> tuple:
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

        body_channel_index = (
            cell_body.for_cell_body_analyze(neurite_channel_index)
        )
        if not 0 <= body_channel_index < image_array.shape[0]:
            raise ValueError("cell_body.channel_index is outside the input stack")

        nuclei_labels = np.zeros(image_array.shape[1:], dtype=np.int32)
        if use_nuclear_stain:
            nuclear_stain.validate("nuclear_stain")
            if not 0 <= nuclear_stain.channel_index < image_array.shape[0]:
                raise ValueError("nuclear_stain.channel_index is outside the input stack")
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
        outgrowth_response = admission.response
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
        crossing_span_mask = topology.crossing_span_mask(outgrowth_skeleton.shape, outgrowth_width_px)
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
            topology, centerline_smoothing_sigma_px=outgrowth.centerline_smoothing_sigma_px,
        )
        topology_trace = _render_owned_skeleton(pre_topology_owner_skeleton.shape, topology)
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
            maximum_root_distance=_TopologyResult.soma_attachment_radius(outgrowth_width_px),
        )
        topology_dropped_trace = (
            (pre_topology_owner_skeleton > 0) & (topology_trace == 0) & ~crossing_span_mask
        )
        topology_added_trace = (topology_trace > 0) & (pre_topology_owner_skeleton == 0)
        final_topology_owned_trace_pixels = int(np.count_nonzero(topology_trace))
        # Intentional pruning is not a failure to root an image-supported path.
        branch_pruned_trace_pixels = int(np.count_nonzero(
            (topology_trace > 0) & (neurite_skeleton == 0)
        ))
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
                candidate_trace_mask & ~rooted_trace_mask & (secondary_owner_regions > 0)
            )
        )
        candidate_mask_pixels = int(np.count_nonzero(candidate_neurite_mask))
        rooted_candidate_mask_pixels = int(
            np.count_nonzero(candidate_neurite_mask & rooted_mask)
        )
        unrooted_residual_pixels = int(np.count_nonzero(unrooted_residual))
        secondary_owned_residual_pixels = int(np.count_nonzero(secondary_owned_residual))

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
            final_topology_added_trace_pixels=int(np.count_nonzero(topology_added_trace)),
            final_topology_owned_trace_pixels=final_topology_owned_trace_pixels,
            branch_pruned_trace_pixels=branch_pruned_trace_pixels,
            published_owned_trace_pixels=int(np.count_nonzero(rooted_trace_mask)),
            secondary_owned_unrooted_trace_pixels=(secondary_owned_unrooted_trace_pixels),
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
                initial_owned_trace, adopted_owned_trace, pre_topology_owner_skeleton,
                NeuriteTopologyClass.render(topology, cell_body_labels),
            ).selected_outputs(neurite_channel_index),
            neurite_morphology,
        )


CELLPROFILER_NEURITE_ENGINE_PROFILE = CellProfilerNeuriteEngineProfile()


@dataclass(frozen=True)
class MetaXpressCellBodySettings(MetaXpressWidthBoundedSettings):
    """MetaXpress-style body controls plus an OpenHCS engine acceptance gate."""

    approximate_max_width: float = 30.0
    """Approximate maximum short-axis width in micrometers.

    Also sets local-background and adaptive-threshold neighbourhood scales.
    Compact detection tests candidate minor-axis extent; nuclear-seeded body
    growth uses this scale to bound signal support. It is not the independent
    CellProfiler marker-smoothing or seed-separation control.
    """

    minimum_area: float = 50.0
    """Minimum admitted candidate area in square micrometers.

    Converted using pixel spacing and tested after candidate detection or body
    growth. Candidate area can differ from the visible raw body extent;
    lowering this gate cannot restore support absent before area qualification.
    """

    intensity_above_local_background: float = 100.0
    """Minimum absolute local-background response in consumed-image units.

    Compact candidates require their MEAN region response to meet this cutoff,
    alongside area and width gates. Nuclear support and signal-body growth
    also use it as a pixelwise support cutoff. It does not replace candidate
    foreground, marker or division controls.
    """

    channel_index: int | None = None
    """Optional body channel; omitted means the neurite channel."""

    minimum_inscribed_diameter_px: float = (
        CELLPROFILER_NEURITE_ENGINE_PROFILE.compact_body_min_diameter_px
    )
    """OpenHCS minimum maximum-inscribed diameter (2 * EDT radius - 1) in pixels.

    This acceptance gate is independent of calibrated area and maximum
    short-axis width. Zero disables only this lower-size gate; it does not
    change the CellProfiler candidate smoothing or declumping scale.
    """

    candidate_threshold_correction_factor: float = 1.0
    """Multiplier on the compact detector's adaptive foreground threshold.

    Values below one include dimmer soma boundaries before declumping and
    size qualification. This differs from intensity_above_local_background,
    which accepts or rejects the resulting compact object by its mean response.
    Lower values can join neighbours or include unwanted signal; inspect body
    boundaries and neurite exits together. Applies only to compact body
    detection, not the separate nuclear-seeded signal-growth route.
    """

    def validate(self) -> None:
        if (
            isinstance(self.candidate_threshold_correction_factor, (bool, np.bool_))
            or not np.isfinite(self.candidate_threshold_correction_factor)
            or self.candidate_threshold_correction_factor <= 0
        ):
            raise ValueError("cell_body.candidate_threshold_correction_factor must be > 0")
        if (
            not np.isfinite(self.minimum_inscribed_diameter_px)
            or self.minimum_inscribed_diameter_px < 0
        ):
            raise ValueError("cell_body.minimum_inscribed_diameter_px must be >= 0")
        if (
            not np.isfinite(self.approximate_max_width)
            or self.approximate_max_width <= 0
        ):
            raise ValueError("cell_body.approximate_max_width must be > 0")
        if not np.isfinite(self.minimum_area) or self.minimum_area <= 0:
            raise ValueError("cell_body.minimum_area must be > 0")
        if (
            not np.isfinite(self.intensity_above_local_background)
            or self.intensity_above_local_background < 0
        ):
            raise ValueError("cell_body.intensity_above_local_background must be >= 0")
        if self.channel_index is not None and (
            isinstance(self.channel_index, bool)
            or not isinstance(self.channel_index, (int, np.integer))
            or self.channel_index < 0
        ):
            raise ValueError("cell_body.channel_index must be a non-negative integer")

    @property
    def maximum_width_um(self) -> float:
        return self.approximate_max_width

    def at_scale(self, coordinate_scale: float) -> MetaXpressCellBodyPixelWidths:
        """Bind this cell-body declaration to one pixel coordinate scale."""
        return MetaXpressCellBodyPixelWidths(
            width_settings=self,
            pixel_coordinate_scale=coordinate_scale,
        )

    @staticmethod
    def _inscribed_disc_support(
        radius: np.ndarray, medial_support: np.ndarray,
    ) -> np.ndarray:
        """Project original medial discs without adding a new geometric rule."""
        support = np.zeros(radius.shape, dtype=bool)
        for row, column in np.argwhere(medial_support):
            disc_radius = float(radius[row, column])
            extent = int(np.ceil(disc_radius))
            row_start, row_stop = (
                max(0, row - extent), min(radius.shape[0], row + extent + 1),
            )
            column_start, column_stop = (
                max(0, column - extent), min(radius.shape[1], column + extent + 1),
            )
            rows, columns = np.ogrid[row_start:row_stop, column_start:column_stop]
            disc = (rows - row) ** 2 + (columns - column) ** 2 < disc_radius**2
            support[row_start:row_stop, column_start:column_stop] |= disc
        return support

    def separate_terminal_shafts(
        self,
        body: np.ndarray,
        nuclear_seed: np.ndarray,
        maximum_shaft_width_px: float,
    ) -> np.ndarray:
        """Separate long thin terminal arms without eroding the soma boundary.

        The outgrowth declaration supplies shaft width; the independent minimum
        inscribed-diameter acceptance gate does not classify local cytoplasm.
        Broad medial discs are soma support only in a projected support region
        connected to the nucleus. A locally wide shaft junction cannot protect
        itself merely by joining the soma through a thin shaft.
        Thin connections between protected regions and short irregular boundary
        lobes remain soma. Only terminal thin components extending farther than
        one shaft width from their sole attachment are removed.

        Original inscribed discs project that decision back to the boundary.
        Shared disc support, nuclear pixels and boundary pixels not represented
        by removed discs survive only while connected to the nuclear seed.
        No reconstruction through the original mask can regrow the removed shaft.
        """
        body = np.asarray(body, dtype=bool)
        radius = ndi.distance_transform_edt(np.pad(body, 1))[1:-1, 1:-1]
        skeleton = _raw_processing_leaf(medialaxis)(
            np.pad(body, 1).astype(np.float32, copy=False)
        )[1:-1, 1:-1] > 0
        distance_to_nucleus = ndi.distance_transform_edt(~nuclear_seed)
        broad_medial = skeleton & (
            (2.0 * radius - 1.0 > maximum_shaft_width_px)
            | (distance_to_nucleus < radius)
        )
        connectivity = np.ones((3, 3), dtype=bool)
        broad_support = body & self._inscribed_disc_support(radius, broad_medial)
        broad_regions, _ = ndi.label(broad_support, connectivity)
        nuclear_regions = np.unique(broad_regions[broad_support & nuclear_seed])
        soma_support = broad_support & np.isin(broad_regions, nuclear_regions)
        protected = skeleton & soma_support
        degrees = ndi.convolve(
            skeleton.astype(np.int32), connectivity, mode="constant", cval=0
        ) - skeleton
        thin_components, count = ndi.label(skeleton & ~protected, connectivity)
        removed_medial = np.zeros(body.shape, dtype=bool)
        for component_id in range(1, count + 1):
            component = thin_components == component_id
            if not np.any(component & (degrees <= 1)):
                continue
            attachments = ndi.binary_dilation(component, connectivity) & protected
            _, attachment_count = ndi.label(attachments, connectivity)
            if attachment_count != 1:
                continue
            distance_from_attachment = ndi.distance_transform_edt(~attachments)
            if np.max(distance_from_attachment[component]) > maximum_shaft_width_px:
                removed_medial |= component
        if not np.any(removed_medial):
            return body

        retained_support = self._inscribed_disc_support(
            radius, skeleton & ~removed_medial,
        )
        removed_support = self._inscribed_disc_support(radius, removed_medial)
        retained = body & (~removed_support | retained_support | nuclear_seed)
        components, _ = ndi.label(retained, connectivity)
        seeded_components = np.unique(components[retained & nuclear_seed])
        return retained & np.isin(components, seeded_components)

    def contract_candidates(
        self,
        labels: np.ndarray,
        response: np.ndarray,
        coordinate_scale: float,
    ) -> np.ndarray:
        """Apply this declaration's calibrated and pixel-unit soma gates."""
        scaled = self.at_scale(coordinate_scale)
        return _cell_body_contract_candidates(
            labels,
            response,
            minimum_area_px=scaled.minimum_area_px,
            minimum_inscribed_diameter_px=self.minimum_inscribed_diameter_px,
            maximum_width_px=scaled.maximum_width_px,
            intensity_threshold=self.intensity_above_local_background,
        )

    def for_cell_body_analyze(self, neurite_channel_index: int):
        """Handle cell_body presence for CellProfilerNeuriteEngineProfile.analyze."""
        return neurite_channel_index if self.channel_index is None else int(self.channel_index)

    def for_cell_body_count_neuronal_cell_bodies_metaxpress(self):
        """Handle cell_body presence for count_neuronal_cell_bodies_metaxpress."""
        return 0 if self.channel_index is None else int(self.channel_index)


@dataclass(frozen=True, slots=True)
class MetaXpressCellBodyPixelWidths(MetaXpressPixelWidths):
    """Cell-body detection settings bound to one pixel coordinate scale."""

    width_settings: MetaXpressCellBodySettings

    @property
    def minimum_area_px(self) -> float:
        """Project this declaration's minimum body area into image pixels."""
        return self.width_settings.minimum_area / self.pixel_coordinate_scale**2


@dataclass(frozen=True)
class MetaXpressOutgrowthSettings(MetaXpressWidthBoundedSettings):
    """MetaXpress-style outgrowth controls and explicit OpenHCS extensions."""

    maximum_width: float = 4.0
    """Outgrowth width scale in micrometers.

    Sets tubeness enhancement, threshold smoothing, local-background
    neighbourhood and topology scales after conversion by pixel spacing.
    It is not a Gaussian sigma or an independent hard width-only exclusion
    filter. The adaptive-threshold window also depends on cell-body width.
    """

    intensity_above_local_background: float = 50.0
    """Per-pixel local-background response cutoff in consumed-image units.

    With enhancement enabled, initial process detection requires BOTH the
    enhanced candidate mask and this local-response gate. Lowering the cutoff
    cannot admit pixels excluded by that mask. Disable enhance_neurites to use
    the local-response gate alone with separately composed preprocessing. Later
    rooting, ownership and signal-supported repair determine reported traces.
    """

    minimum_cell_growth_to_log_as_significant: float = 10.0
    """Scoring-only total outgrowth threshold in micrometers."""

    candidate_threshold_correction_factor: float = (
        CELLPROFILER_NEURITE_ENGINE_PROFILE.neurite_candidate_threshold_correction_factor
    )
    """Adaptive Otsu admission factor on the enhanced neurite response.

    Distinct from the local-background response cutoff. Lower values can
    admit weak paths as well as nuisance signal and fragments; optional
    hysteresis seeds further restrict candidate components. A denser mask
    does not establish rooted ownership or complete reported traces.
    """

    candidate_hysteresis_seed_correction_factor: float | None = None
    """Optional stricter seed threshold retaining connected dim candidates."""

    enhance_neurites: bool = True
    """Apply embedded tubeness enhancement and adaptive candidate thresholding.

    Disable when preprocessing is composed in earlier steps or callables, or
    when matched image review shows that enhancement removes supported shafts.
    The local-background cutoff, soma exclusion, rooting and ownership still
    apply. Candidate correction and hysteresis settings are inactive when
    disabled. This switch does not imply equivalence to a vendor algorithm.
    """

    minimum_branch_length: float = 0.0
    """Minimum outward branch continuation in micrometers; zero disables pruning.

    OpenHCS extension, not the MetaXpress significant-cell-growth score. At a
    junction, remove a shorter side arm if its longest outward continuation is
    shorter than this length. Preserve the longest continuation through a fork
    so removing a side arm does not truncate the remaining shaft. Exact longest
    ties are retained rather than choosing a direction arbitrarily. Accumulate
    traced length through intervening segments, never pool daughter lengths or
    borrow length by turning back through a surviving junction. Arms attached
    to cyclic/reconnecting cores must meet the cutoff on their own.
    Short standalone soma-rooted processes are also removed. Attachments that
    lead to sufficiently long growth and cyclic/reconnecting cores remain; cycles
    cannot accumulate length by repeated traversal. Measurements and exported
    traces both use the pruned topology. Short real branches can also be removed.
    """

    centerline_smoothing_sigma_px: float = 1.0
    """Subpixel centreline smoothing scale in native image pixels; zero disables.

    Gaussian smoothing along traced arc length removes pixel-grid stair steps.
    Endpoints and junctions stay fixed; displacement is bounded to half a pixel.
    The same coordinates supply graph/SWC exports and all length measurements,
    including pruning. Detection and raster support remain unchanged. This is
    a bounded geometric estimate, not recovery of unobserved subpixel biology.
    """

    minimum_soma_extension: float = 0.0
    """Required outward reach from the owning soma boundary in micrometers.

    Zero disables this OpenHCS extension. After branch-length pruning, remove
    a connected process, including loops, if it lies entirely closer than this
    distance to its own segmented cell body. Measure spatial reach, not summed
    path length: winding around a soma does not qualify as outward growth.
    Keep the whole attachment when any of its connected paths reaches this
    distance. Do not dilate the soma or clip the beginnings of real neurites.
    Loops connected to qualifying outgrowth remain; this is not a general
    cycle-breaking operation. Short real processes can also be removed.
    """

    @property
    def maximum_width_um(self) -> float:
        return self.maximum_width

    def validate(self) -> None:
        if (
            isinstance(self.minimum_soma_extension, (bool, np.bool_))
            or not np.isfinite(self.minimum_soma_extension)
            or self.minimum_soma_extension < 0
        ):
            raise ValueError("outgrowth.minimum_soma_extension must be finite and >= 0")
        if (
            isinstance(self.centerline_smoothing_sigma_px, (bool, np.bool_))
            or not np.isfinite(self.centerline_smoothing_sigma_px)
            or self.centerline_smoothing_sigma_px < 0
        ):
            raise ValueError("outgrowth.centerline_smoothing_sigma_px must be finite and >= 0")
        if (
            isinstance(self.minimum_branch_length, (bool, np.bool_))
            or not np.isfinite(self.minimum_branch_length)
            or self.minimum_branch_length < 0
        ):
            raise ValueError("outgrowth.minimum_branch_length must be finite and >= 0")
        if not np.isfinite(self.maximum_width) or self.maximum_width <= 0:
            raise ValueError("outgrowth.maximum_width must be > 0")
        if (
            not np.isfinite(self.intensity_above_local_background)
            or self.intensity_above_local_background < 0
        ):
            raise ValueError("outgrowth.intensity_above_local_background must be >= 0")
        if (
            not np.isfinite(self.minimum_cell_growth_to_log_as_significant)
            or self.minimum_cell_growth_to_log_as_significant < 0
        ):
            raise ValueError(
                "outgrowth.minimum_cell_growth_to_log_as_significant must be >= 0"
            )
        if not self.enhance_neurites:
            return
        if (
            not np.isfinite(self.candidate_threshold_correction_factor)
            or self.candidate_threshold_correction_factor <= 0
        ):
            raise ValueError(
                "outgrowth.candidate_threshold_correction_factor must be > 0"
            )
        if self.candidate_hysteresis_seed_correction_factor is not None:
            seed_factor = self.candidate_hysteresis_seed_correction_factor
            if not np.isfinite(seed_factor) or seed_factor <= 0:
                raise ValueError(
                    "outgrowth.candidate_hysteresis_seed_correction_factor must "
                    "be > 0 when set"
                )
            if seed_factor < self.candidate_threshold_correction_factor:
                raise ValueError(
                    "outgrowth.candidate_hysteresis_seed_correction_factor must "
                    "be >= outgrowth.candidate_threshold_correction_factor"
                )

    def for_settings_identify_neurites_cellprofiler(self, enhanced, cp_mask, body_width_px, image: np.ndarray, outgrowth_width_px):
        """Handle settings presence for _identify_neurites_cellprofiler."""
        if self.candidate_hysteresis_seed_correction_factor is not None:
            seed_mask_payload, _ = _raw_processing_leaf(threshold)(enhanced, **CELLPROFILER_NEURITE_ENGINE_PROFILE.threshold_kwargs(window_size=_cellprofiler_adaptive_window(body_width_px, image.shape), smoothing=max(0.0, 0.25 * outgrowth_width_px), correction_factor=self.candidate_hysteresis_seed_correction_factor))
            seed_mask = np.asarray(seed_mask_payload.data) > 0
            return _seeded_candidate_components(cp_mask, seed_mask)
        return cp_mask


@dataclass(frozen=True)
class MetaXpressNuclearSettings(MetaXpressWavelengthSettings):
    """Optional documented nuclear-stain controls."""

    channel_index: int = 1


@dataclass(frozen=True)
class PixelCellBodySettings(MetaXpressCellBodySettings):
    """Original body detection controls, with geometry explicitly in pixels."""

    approximate_max_width: float = MetaXpressCellBodySettings().approximate_max_width
    """Maximum short-axis width in pixels; also sets neighbourhood/growth scales."""

    minimum_area: float = MetaXpressCellBodySettings().minimum_area
    """Minimum admitted candidate area in square pixels, after detection/growth."""


@dataclass(frozen=True)
class PixelOutgrowthSettings(MetaXpressOutgrowthSettings):
    """Original outgrowth controls, with geometry explicitly in pixels."""

    maximum_width: float = MetaXpressOutgrowthSettings().maximum_width
    """Pixel width setting enhancement, background, smoothing and topology scales."""

    minimum_cell_growth_to_log_as_significant: float = (
        MetaXpressOutgrowthSettings().minimum_cell_growth_to_log_as_significant
    )
    """Scoring-only length in pixels; does not admit or remove detected paths."""

    minimum_branch_length: float = MetaXpressOutgrowthSettings().minimum_branch_length
    """Minimum outward branch continuation in pixels; zero disables pruning."""

    minimum_soma_extension: float = MetaXpressOutgrowthSettings().minimum_soma_extension
    """Required outward reach from the owning soma boundary in pixels; zero disables."""


@dataclass(frozen=True)
class PixelNuclearSettings(MetaXpressNuclearSettings):
    """Optional nuclear controls; inherited detection operates in source pixels."""

    approx_min_width: float = MetaXpressNuclearSettings().approx_min_width
    """Minimum nuclear-object width in pixels."""

    approx_max_width: float = MetaXpressNuclearSettings().approx_max_width
    """Maximum nuclear-object width in pixels."""


NEURITE_SUMMARY_OUTPUT = ArtifactSpec.output(
    "neurite_outgrowth_summary",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(ArtifactMeasurementSubjectRelation(),),
)


CELL_BODIES_OUTPUT = ArtifactSpec.output(
    "cell_bodies",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    viewer_streaming=OnDemandStreaming,
    relations=(
        ObjectArtifactMemberSubjectRelation(
            source=UNIFIED_NEURONS_OUTPUT.ref(),
            member_id_field="label",
        ),
    ),
)


NEURITE_CELLS_OUTPUT = ArtifactSpec.output(
    "neurite_outgrowth_cells",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(
        ObjectMeasurementSubjectRelation(
            source=UNIFIED_NEURONS_OUTPUT.ref(),
            id_field="cell",
        ),
    ),
)


NEURITE_LABELS_OUTPUT = ArtifactSpec.output(
    "neurite_outgrowth",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    viewer_streaming=OnDemandStreaming,
    relations=(
        ObjectArtifactMemberSubjectRelation(
            source=UNIFIED_NEURONS_OUTPUT.ref(),
            member_id_field="label",
        ),
    ),
)


NUCLEI_OUTPUT = ArtifactSpec.output(
    "nuclei",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    viewer_streaming=OnDemandStreaming,
)


NEURITE_CANDIDATE_MASK_OUTPUT = _neurite_qa_checkpoint_output("neurite_candidate_mask")


NEURITE_UNROOTED_RESIDUAL_OUTPUT = _neurite_qa_checkpoint_output(
    "neurite_unrooted_residual"
)


NEURITE_SECONDARY_OWNERSHIP_OUTPUT = _neurite_qa_checkpoint_output(
    "neurite_secondary_ownership"
)


NEURITE_TOPOLOGY_DROPPED_TRACE_OUTPUT = _neurite_qa_checkpoint_output(
    "neurite_topology_dropped_trace"
)


NEURITE_TOPOLOGY_ADDED_TRACE_OUTPUT = _neurite_qa_checkpoint_output(
    "neurite_topology_added_trace"
)


def _detect_cell_body_candidates_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
):
    """Detect CP IPO candidates and apply the MetaXpress-owned body predicates."""

    maximum_width_px = settings.at_scale(coordinate_scale).maximum_width_px
    _, _, detected_payload, *_ = _raw_processing_leaf(identify_primary_objects)(
        _cellprofiler_foreground_image(image, bright_objects=bright_objects),
        **CELLPROFILER_NEURITE_ENGINE_PROFILE.compact_body_detection_kwargs(
            adaptive_window_size=_cellprofiler_adaptive_window(
                maximum_width_px,
                image.shape,
            ),
        ),
        threshold_correction_factor=settings.candidate_threshold_correction_factor,
    )
    detected_labels = object_label_dense_array(detected_payload, dtype=np.int32)
    response = local_background_response(
        image,
        object_width_px=maximum_width_px,
        bright_objects=bright_objects,
    )
    contract_candidates = settings.contract_candidates(
        detected_labels,
        response,
        coordinate_scale,
    )
    return detected_payload, detected_labels, response, contract_candidates, maximum_width_px


def _finalize_cell_body_labels(
    detected_payload,
    detected_labels: np.ndarray,
    keep_mask: np.ndarray,
):
    filtered_labels = _relabel(detected_labels, keep_mask)
    return object_label_value_with_dense_labels(
        detected_payload,
        filtered_labels,
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
    )


def _identify_cell_bodies_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
):
    """Detect with CP IPO, then apply the MetaXpress-owned body predicates."""

    detected_payload, detected_labels, _response, contract_candidates, _max_w = (
        _detect_cell_body_candidates_cellprofiler(
            image,
            settings,
            coordinate_scale,
            bright_objects=bright_objects,
        )
    )
    return _finalize_cell_body_labels(
        detected_payload,
        detected_labels,
        contract_candidates.copy(),
    )


def _identify_nuclear_supported_cell_bodies_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
    nuclei_labels: np.ndarray,
):
    """Detect CP IPO body candidates and retain those supported by nuclear seeds."""

    detected_payload, detected_labels, response, contract_candidates, maximum_width_px = (
        _detect_cell_body_candidates_cellprofiler(
            image,
            settings,
            coordinate_scale,
            bright_objects=bright_objects,
        )
    )
    candidate_labels = np.where(
        contract_candidates[detected_labels],
        detected_labels,
        0,
    )
    nuclear_supported = _nuclear_supported_body_candidates(
        candidate_labels,
        response,
        nuclei_labels,
        maximum_width_px=maximum_width_px,
        intensity_threshold=settings.intensity_above_local_background,
    )
    keep = contract_candidates.copy()
    for label in np.flatnonzero(contract_candidates):
        keep[label] = label < nuclear_supported.size and nuclear_supported[label]
    return _finalize_cell_body_labels(detected_payload, detected_labels, keep)


def _identify_neurites_cellprofiler(
    image: np.ndarray,
    cell_body: MetaXpressCellBodySettings,
    settings: MetaXpressOutgrowthSettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
) -> NeuriteAdmissionResult:
    """Retain the original consumed evidence alongside detection results."""

    outgrowth_width_px = settings.at_scale(coordinate_scale).maximum_width_px
    body_width_px = cell_body.at_scale(coordinate_scale).maximum_width_px
    response = local_background_response(
        image,
        object_width_px=outgrowth_width_px,
        bright_objects=bright_objects,
    )
    local_support = response >= settings.intensity_above_local_background
    soma_attachment_response = local_background_response(
        image, object_width_px=body_width_px, bright_objects=bright_objects,
    )
    if not settings.enhance_neurites:
        return NeuriteAdmissionResult(
            local_support,
            NeuriteAdmissionPlanes(
                np.full(image.shape, np.nan, dtype=float),
                local_support, local_support, response, local_support,
                soma_attachment_response,
            ),
            outgrowth_width_px,
        )
    cp_image = _cellprofiler_foreground_image(
        image,
        bright_objects=bright_objects,
    )
    enhanced = _raw_processing_leaf(enhance_or_suppress_features)(
        cp_image,
        **CELLPROFILER_NEURITE_ENGINE_PROFILE.enhancement_kwargs(
            smoothing_value=max(0.5, 0.375 * outgrowth_width_px),
        ),
    )
    cp_mask_payload, _ = _raw_processing_leaf(threshold)(
        enhanced,
        **CELLPROFILER_NEURITE_ENGINE_PROFILE.threshold_kwargs(
            window_size=_cellprofiler_adaptive_window(body_width_px, image.shape),
            smoothing=max(0.0, 0.25 * outgrowth_width_px),
            correction_factor=settings.candidate_threshold_correction_factor,
        ),
    )
    cp_mask = np.asarray(cp_mask_payload.data) > 0
    threshold_support = cp_mask
    cp_mask = settings.for_settings_identify_neurites_cellprofiler(enhanced, cp_mask, body_width_px, image, outgrowth_width_px)
    outgrowth_mask = cp_mask & local_support
    return NeuriteAdmissionResult(
        outgrowth_mask,
        NeuriteAdmissionPlanes(
            np.asarray(enhanced), threshold_support, cp_mask,
            response, local_support, soma_attachment_response,
        ),
        outgrowth_width_px,
    )


def _identify_cell_body_growth_regions_cellprofiler(
    image: np.ndarray,
    cell_body_payload,
    *,
    body_width_px: float,
    bright_objects: bool,
) -> np.ndarray:
    """Return cytoplasmic growth used to qualify nuclear cell-body candidates.

    This body eligibility test does not define neurite repair support.
    """

    *_, unified_payload = _raw_processing_leaf(identify_secondary_objects)(
        _cellprofiler_foreground_image(image, bright_objects=bright_objects),
        primary_labels=cell_body_payload,
        **CELLPROFILER_NEURITE_ENGINE_PROFILE.secondary_kwargs(
            adaptive_window_size=_cellprofiler_adaptive_window(
                body_width_px,
                image.shape,
            ),
        ),
    )
    return object_label_dense_array(unified_payload, dtype=np.int32)


def _propagate_neurite_owner_regions(
    admission: NeuriteAdmissionResult,
    cell_body_labels: np.ndarray,
    *,
    minimum_response: float,
) -> np.ndarray:
    """Propagate provisional soma identities through admitted shaft/root support.

    Local response alone admits background corridors that repair deliberately
    excludes. A territory reached through those corridors can cut an admitted
    shaft into labels with no connection to their own soma. Use the original
    admission and its bounded soma attachment contract for propagation too;
    rooted topology remains the stronger nominal ownership evidence.
    """

    response = np.asarray(admission.response, dtype=float)
    bodies = np.asarray(cell_body_labels, dtype=np.int32)
    if not response.shape == bodies.shape == admission.mask.shape:
        raise ValueError(
            "neurite admission and cell_body_labels must have the same shape"
        )
    if not np.isfinite(minimum_response) or minimum_response < 0:
        raise ValueError("minimum_response must be finite and >= 0")
    if not np.any(bodies):
        return np.zeros_like(bodies)
    attachments = admission.soma_attachment_labels(bodies, minimum_response)
    support = admission.mask | (attachments > 0) | (bodies > 0)
    return secondary_propagation_backend().propagate(
        response,
        bodies,
        support,
        CELLPROFILER_NEURITE_ENGINE_PROFILE.secondary_regularization_factor,
    )


def _derive_signal_cell_bodies(
    nuclear_seed_labels: np.ndarray,
    neurite_image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
    maximum_shaft_width_px: float,
) -> np.ndarray:
    """Fill soma signal near its nearest seed; qualify short-axis width afterward.

    A nucleus need not be central in its cytoplasm. The declared growth scale
    bounds distance from nuclear support, not distance from its centroid;
    imposing a centroid circle cuts supported soma lobes into false neurites.
    """

    seeds = np.asarray(nuclear_seed_labels, dtype=np.int32)
    if seeds.shape != neurite_image.shape:
        raise ValueError("nuclear seeds and neurite image must share a shape")
    scaled = settings.at_scale(coordinate_scale)
    maximum_width_px = scaled.maximum_width_px
    maximum_radius_px = maximum_width_px / 2.0
    minimum_area_px = scaled.minimum_area_px
    response = local_background_response(
        neurite_image,
        object_width_px=maximum_width_px,
        bright_objects=bright_objects,
    )
    body_foreground = response >= settings.intensity_above_local_background
    foreground_distance = ndi.distance_transform_edt(body_foreground)
    bodies = np.zeros(seeds.shape, dtype=np.int32)
    connectivity = np.ones((3, 3), dtype=bool)
    maximum_radius_margin = int(np.ceil(maximum_radius_px))
    for seed_region in regionprops(seeds):
        owner = int(seed_region.label)
        minimum_row, minimum_column, maximum_row, maximum_column = seed_region.bbox
        owner_slice = (
            slice(
                max(0, minimum_row - maximum_radius_margin),
                min(seeds.shape[0], maximum_row + maximum_radius_margin),
            ),
            slice(
                max(0, minimum_column - maximum_radius_margin),
                min(seeds.shape[1], maximum_column + maximum_radius_margin),
            ),
        )
        local_seeds = seeds[owner_slice]
        seed = local_seeds == owner
        seed_coordinates = np.argwhere(seed)
        seed_center = seed_coordinates.mean(axis=0)
        seed_centroid = tuple(
            int(np.clip(round(value), 0, seed.shape[axis] - 1))
            for axis, value in enumerate(seed_center)
        )
        local_foreground_width = (
            2.0 * float(foreground_distance[owner_slice][seed_centroid]) - 1.0
        )
        if local_foreground_width > maximum_width_px:
            continue
        distance_to_nearest_seed, nearest_seed_coordinates = ndi.distance_transform_edt(
            local_seeds == 0,
            return_indices=True,
        )
        nearest_seed = local_seeds[tuple(nearest_seed_coordinates)]
        local_body_foreground = body_foreground[owner_slice]
        rows, columns = np.ogrid[: seed.shape[0], : seed.shape[1]]
        distance_from_centroid_squared = (rows - seed_center[0]) ** 2 + (
            columns - seed_center[1]
        ) ** 2
        candidate = (
            (nearest_seed == owner)
            & (distance_to_nearest_seed <= maximum_radius_px)
            & local_body_foreground
        )
        components, component_count = ndi.label(candidate, structure=connectivity)
        if component_count == 0:
            continue
        overlapping_components = np.unique(components[seed])
        overlapping_components = overlapping_components[overlapping_components > 0]
        if not overlapping_components.size:
            continue
        component = min(
            (int(value) for value in overlapping_components),
            key=lambda value: (
                float(np.min(distance_from_centroid_squared[components == value])),
                value,
            ),
        )
        body = settings.separate_terminal_shafts(
            ndi.binary_fill_holes(components == component),
            seed,
            maximum_shaft_width_px,
        )
        if np.count_nonzero(body) < minimum_area_px:
            continue
        local_bodies = bodies[owner_slice]
        local_bodies[body] = owner

    # Hole filling and later seeds can change an admitted region's geometry and
    # response. Qualify the final masks through the same declared body contract
    # as compact and propagated bodies, including the independent lower-size
    # gate. Keep nuclear identities here; the caller owns dense relabelling.
    keep = settings.contract_candidates(bodies, response, coordinate_scale)
    return np.where(keep[bodies], bodies, 0).astype(np.int32, copy=False)
