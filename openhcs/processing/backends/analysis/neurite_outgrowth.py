"""MetaXpress-style 2D neurite outgrowth analysis.

The public controls include MetaXpress-style Neurite Outgrowth settings and an
OpenHCS-exposed lower-size acceptance gate from the existing segmentation engine.
The opinionated implementation composes the existing CellProfiler-compatible
segmentation leaves and measures the final soma-rooted neurite topology.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Iterable, Tuple, get_type_hints

import numpy as np
from skimage.measure import regionprops

from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import (
    NEURITE_OBJECT_LABEL_MATERIALIZATION,
    NeuriteAdmissionPlanes,
    _raw_processing_leaf,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_results import (
    NeuriteOwnershipPlanes,
    NeuriteTopologyClass,
    NeuronalCellBodySummary,
    PixelMetricCoordinates,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_segmentation import (
    _cellprofiler_adaptive_window,
    _cellprofiler_foreground_image,
    _relabel,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_settings import (
    CELLPROFILER_NEURITE_ENGINE_PROFILE,
    NUCLEI_OUTPUT,
    CellProfilerNeuriteEngineProfile,
    MetaXpressCellBodySettings,
    MetaXpressNuclearSettings,
    MetaXpressOutgrowthSettings,
    NeuriteIllumination,
    PixelCellBodySettings,
    PixelNuclearSettings,
    PixelOutgrowthSettings,
    _identify_cell_bodies_cellprofiler,
)
from openhcs.processing.backends.cellprofiler.segmentation.primary_object_diagnostics import SelectedDiagnosticPlaneImageOutput
from openhcs.processing.backends.cellprofiler.segmentation.secondary import identify_secondary_objects

from openhcs.core.artifacts.relations import (
    ArtifactMeasurementSubjectRelation,
    ObjectMeasurementSubjectRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.streaming import OnDemandStreaming
from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.core.memory import numpy
from openhcs.core.pipeline.function_contracts import artifact_inputs, artifact_outputs
from openhcs.core.payload.projected_image_output import SelectedPlaneImageOutput
from openhcs.core.object_labels.runtime_object_label_domains import (
    PresentObjectLabelIdsDomainDeclaration,
)
from openhcs.core.object_labels.runtime_object_labels import object_label_value_with_dense_labels
from openhcs.core.measurements.runtime_spatial_graph import SpatialGraph
from openhcs.core.materialization.options import CsvOptions

from openhcs.processing.backends.analysis.count_cells_simple import segment_metaxpress_round_objects
from openhcs.processing.backends.analysis.metaxpress_utils import HiddenPixelSize, local_background_response


@dataclass(frozen=True)
class PixelCellProfilerNeuriteEngineProfile(
    PixelMetricCoordinates, CellProfilerNeuriteEngineProfile
):
    """C3 MRO composes coordinate/export policy with the unchanged CP algorithm."""


PIXEL_CELLPROFILER_NEURITE_ENGINE_PROFILE = PixelCellProfilerNeuriteEngineProfile()


@dataclass(frozen=True)
class NeuronalCellBodyResult:
    """Per-soma measurements for an independently detected neuronal body."""

    cell: int
    cell_body_area_um2: float
    mean_cell_body_intensity: float
NEURONAL_CELL_BODY_SUMMARY_OUTPUT = ArtifactSpec.output(
    "neuronal_cell_body_summary",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(ArtifactMeasurementSubjectRelation(),),
)
NEURONAL_CELL_BODIES_OUTPUT = ArtifactSpec.output(
    "neuronal_cell_bodies",
    ObjectLabelsArtifactType,
    materialization=NEURITE_OBJECT_LABEL_MATERIALIZATION,
    viewer_streaming=OnDemandStreaming,
)
NEURONAL_CELL_BODY_MEASUREMENTS_OUTPUT = ArtifactSpec.output(
    "neuronal_cell_body_measurements",
    MeasurementsArtifactType,
    materialization=MaterializationSpec(CsvOptions()),
    relations=(
        ObjectMeasurementSubjectRelation(
            source=NEURONAL_CELL_BODIES_OUTPUT.ref(),
            id_field="cell",
        ),
    ),
)


# Both callable ABIs derive diagnostic slots from the same stage declaration.
NeuriteOutgrowthRuntimeTuple = Tuple[(
    np.ndarray, DataclassMeasurementColumnarRows, DataclassMeasurementColumnarRows,
    np.ndarray, np.ndarray, np.ndarray, np.ndarray,
    SelectedPlaneImageOutput, SelectedPlaneImageOutput, SelectedPlaneImageOutput,
    SelectedPlaneImageOutput, SelectedPlaneImageOutput,
    *(SelectedDiagnosticPlaneImageOutput for _ in get_type_hints(NeuriteAdmissionPlanes)),
    *(SelectedDiagnosticPlaneImageOutput for _ in get_type_hints(NeuriteOwnershipPlanes)),
    SpatialGraph,
)]


def _as_pixels(coordinates: Iterable[np.ndarray]) -> np.ndarray:
    arrays = [np.asarray(array, dtype=int).reshape(-1, 2) for array in coordinates]
    return np.concatenate(arrays) if arrays else np.empty((0, 2), dtype=int)


class TopologyNone(NeuriteTopologyClass):
    plane_value = 0

    @staticmethod
    def pixels(topology, cell_body_labels):
        return np.empty((0, 2), dtype=int)


class TopologyPath(NeuriteTopologyClass):
    plane_value = 1

    @staticmethod
    def pixels(topology, cell_body_labels):
        return _as_pixels(topology.path_coordinates[path] for path in topology.owned_paths())


class TopologyEndpoint(NeuriteTopologyClass):
    """Free tips: an endpoint that no other path of the same owner shares."""

    plane_value = 2

    @staticmethod
    def pixels(topology, cell_body_labels):
        incidence = Counter(
            (int(topology.path_owners[path]), group)
            for path in topology.owned_paths()
            for group in topology.path_endpoint_groups[path]
        )
        return _as_pixels(
            topology.endpoint_pixels(
                (path,),
                {group for group in topology.path_endpoint_groups[path]
                 if incidence[int(topology.path_owners[path]), group] == 1},
            )
            for path in topology.owned_paths()
        )


class TopologySomaAttachment(NeuriteTopologyClass):
    """Trace pixels touching their own neuron's cell body."""

    plane_value = 3

    @staticmethod
    def pixels(topology, cell_body_labels):
        offsets = np.argwhere(np.ones((3, 3), dtype=bool)) - 1
        shape = np.asarray(cell_body_labels.shape)
        attached = []
        for path in topology.owned_paths():
            coordinates = topology.path_coordinates[path]
            neighbors = np.clip(coordinates[:, None] + offsets, 0, shape - 1)
            touches = np.any(
                cell_body_labels[neighbors[..., 0], neighbors[..., 1]]
                == topology.path_owners[path],
                axis=1,
            )
            attached.append(coordinates[touches])
        return _as_pixels(attached)


class TopologyBranchPoint(NeuriteTopologyClass):
    """The endpoints of an owner's paths at its counted branch events."""

    plane_value = 4

    @staticmethod
    def pixels(topology, cell_body_labels):
        return _as_pixels(
            topology.endpoint_pixels(
                (path for path in topology.owned_paths()
                 if topology.path_owners[path] == owner),
                set(groups),
            )
            for owner, groups in topology.branch_nodes_by_cell.items()
        )


class TopologyCrossing(NeuriteTopologyClass):
    """Pixels several neurons' paths pass through, and resolved crossing cores."""

    plane_value = 5

    @staticmethod
    def pixels(topology, cell_body_labels):
        return _as_pixels((
            np.asarray(list(topology.shared_trace_owners()), dtype=int),
            *(crossing.core_coordinates(topology.path_coordinates)
              for crossing in topology.resolved_crossings),
        ))


@numpy
@artifact_outputs(
    NEURONAL_CELL_BODY_SUMMARY_OUTPUT,
    NEURONAL_CELL_BODY_MEASUREMENTS_OUTPUT,
    NEURONAL_CELL_BODIES_OUTPUT,
    NUCLEI_OUTPUT,
)
@artifact_inputs("pixel_size")
def count_neuronal_cell_bodies_metaxpress(
    image,
    illumination: NeuriteIllumination = NeuriteIllumination.FLUORESCENCE,
    cell_body: MetaXpressCellBodySettings = MetaXpressCellBodySettings(),
    nuclear_stain: MetaXpressNuclearSettings = MetaXpressNuclearSettings(),
    pixel_size: HiddenPixelSize = HiddenPixelSize(1.0),
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    DataclassMeasurementColumnarRows,
    np.ndarray,
    np.ndarray,
]:
    """Count nuclear-supported neuronal somas without assigning axons.

    The soma channel defines neuronal cytoplasm candidates. The nuclear channel
    confirms those candidates, but does not turn every detected nucleus into a
    neuronal cell. This callable deliberately has no neurite, graph, or unified
    neuron outputs, so its cell identities cannot imply ownership of axons in a
    tissue field.

    Args:
        illumination: Interpret foreground as brighter than background for
            fluorescence or darker than background for transmission images.
        cell_body: Cell-body channel, size, area, and local-background controls
            used to propose neuronal soma candidates.
        nuclear_stain: Nuclear-stain channel and round-object controls used to
            confirm soma candidates.
    """

    image_array = np.asarray(image)
    if image_array.ndim != 3:
        raise ValueError(
            "Expected a 2D channel stack with shape (C, Y, X), got "
            f"shape {image_array.shape}"
        )

    illumination = NeuriteIllumination(illumination)
    cell_body.validate()
    nuclear_stain.validate("nuclear_stain")
    coordinate_scale = float(pixel_size)
    if not np.isfinite(coordinate_scale) or coordinate_scale <= 0:
        raise ValueError("pixel_size must be a finite value > 0")

    body_channel_index = (
        cell_body.for_cell_body_count_neuronal_cell_bodies_metaxpress()
    )
    nuclear_channel_index = int(nuclear_stain.channel_index)
    for name, channel_index in (
        ("cell_body.channel_index", body_channel_index),
        ("nuclear_stain.channel_index", nuclear_channel_index),
    ):
        if not 0 <= channel_index < image_array.shape[0]:
            raise ValueError(f"{name} is outside the input stack")
    if body_channel_index == nuclear_channel_index:
        raise ValueError(
            "cell_body.channel_index and nuclear_stain.channel_index must differ"
        )

    nuclei_labels = segment_metaxpress_round_objects(
        image_array[nuclear_channel_index],
        nuclear_stain,
        coordinate_scale,
    )
    cell_body_payload = _identify_nuclear_seeded_cell_bodies_cellprofiler(
        image_array[body_channel_index],
        cell_body,
        coordinate_scale,
        bright_objects=illumination == NeuriteIllumination.FLUORESCENCE,
        nuclei_labels=nuclei_labels,
    )
    cell_body_labels = object_label_dense_array(
        cell_body_payload,
        dtype=np.int32,
    )
    body_image = image_array[body_channel_index]
    cell_results = tuple(
        NeuronalCellBodyResult(
            cell=int(region.label),
            cell_body_area_um2=float(region.area) * coordinate_scale**2,
            mean_cell_body_intensity=float(region.mean_intensity),
        )
        for region in regionprops(cell_body_labels, intensity_image=body_image)
    )
    total_area = float(sum(result.cell_body_area_um2 for result in cell_results))
    mean_intensity = (
        float(np.mean([result.mean_cell_body_intensity for result in cell_results]))
        if cell_results
        else 0.0
    )
    summary = NeuronalCellBodySummary(
        cell_body_channel_index=body_channel_index,
        nuclear_channel_index=nuclear_channel_index,
        nuclei_detected=int(nuclei_labels.max()),
        neuronal_cell_body_count=len(cell_results),
        total_cell_body_area_um2=total_area,
        mean_cell_body_area_um2=(
            total_area / len(cell_results) if cell_results else 0.0
        ),
        mean_cell_body_intensity=mean_intensity,
    )

    cell_body_stack = np.zeros(image_array.shape, dtype=np.int32)
    cell_body_stack[body_channel_index] = cell_body_labels
    nuclei_stack = np.zeros(image_array.shape, dtype=np.int32)
    nuclei_stack[nuclear_channel_index] = nuclei_labels
    return (
        image,
        DataclassMeasurementColumnarRows(
            (summary,),
            row_type=NeuronalCellBodySummary,
        ),
        DataclassMeasurementColumnarRows(
            cell_results,
            row_type=NeuronalCellBodyResult,
        ),
        cell_body_stack,
        nuclei_stack,
    )


@numpy
@artifact_outputs(*CellProfilerNeuriteEngineProfile.artifact_outputs())
@artifact_inputs("pixel_size")
def neurite_outgrowth_metaxpress(
    image,
    neurite_channel_index: int = 0,
    illumination: NeuriteIllumination = NeuriteIllumination.FLUORESCENCE,
    cell_body: MetaXpressCellBodySettings = MetaXpressCellBodySettings(),
    outgrowth: MetaXpressOutgrowthSettings = MetaXpressOutgrowthSettings(),
    use_nuclear_stain: bool = False,
    nuclear_stain: MetaXpressNuclearSettings = MetaXpressNuclearSettings(),
    pixel_size: HiddenPixelSize = HiddenPixelSize(1.0),
) -> NeuriteOutgrowthRuntimeTuple:
    """Measure cell bodies and attached neurites in one 2D channel stack.

    The MetaXpress-style controls cover:
    neurite image and illumination; optional cell-body channel, maximum width,
    minimum area, and local-background intensity; outgrowth maximum width,
    local-background intensity, and scoring threshold; plus an optional nuclear
    wavelength with minimum/maximum width and local-background intensity.
    OpenHCS additionally exposes the existing engine's minimum-inscribed-
    diameter acceptance gate in pixels and optional minimum outward branch
    length and soma-extension pruning. These are OpenHCS extensions, not claims
    that the vendor's MetaXpress module exposes those controls or that
    segmentation is equivalent.

    This implementation is deliberately 2D. ``image`` must have shape
    ``(C, Y, X)`` and should be produced by a step whose variable component is
    ``CHANNEL``. Outgrowth detection is independent of the significant-growth
    threshold. CellProfiler-compatible primary-object, tubeness, adaptive Otsu,
    and medial-axis leaves provide the opinionated segmentation engine. Final
    soma-rooted path ownership determines both measurements and rendered masks;
    disconnected traces are omitted from the rendered ownership mask.

    Args:
        neurite_channel_index: Zero-based channel containing neurite outgrowth.
        illumination: Fluorescence or transmission contrast model used for
            foreground detection.
        cell_body: Optional channel plus width, area, and local-background
            thresholds for cell bodies.
        outgrowth: Width, intensity, significant-growth scoring, and optional
            minimum_branch_length and minimum_soma_extension pruning for attached
            neurites. Pruning uses traced continuation and spatial reach from the
            owning soma, and updates both measurements and traces.
        use_nuclear_stain: Whether to segment a nuclear channel and return nuclei.
        nuclear_stain: Nuclear channel and size/intensity thresholds used when
            nuclear staining is enabled.

    Returns:
        The unchanged image, image- and cell-level measurement rows, and
        channel-aligned cell-body, thin outgrowth, unified-neuron, and nuclear
        masks, followed by a rooted spatial morphology forest. The unified
        layer assigns each body and its owned outgrowth the same integer
        identity, while the graph preserves branch geometry and metrics for
        direct table, ROI-path, and SWC inspection. Object-label artifacts retain
        complete integer masks as lossless TIFFs alongside contour ROI archives;
        ROI area filtering does not remove pixels from those TIFFs.
        On-demand admission checkpoints retain this execution's enhanced response,
        threshold support before and after optional seeded-component retention,
        local response and its independent support gate. They do not rerun
        detection. Responses retain their computed units, not acquisition dtype
        scaling; support planes are boolean and source/channel aligned.
    """

    return CELLPROFILER_NEURITE_ENGINE_PROFILE.analyze(
        image,
        neurite_channel_index=neurite_channel_index,
        illumination=illumination,
        cell_body=cell_body,
        outgrowth=outgrowth,
        use_nuclear_stain=use_nuclear_stain,
        nuclear_stain=nuclear_stain,
        coordinate_spacing=SourceVoxelSpacing((float(pixel_size), float(pixel_size))),
    )


@numpy
@artifact_outputs(*PixelCellProfilerNeuriteEngineProfile.artifact_outputs())
def neurite_outgrowth_metaxpress_pixels(
    image,
    neurite_channel_index: int = 0,
    illumination: NeuriteIllumination = NeuriteIllumination.FLUORESCENCE,
    cell_body: PixelCellBodySettings = PixelCellBodySettings(),
    outgrowth: PixelOutgrowthSettings = PixelOutgrowthSettings(),
    use_nuclear_stain: bool = False,
    nuclear_stain: PixelNuclearSettings = PixelNuclearSettings(),
) -> NeuriteOutgrowthRuntimeTuple:
    """Measure soma-rooted neurite morphology explicitly in source-pixel units.

    Input is a 2D channel stack (C, Y, X). Widths and significant-growth lengths
    are pixels; minimum body area is square pixels. Intensity cutoffs retain
    consumed-image units. Detection and rooted ownership use the same recipe
    as the physical callable, without requiring micrometer calibration.

    Rows and graph edges declare their coordinate unit. The graph's analysis
    metric does not replace acquisition calibration: original source metadata
    contextualizes native ROI placement. Pixel graphs publish graph ROIs, not
    physical SWC files. The unchanged image and declared artifacts have
    the same identity/subject relations as the physical recipe.

    Args:
        neurite_channel_index: Zero-based channel containing neurite outgrowth.
        illumination: Fluorescence or transmission contrast model used for
            foreground detection.
        cell_body: Optional channel plus pixel width, square-pixel area, and
            local-background thresholds for cell bodies.
        outgrowth: Pixel width, intensity, and significant-growth thresholds
            for attached neurites.
        use_nuclear_stain: Whether to segment a nuclear channel and return nuclei.
        nuclear_stain: Nuclear channel and pixel size/intensity thresholds used
            when nuclear staining is enabled.
    """
    return PIXEL_CELLPROFILER_NEURITE_ENGINE_PROFILE.analyze(
        image,
        neurite_channel_index=neurite_channel_index,
        illumination=illumination,
        cell_body=cell_body,
        outgrowth=outgrowth,
        use_nuclear_stain=use_nuclear_stain,
        nuclear_stain=nuclear_stain,
        coordinate_spacing=PIXEL_CELLPROFILER_NEURITE_ENGINE_PROFILE.analysis_spacing(),
    )


def _identify_nuclear_seeded_cell_bodies_cellprofiler(
    image: np.ndarray,
    settings: MetaXpressCellBodySettings,
    coordinate_scale: float,
    *,
    bright_objects: bool,
    nuclei_labels: np.ndarray,
):
    """Propagate DAPI seeds through soma signal, then apply the body contract."""

    maximum_width_px = settings.maximum_width_px(coordinate_scale)
    seed_payload_template = _identify_cell_bodies_cellprofiler(
        image,
        settings,
        coordinate_scale,
        bright_objects=bright_objects,
    )
    nuclear_seed_payload = object_label_value_with_dense_labels(
        seed_payload_template,
        nuclei_labels,
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
    )
    *_, propagated_payload = _raw_processing_leaf(identify_secondary_objects)(
        _cellprofiler_foreground_image(image, bright_objects=bright_objects),
        primary_labels=nuclear_seed_payload,
        **CELLPROFILER_NEURITE_ENGINE_PROFILE.secondary_kwargs(
            adaptive_window_size=_cellprofiler_adaptive_window(
                maximum_width_px,
                image.shape,
            ),
        ),
    )
    propagated_labels = object_label_dense_array(
        propagated_payload,
        dtype=np.int32,
    )
    response = local_background_response(
        image,
        object_width_px=maximum_width_px,
        bright_objects=bright_objects,
    )
    keep = settings.contract_candidates(
        propagated_labels,
        response,
        coordinate_scale,
    )
    return object_label_value_with_dense_labels(
        propagated_payload,
        _relabel(propagated_labels, keep),
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
    )


def _in_body_soma_coordinate(
    cell_body_labels: np.ndarray,
    owner: int,
) -> tuple[float, float]:
    owner_coordinates = np.argwhere(cell_body_labels == owner)
    if not len(owner_coordinates):
        raise ValueError(
            f"Neurite topology owner {owner} has no corresponding cell body."
        )
    centroid = owner_coordinates.mean(axis=0)
    soma_index = int(np.argmin(np.sum((owner_coordinates - centroid) ** 2, axis=1)))
    return tuple(float(value) for value in owner_coordinates[soma_index])
