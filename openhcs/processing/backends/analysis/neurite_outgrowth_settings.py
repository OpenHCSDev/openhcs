"""Settings, engine parameter defaults, and artifact specs for neurite outgrowth."""

from __future__ import annotations

from dataclasses import dataclass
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
from scipy import ndimage as ndi

from openhcs.processing.backends.analysis.metaxpress_round_object_stages import (
    MetaXpressPixelWidths,
    MetaXpressWavelengthSettings,
    MetaXpressWidthBoundedSettings,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_diagnostics import (
    NEURITE_MORPHOLOGY_OUTPUT,
    NEURITE_OBJECT_LABEL_MATERIALIZATION,
    UNIFIED_NEURONS_OUTPUT,
    NeuriteAdmissionPlanes,
    _neurite_qa_checkpoint_output,
    _raw_processing_leaf,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_results import (
    NeuriteOwnershipPlanes,
)
from openhcs.processing.backends.analysis.neurite_outgrowth_segmentation import (
    _cell_body_contract_candidates,
    _cellprofiler_adaptive_window,
    _seeded_candidate_components,
)
from openhcs.processing.backends.cellprofiler.enhancement.feature_enhancement import (
    EnhanceMethod,
    NeuriteMethod,
    OperationMethod,
)
from openhcs.processing.backends.cellprofiler.morphology_family.medial_axis import (
    medialaxis,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import (
    SecondaryMethod,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdScope,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import (
    threshold,
)


class NeuriteIllumination(str, Enum):
    """Documented neurite-image illumination modes."""

    FLUORESCENCE = "fluorescence"
    TRANSMISSION = "transmission"


@dataclass(frozen=True)
class CellProfilerNeuriteEngineProfileBase:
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
        CellProfilerNeuriteEngineProfileBase.compact_body_min_diameter_px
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
            raise ValueError(
                "cell_body.candidate_threshold_correction_factor must be > 0"
            )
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
        radius: np.ndarray,
        medial_support: np.ndarray,
    ) -> np.ndarray:
        """Project original medial discs without adding a new geometric rule."""
        support = np.zeros(radius.shape, dtype=bool)
        for row, column in np.argwhere(medial_support):
            disc_radius = float(radius[row, column])
            extent = int(np.ceil(disc_radius))
            row_start, row_stop = (
                max(0, row - extent),
                min(radius.shape[0], row + extent + 1),
            )
            column_start, column_stop = (
                max(0, column - extent),
                min(radius.shape[1], column + extent + 1),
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
        skeleton = (
            _raw_processing_leaf(medialaxis)(
                np.pad(body, 1).astype(np.float32, copy=False)
            )[1:-1, 1:-1]
            > 0
        )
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
        degrees = (
            ndi.convolve(
                skeleton.astype(np.int32), connectivity, mode="constant", cval=0
            )
            - skeleton
        )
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
            radius,
            skeleton & ~removed_medial,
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

    def for_cell_body_analyze(self, neurite_channel_index: int) -> int:
        """Handle cell_body presence for CellProfilerNeuriteEngineProfile.analyze."""
        return (
            neurite_channel_index
            if self.channel_index is None
            else int(self.channel_index)
        )

    def for_cell_body_count_neuronal_cell_bodies_metaxpress(self) -> int:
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
        CellProfilerNeuriteEngineProfileBase.neurite_candidate_threshold_correction_factor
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
            raise ValueError(
                "outgrowth.centerline_smoothing_sigma_px must be finite and >= 0"
            )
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

    def for_settings_identify_neurites_cellprofiler(
        self,
        enhanced: np.ndarray,
        cp_mask: np.ndarray,
        body_width_px: float,
        image: np.ndarray,
        outgrowth_width_px: float,
    ) -> np.ndarray:
        """Handle settings presence for _identify_neurites_cellprofiler."""
        if self.candidate_hysteresis_seed_correction_factor is not None:
            seed_mask_payload, _ = _raw_processing_leaf(threshold)(
                enhanced,
                **CellProfilerNeuriteEngineProfileBase().threshold_kwargs(
                    window_size=_cellprofiler_adaptive_window(
                        body_width_px, image.shape
                    ),
                    smoothing=max(0.0, 0.25 * outgrowth_width_px),
                    correction_factor=self.candidate_hysteresis_seed_correction_factor,
                ),
            )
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
