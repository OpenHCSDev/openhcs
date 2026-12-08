"""IdentifyPrimaryObjects execution policy for CellProfiler-compatible backends."""

from __future__ import annotations

import logging
import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.object_label_variants import (
    SmallRemovedLabels,
    UneditedLabels,
)
import time
from typing import TYPE_CHECKING
from enum import Enum
from openhcs.core.memory import numpy
from python_introspect import public_names_from_objects
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.object_labels.runtime_object_label_building import (
    SourceImageObjectLabelBuildRequest,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.runtime.measurement_recording import (
    AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin,
    NoObjectNameMeasurementRecordMixin,
)
from openhcs.processing.backends.cellprofiler.measurements.shape_backend import shape_measurement_backend
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_label_filters_numba import (
    filter_labels_by_area_numba,
    filter_physical_border_objects_numba,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import (
    DeclumpingMaximaGeometry,
    FillHolesOption,
    filter_labels_by_diameter_range,
    filter_masked_border_objects,
    filter_physical_border_objects,
    manual_declumping_size,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import (
    CellProfilerDeclumpMethod,
    MorphologyBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.primary_object_diagnostics import (
    ExecutedDeclumpingEvidence,
    PrimaryObjectDiagnosticPlanes,
    PrimaryObjectsRuntimeTuple,
    UnexecutedDeclumpingEvidence,
)
from openhcs.processing.backends.cellprofiler.segmentation.watershed import cellprofiler_legacy_watershed
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.shared._preparation import CellProfilerCallableKernelPreparation
from openhcs.processing.backends.cellprofiler.shared.enum_attributes import CellProfilerEnumAttributeMixin
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_array_fixture
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_application import (
    CellProfilerThresholdRequest,
    cellprofiler_threshold_diagnostics,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerAveragingMethod,
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    CellProfilerVarianceMethod,
    normalize_cellprofiler_image,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
    CellProfilerThresholdSettings,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import CellProfilerThresholdScope
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import unit_interval_scale_for_threshold_selection
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.callable.callable_contract import CallableProjection
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.interop.cellprofiler.parser import ModuleBlock
logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


class UnclumpMethod(Enum):
    INTENSITY = "intensity"
    SHAPE = "shape"
    NONE = "none"

    @property
    def is_enabled(self) -> bool:
        return self is not UnclumpMethod.NONE

    @property
    def uses_intensity(self) -> bool:
        return self is UnclumpMethod.INTENSITY

    @property
    def declump_backend_method(self) -> CellProfilerDeclumpMethod:
        if self is UnclumpMethod.INTENSITY:
            return CellProfilerDeclumpMethod.INTENSITY
        return CellProfilerDeclumpMethod.SHAPE


class WatershedMethod(Enum):
    INTENSITY = "intensity"
    SHAPE = "shape"
    PROPAGATE = "propagate"
    NONE = "none"


class ExcessObjectHandling(CellProfilerEnumAttributeMixin, Enum):
    __cellprofiler_attribute_names__ = ("erase_excess",)
    CONTINUE = ("Continue", False)
    ERASE = ("Erase", True)


@numpy(contract=Pure2DContract)
def identify_primary_objects(
    image: ImagePayload,
    min_diameter: int = 10,
    max_diameter: int = 40,
    exclude_size: bool = True,
    exclude_border_objects: bool = True,
    unclump_method: UnclumpMethod = UnclumpMethod.INTENSITY,
    watershed_method: WatershedMethod = WatershedMethod.INTENSITY,
    automatic_smoothing: bool = True,
    smoothing_filter_size: int = 10,
    automatic_suppression: bool = True,
    maxima_suppression_size: float = 7.0,
    low_res_maxima: bool = True,
    fill_holes: FillHolesOption = FillHolesOption.AFTER_BOTH,
    threshold_correction_factor: float = 1.0,
    threshold_min: float = 0.0,
    threshold_max: float = 1.0,
    use_advanced_settings: bool = True,
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.MINIMUM_CROSS_ENTROPY,
    threshold_smoothing_scale: float = 1.3488,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    adaptive_window_size: int = 10,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
    variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2.0,
    manual_threshold: float = 0.0,
    maximum_object_count: int = 500,
    limit_erase: ExcessObjectHandling = ExcessObjectHandling.CONTINUE,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    watershed_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    respect_source_border_metadata: bool = False,
) -> PrimaryObjectsRuntimeTuple:
    """
    Segment primary objects, such as fluorescent nuclei, in a grayscale image.

    Declumping smoothing applies only to INTENSITY marker extraction. SHAPE
    extracts markers from the foreground labels' distance-to-edge response;
    automatic_smoothing and smoothing_filter_size do not smooth that response.
    This is separate from threshold_smoothing_scale. Maxima suppression applies
    to either marker method.

    CellProfiler Parameter Mapping:
    (CellProfiler setting -> Python parameter)
        'Select the input image' -> (pipeline-handled)
        'Name the primary objects to be identified' -> (pipeline-handled)
        'Typical diameter of objects, in pixel units (Min,Max)' -> [min_diameter, max_diameter]
        'Discard objects outside the diameter range?' -> exclude_size
        'Discard objects touching the border of the image?' -> exclude_border_objects
        'Method to distinguish clumped objects' -> unclump_method
        'Method to draw dividing lines between clumped objects' -> watershed_method
        'Size of smoothing filter' -> smoothing_filter_size
        'Suppress local maxima that are closer than this minimum allowed distance' -> maxima_suppression_size
        'Speed up by using lower-resolution image to find local maxima?' -> low_res_maxima
        'Fill holes in identified objects?' -> fill_holes
        'Automatically calculate size of smoothing filter for declumping?' -> automatic_smoothing
        'Automatically calculate minimum allowed distance between local maxima?' -> automatic_suppression
        'Handling of objects if excessive number of objects identified' -> limit_erase
        'Maximum number of objects' -> maximum_object_count
        'Threshold correction factor' -> threshold_correction_factor
        'Lower and upper bounds on threshold' -> [threshold_min, threshold_max]
        'Use advanced settings?' -> use_advanced_settings
        'Threshold strategy' -> threshold_scope
        'Thresholding method' -> threshold_method
        'Threshold smoothing scale' -> threshold_smoothing_scale
        'Two-class or three-class thresholding?' -> otsu_class_count
        'Assign pixels in the middle intensity class to the foreground or the background?' -> assign_middle_to_foreground
        'Log transform before thresholding?' -> log_transform
        'Size of adaptive window' -> adaptive_window_size
        'Lower outlier fraction' -> lower_outlier_fraction
        'Upper outlier fraction' -> upper_outlier_fraction
        'Averaging method' -> averaging_method
        'Variance method' -> variance_method
        '# of deviations' -> number_of_deviations
        'Manual threshold' -> manual_threshold

    Args:
        image: Input grayscale image (H, W)
        min_diameter: Minimum object diameter in pixels
        max_diameter: Maximum object diameter in pixels
        exclude_size: Discard objects outside diameter range
        exclude_border_objects: Discard objects touching image border
        unclump_method: Method to distinguish clumped objects
        watershed_method: Method to draw dividing lines between clumped objects
        automatic_smoothing: Auto-calculate INTENSITY marker smoothing size;
            ignored for SHAPE marker extraction.
        smoothing_filter_size: INTENSITY marker smoothing filter size when
            automatic_smoothing is False; ignored for SHAPE marker extraction.
            Separate from threshold_smoothing_scale.
        automatic_suppression: Auto-calculate maxima suppression distance
        maxima_suppression_size: Minimum distance between local maxima
        low_res_maxima: Use lower resolution for finding maxima (faster)
        fill_holes: When to fill holes in objects
        threshold_correction_factor: Multiply threshold by this factor
        threshold_min: Minimum threshold value
        threshold_max: Maximum threshold value
        maximum_object_count: Max objects before erasing (if limit_erase=True)
        limit_erase: Erase all objects if count exceeds maximum
        respect_source_border_metadata: Treat only source-image edges as
            physical borders. The CellProfiler-compatible default filters the
            current image plane border.

    Returns:
        Original image, threshold measurements and object-label payload followed
        by the seven source-aligned PrimaryObjectDiagnosticPlanes fields. These
        QA checkpoint sidecars do not change main flow or object identity. An
        entirely invalid declump response/seed plane means that stage did not
        execute (disabled declumping or no foreground), not a measured zero.
    """

    profile_total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    morphology = MorphologyBackendStrategy.for_callable(
        identify_primary_objects, backend_provider=morphology_backend_provider
    )
    runtime_profiler.log(
        "ipo_prepare_inputs",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
    )
    phase_started_at = time.perf_counter()
    input_mask_payload = image.mask
    input_mask = (
        None
        if input_mask_payload is None
        else np.asarray(input_mask_payload, dtype=bool)
    )
    input_metadata = (
        image.metadata
        if respect_source_border_metadata
        else ImagePayloadMetadata()
    )
    raw_image_data = np.asarray(image.data)
    proven_unit_interval_scale = unit_interval_scale_for_threshold_selection(
        raw_image_data, image.metadata
    )
    img = normalize_cellprofiler_image(image)
    effective_threshold_smoothing = threshold_smoothing_scale
    runtime_profiler.log(
        "ipo_normalize_image",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
    )
    phase_started_at = time.perf_counter()
    threshold = CellProfilerThresholdRequest(
        image=img,
        image_mask=input_mask,
        settings=CellProfilerThresholdSettings(
            use_advanced_settings=use_advanced_settings,
            threshold_scope=threshold_scope,
            threshold_method=threshold_method,
            threshold_smoothing_scale=effective_threshold_smoothing,
            otsu_class_count=otsu_class_count,
            assign_middle_to_foreground=assign_middle_to_foreground,
            log_transform=log_transform,
            threshold_correction_factor=threshold_correction_factor,
            threshold_min=threshold_min,
            threshold_max=threshold_max,
            adaptive_window_size=adaptive_window_size,
            lower_outlier_fraction=lower_outlier_fraction,
            upper_outlier_fraction=upper_outlier_fraction,
            averaging_method=averaging_method,
            variance_method=variance_method,
            number_of_deviations=number_of_deviations,
            manual_threshold=manual_threshold,
            smooth_threshold_application=True,
        ),
        proven_unit_interval_scale=proven_unit_interval_scale,
    ).calculate()
    binary = threshold.mask
    threshold_support = binary.copy()
    declumping = UnexecutedDeclumpingEvidence()
    capture_array_fixture(
        "ipo_threshold",
        image=img,
        mask=(
            np.ones(img.shape, dtype=bool)
            if input_mask is None
            else np.asarray(input_mask, dtype=bool)
        ),
    )
    runtime_profiler.log(
        "ipo_threshold",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
        threshold=float(threshold.final_threshold),
        original_threshold=float(threshold.original_threshold),
        mask_pixels=(
            int(np.asarray(input_mask, dtype=bool).sum())
            if input_mask is not None
            else None
        ),
        image_sources=image.metadata.source_image_names,
        image_source_path=image.metadata.source_path,
        image_source_components=image.metadata.source_component_metadata,
    )
    if fill_holes.before_declump_requested(use_advanced_settings=use_advanced_settings):
        phase_started_at = time.perf_counter()
        max_hole_size = max_diameter * max_diameter
        binary = morphology.fill_labeled_holes_below_size(binary, max_hole_size)
        runtime_profiler.log(
            "ipo_fill_before_declump",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
        )
    phase_started_at = time.perf_counter()
    labeled_image, object_count = morphology.connected_components(
        binary, connectivity=2
    )
    initial_components = labeled_image.copy()
    declump_backend_method = CellProfilerDeclumpMethod.SHAPE
    runtime_profiler.log(
        "ipo_initial_label",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
        object_count=object_count,
    )
    if (
        unclump_method.is_enabled
        and watershed_method != WatershedMethod.NONE
        and (object_count > 0)
    ):
        declump_started_at = time.perf_counter()
        if automatic_smoothing:
            smooth_size = 2.35 * min_diameter / 3.5
        else:
            smooth_size = manual_declumping_size(smoothing_filter_size)
        declump_backend_method = unclump_method.declump_backend_method
        maxima_geometry = DeclumpingMaximaGeometry.from_cellprofiler_settings(
            min_diameter=min_diameter,
            low_res_maxima=low_res_maxima,
            automatic_suppression=automatic_suppression,
            maxima_suppression_size=maxima_suppression_size,
        )
        image_resize_factor = maxima_geometry.image_resize_factor
        suppress_size = maxima_geometry.suppress_size
        maxima_mask = np.asarray(
            morphology.declumping_suppression_footprint(
                suppress_size,
                min_diameter=min_diameter,
                declump_method=declump_backend_method,
            ),
            dtype=bool,
        )
        image_mask = (
            np.ones(img.shape, dtype=bool)
            if input_mask is None
            else np.asarray(input_mask, dtype=bool)
        )
        distance = None
        if unclump_method.uses_intensity:
            phase_started_at = time.perf_counter()
            capture_array_fixture(
                "ipo_declump_smooth",
                image=img,
                mask=image_mask,
                smooth_size=np.asarray(smooth_size, dtype=np.float64),
                suppress_size=np.asarray(suppress_size, dtype=np.float64),
                min_diameter=np.asarray(min_diameter, dtype=np.int64),
            )
            smoothed = morphology.smooth_image_for_declumping(
                img,
                image_mask,
                smooth_size,
                declump_method=declump_backend_method,
                suppress_size=suppress_size,
                min_diameter=min_diameter,
            )
            maxima_image = smoothed
            runtime_profiler.log(
                "ipo_declump_smooth",
                time.perf_counter() - phase_started_at,
                function="identify_primary_objects",
            )
        else:
            phase_started_at = time.perf_counter()
            distance = shape_measurement_backend().distance_to_edge(
                np.asarray(labeled_image, dtype=np.int32)
            )
            distance = distance + np.random.RandomState(0).uniform(
                0, 0.001, distance.shape
            )
            maxima_image = distance
            runtime_profiler.log(
                "ipo_declump_distance",
                time.perf_counter() - phase_started_at,
                function="identify_primary_objects",
            )
        phase_started_at = time.perf_counter()
        capture_array_fixture(
            "ipo_declump_seed_points",
            maxima_image=maxima_image,
            labeled_image=labeled_image,
            maxima_mask=maxima_mask,
            image_resize_factor=np.asarray(image_resize_factor, dtype=np.float64),
        )
        maxima = morphology.declumping_seed_points(
            maxima_image, labeled_image, maxima_mask, image_resize_factor
        )
        runtime_profiler.log(
            "ipo_declump_seed_points",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
        )
        phase_started_at = time.perf_counter()
        markers, object_count = morphology.connected_components(maxima, connectivity=2)
        declumping = ExecutedDeclumpingEvidence(maxima_image, maxima, markers)
        runtime_profiler.log(
            "ipo_declump_marker_label",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
            object_count=object_count,
        )
        if object_count > 0:
            phase_started_at = time.perf_counter()
            if watershed_method == WatershedMethod.SHAPE:
                if distance is None:
                    distance = shape_measurement_backend().distance_to_edge(
                        np.asarray(labeled_image, dtype=np.int32)
                    )
                watershed_image = -distance
                watershed_image = watershed_image - np.min(watershed_image)
            else:
                watershed_image = 1 - img
            watershed_markers = np.zeros(watershed_image.shape, np.int32)
            watershed_markers[markers > 0] = -markers[markers > 0]
            runtime_profiler.log(
                "ipo_watershed_prepare",
                time.perf_counter() - phase_started_at,
                function="identify_primary_objects",
            )
            phase_started_at = time.perf_counter()
            capture_array_fixture(
                "ipo_watershed_execute",
                watershed_image=watershed_image,
                watershed_markers=watershed_markers,
                mask=labeled_image != 0,
            )
            labeled_image = -cellprofiler_legacy_watershed(
                watershed_image,
                markers=watershed_markers,
                mask=labeled_image != 0,
                connectivity=np.ones((3, 3), bool),
                backend_provider=watershed_backend_provider,
            )
            object_count = int(labeled_image.max())
            runtime_profiler.log(
                "ipo_watershed_execute",
                time.perf_counter() - phase_started_at,
                function="identify_primary_objects",
                object_count=object_count,
            )
        runtime_profiler.log(
            "ipo_declump_total",
            time.perf_counter() - declump_started_at,
            function="identify_primary_objects",
        )
    phase_started_at = time.perf_counter()
    unedited_labels = labeled_image
    small_removed_labels = labeled_image
    runtime_profiler.log(
        "ipo_copy_label_variants",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
    )
    if exclude_border_objects and object_count > 0:
        phase_started_at = time.perf_counter()
        labeled_image, removed_physical = filter_physical_border_objects(
            labeled_image.copy(),
            image_metadata=input_metadata,
        )
        if not removed_physical and input_mask is not None:
            labeled_image = filter_masked_border_objects(
                labeled_image,
                input_mask,
                image_metadata=input_metadata,
            )
        runtime_profiler.log(
            "ipo_filter_border",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
        )
    if exclude_size and object_count > 0:
        phase_started_at = time.perf_counter()
        small_removed_labels, labeled_image = filter_labels_by_diameter_range(
            labeled_image, min_diameter, max_diameter
        )
        runtime_profiler.log(
            "ipo_filter_size",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
        )
    if fill_holes.after_declump_requested(use_advanced_settings=use_advanced_settings):
        phase_started_at = time.perf_counter()
        capture_array_fixture("ipo_fill_after", labels=labeled_image)
        labeled_image = morphology.fill_labeled_holes(labeled_image)
        runtime_profiler.log(
            "ipo_fill_after_declump",
            time.perf_counter() - phase_started_at,
            function="identify_primary_objects",
        )
    phase_started_at = time.perf_counter()
    accepted_labels_before_relabel = labeled_image
    labeled_image, object_count = morphology.relabel_sequential(labeled_image)
    unedited_labels = _remap_object_label_variant_after_final_relabel(
        unedited_labels,
        accepted_labels_before_relabel,
        labeled_image,
        object_count,
    )
    small_removed_labels = _remap_object_label_variant_after_final_relabel(
        small_removed_labels,
        accepted_labels_before_relabel,
        labeled_image,
        object_count,
    )
    runtime_profiler.log(
        "ipo_relabel",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
        object_count=object_count,
    )
    if limit_erase.erase_excess and object_count > maximum_object_count:
        labeled_image = np.zeros_like(labeled_image)
        object_count = 0
    threshold_measurements = threshold.measurement_rows()
    phase_started_at = time.perf_counter()
    label_payload = SourceImageObjectLabelBuildRequest(
        image=image,
        labels=labeled_image.astype(np.int32, copy=False),
        variants={
            UneditedLabels: unedited_labels.astype(np.int32, copy=False),
            SmallRemovedLabels: small_removed_labels.astype(np.int32, copy=False),
        },
        declared_object_count=object_count,
    ).payload()
    runtime_profiler.log(
        "ipo_build_label_payload",
        time.perf_counter() - phase_started_at,
        function="identify_primary_objects",
    )
    runtime_profiler.log(
        "ipo_total",
        time.perf_counter() - profile_total_started_at,
        function="identify_primary_objects",
    )
    diagnostics = PrimaryObjectDiagnosticPlanes.from_execution(
        image=image,
        threshold_support=threshold_support,
        initial_components=initial_components,
        declumping=declumping,
        objects=label_payload,
    )
    return (image, threshold_measurements, label_payload, *diagnostics)


def _remap_object_label_variant_after_final_relabel(
    variant_labels: np.ndarray,
    accepted_labels_before_relabel: np.ndarray,
    final_labels: np.ndarray,
    object_count: int,
) -> np.ndarray:
    """Align a CP object-label variant to final object identities.

    Accepted objects are rewritten to the final post-filter relabel IDs. Rejected
    variant-only labels are retained above the declared object-count domain so
    downstream modules can still use them as boundary blockers without treating
    them as accepted objects.
    """
    if variant_labels is accepted_labels_before_relabel:
        return np.asarray(final_labels, dtype=np.int32)

    variant = np.asarray(variant_labels, dtype=np.int32)
    accepted_before = np.asarray(accepted_labels_before_relabel, dtype=np.int32)
    final = np.asarray(final_labels, dtype=np.int32)
    max_variant = int(np.max(variant)) if variant.size else 0
    max_accepted = int(np.max(accepted_before)) if accepted_before.size else 0
    max_label = max(max_variant, max_accepted)
    if max_label <= 0:
        return variant.copy()

    lookup = np.zeros(max_label + 1, dtype=np.int32)
    accepted_mask = (accepted_before > 0) & (final > 0)
    if np.any(accepted_mask):
        lookup[accepted_before[accepted_mask]] = final[accepted_mask]

    next_rejected_label = int(object_count) + 1
    for old_label in np.unique(variant[variant > 0]):
        old_label = int(old_label)
        if lookup[old_label] == 0:
            lookup[old_label] = next_rejected_label
            next_rejected_label += 1
    return lookup[variant]


class IdentifyPrimaryObjectsModule(
    OutputObjectThresholdMeasurementRecordRowsMixin,
    AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactOutputModule,
    ThresholdSettingsModule,
):
    module_name = "IdentifyPrimaryObjects"
    function_name = "identify_primary_objects"

    @classmethod
    def finalize_artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
        artifact_outputs: ArtifactSpecCollection,
    ):
        """Declare same-run QA planes without new object or main-flow outputs."""

        outputs = super().finalize_artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            artifact_outputs=artifact_outputs,
        )
        source = cls.primary_image_inputs(
            CallableProjection.from_callable(
                cls.require_callable(invocation_key.function_name)
            ).declared_contract(),
            artifact_inputs.specs,
        )
        if len(source) != 1:
            raise ValueError("IdentifyPrimaryObjects diagnostics require one source image.")
        objects = ArtifactSpecCollection(outputs).of_artifact_type(ObjectLabelsArtifactType)
        if len(objects) != 1:
            raise ValueError("IdentifyPrimaryObjects diagnostics require one object output.")
        return (
            *outputs,
            *PrimaryObjectDiagnosticPlanes.artifact_specs(
                source_image=source[0], objects=objects[0]
            ),
        )

    include_threshold_advanced_setting = True
    input_image_setting = SettingNameFamily(
        "Select the input image",
        aliases=("Select an input image", "Select the input binary image", "Input"),
    )
    output_objects_setting = SettingNameFamily(
        "Name the primary objects to be identified", aliases=("Object",)
    )
    diameter_range_setting = SettingNameFamily(
        "Typical diameter of objects, in pixel units (Min,Max)"
    )
    exclude_size_setting = "Discard objects outside the diameter range?"
    exclude_border_objects_setting = "Discard objects touching the border of the image?"
    unclump_method_setting = "Method to distinguish clumped objects"
    watershed_method_setting = "Method to draw dividing lines between clumped objects"
    smoothing_filter_size_setting = "Size of smoothing filter"
    maxima_suppression_size_setting = (
        "Suppress local maxima that are closer than this minimum allowed distance"
    )
    low_res_maxima_setting = (
        "Speed up by using lower-resolution image to find local maxima?"
    )
    fill_holes_setting = "Fill holes in identified objects?"
    automatic_smoothing_setting = (
        "Automatically calculate size of smoothing filter for declumping?"
    )
    automatic_suppression_setting = (
        "Automatically calculate minimum allowed distance between local maxima?"
    )
    limit_erase_setting = (
        "Handling of objects if excessive number of objects identified"
    )
    maximum_object_count_setting = "Maximum number of objects"
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(
            output_objects_setting, ObjectLabelsArtifactType
        ),
        SettingToKeywordBinding(
            exclude_size_setting,
            "exclude_size",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            exclude_border_objects_setting,
            "exclude_border_objects",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            unclump_method_setting,
            "unclump_method",
            cellprofiler_enum_setting_parser(UnclumpMethod),
        ),
        SettingToKeywordBinding(
            watershed_method_setting,
            "watershed_method",
            cellprofiler_enum_setting_parser(WatershedMethod),
        ),
        SettingToKeywordBinding(
            smoothing_filter_size_setting,
            "smoothing_filter_size",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            maxima_suppression_size_setting,
            "maxima_suppression_size",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            low_res_maxima_setting,
            "low_res_maxima",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            fill_holes_setting,
            "fill_holes",
            cellprofiler_enum_setting_parser(FillHolesOption),
        ),
        SettingToKeywordBinding(
            automatic_smoothing_setting,
            "automatic_smoothing",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            automatic_suppression_setting,
            "automatic_suppression",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            limit_erase_setting,
            "limit_erase",
            cellprofiler_enum_setting_parser(ExcessObjectHandling),
        ),
        SettingToKeywordBinding(
            maximum_object_count_setting,
            "maximum_object_count",
            parse_cellprofiler_int,
        ),
    )
    ignored_settings = (
        "Display accepted local maxima?",
        "Select maxima color",
    )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        diameter_range = optional_setting_value(module, cls.diameter_range_setting)
        if diameter_range is not None:
            values = tuple(part.strip() for part in diameter_range.split(","))
            if len(values) != 2 or not all(values):
                raise ValueError(
                    f"{module.name} diameter range must contain two values, got "
                    f"{diameter_range!r}."
                )
            kwargs["min_diameter"], kwargs["max_diameter"] = tuple(
                parse_cellprofiler_int(value) for value in values
            )
            unmapped_kwargs.pop(
                normalize_cellprofiler_setting_name(
                    cls.diameter_range_setting.canonical
                ),
                None,
            )
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )

    @classmethod
    def answer_include_threshold_advanced_setting(cls, inherited) -> tuple[SettingToKeywordBinding, ...]:
        return (cls.threshold_advanced_setting_binding, *inherited)


class IdentifyPrimaryObjectsKernelPreparation(
    CellProfilerCallableKernelPreparation, metaclass=AutoRegisterMeta
):
    """Own the persistent kernel cache work for identify_primary_objects."""

    def execute(self) -> None:
        """Compile Numba/backend kernels used by IdentifyPrimaryObjects."""
        labels = np.array(
            [[0, 1, 1, 0], [0, 1, 1, 2], [3, 3, 2, 2], [0, 0, 2, 2]], dtype=np.int32
        )
        areas = np.bincount(labels.ravel())
        filter_labels_by_area_numba(
            np.ascontiguousarray(labels), np.ascontiguousarray(areas), 2.0, 4.0
        )
        filter_labels_by_diameter_range(labels, 2.0, 4.0)
        filter_physical_border_objects_numba(labels, True, True, True, True)
        stacked_labels = np.stack((labels, labels), axis=0)
        stacked_areas = np.bincount(stacked_labels.ravel())
        filter_labels_by_area_numba(
            np.ascontiguousarray(stacked_labels),
            np.ascontiguousarray(stacked_areas),
            2.0,
            4.0,
        )
        filter_labels_by_diameter_range(stacked_labels, 2.0, 4.0)
        image = np.zeros((96, 96), dtype=np.float32)
        yy, xx = np.ogrid[:96, :96]
        image[(yy - 32) ** 2 + (xx - 32) ** 2 <= 12 * 12] = 0.8
        image[(yy - 56) ** 2 + (xx - 56) ** 2 <= 12 * 12] = 0.75
        binary = image > np.float32(0.5)
        cellprofiler_threshold_diagnostics(
            image,
            binary,
            final_threshold=0.5,
            original_threshold=0.5,
        )
        cellprofiler_threshold_diagnostics(
            image,
            binary,
            final_threshold=0.5,
            original_threshold=0.5,
        )
        rectangular_mask = np.zeros_like(binary, dtype=bool)
        rectangular_mask[16:80, 16:80] = True
        cellprofiler_threshold_diagnostics(
            image,
            binary,
            final_threshold=0.5,
            original_threshold=0.5,
            mask=rectangular_mask,
        )
        cellprofiler_threshold_diagnostics(
            image,
            binary,
            final_threshold=0.5,
            original_threshold=0.5,
            mask=rectangular_mask,
        )
        identify_primary_objects.__wrapped__(
            image,
            min_diameter=10,
            max_diameter=45,
            unclump_method=UnclumpMethod.SHAPE,
            watershed_method=WatershedMethod.SHAPE,
            low_res_maxima=True,
            use_advanced_settings=True,
            threshold_method=CellProfilerThresholdMethod.MINIMUM_CROSS_ENTROPY,
        )
        identify_primary_objects.__wrapped__(
            image,
            min_diameter=3,
            max_diameter=15,
            unclump_method=UnclumpMethod.INTENSITY,
            watershed_method=WatershedMethod.INTENSITY,
            low_res_maxima=True,
            use_advanced_settings=True,
            threshold_method=CellProfilerThresholdMethod.OTSU,
            otsu_class_count=CellProfilerOtsuMethod.THREE_CLASS,
            assign_middle_to_foreground=CellProfilerThresholdAssignment.BACKGROUND,
            threshold_smoothing_scale=1.3488,
        )
        identify_primary_objects.__wrapped__(
            image,
            min_diameter=3,
            max_diameter=15,
            unclump_method=UnclumpMethod.INTENSITY,
            watershed_method=WatershedMethod.INTENSITY,
            low_res_maxima=True,
            use_advanced_settings=True,
            threshold_method=CellProfilerThresholdMethod.OTSU,
            otsu_class_count=CellProfilerOtsuMethod.TWO_CLASS,
            assign_middle_to_foreground=CellProfilerThresholdAssignment.BACKGROUND,
            threshold_smoothing_scale=1.3488,
        )


identify_primary_objects.__openhcs_prepare__ = (
    IdentifyPrimaryObjectsKernelPreparation().execute
)
__all__ = public_names_from_objects(
    ExcessObjectHandling,
    FillHolesOption,
    IdentifyPrimaryObjectsModule,
    UnclumpMethod,
    WatershedMethod,
    identify_primary_objects,
)
