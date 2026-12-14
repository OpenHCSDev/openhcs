from __future__ import annotations

import logging
import time

import numpy as np
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.memory import numpy
from arraypipe.object_labels.relationship_payload_strategies import object_label_parent_child_payload
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.pipeline.function_contracts import special_inputs

from openhcs.interop.cellprofiler.object_label_variants import (
    SmallRemovedLabels,
    UneditedLabels,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    SecondaryDistanceTransformBackendStrategy,
    SecondaryPropagationBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_label_filters import (
    IdentifySecondaryObjectsExecution,
    IdentifySecondaryObjectsOutput,
    IdentifySecondaryObjectsReplacementPrimaryOutput,
    SecondaryInputNormalization,
    SecondaryObjectLabels,
    _replacement_primary_output_from_relationship,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import (
    SecondaryMethod,
    SecondarySegmentationRequest,
    SecondarySegmentationStrategy,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_application import CellProfilerThresholdRequest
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

logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


def _execute_identify_secondary_objects(
    image: RuntimeArrayData,
    primary_labels: ObjectLabelValue,
    method: SecondaryMethod = SecondaryMethod.PROPAGATION,
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    threshold_smoothing_scale: float = 0.0,
    threshold_correction_factor: float = 1.0,
    threshold_min: float = 0.0,
    threshold_max: float = 1.0,
    manual_threshold: float = 0.0,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    adaptive_window_size: int = 10,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
    variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2.0,
    distance_to_dilate: int = 10,
    regularization_factor: float = 0.05,
    fill_holes: bool = True,
    discard_edge_objects: bool = False,
    watershed_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    distance_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    propagation_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IdentifySecondaryObjectsExecution:
    """
    Identify secondary objects using primary objects as seeds.

    Args:
        primary_labels: Primary objects used as seeds for secondary segmentation.
        method: Segmentation method used to expand the primary objects.
        threshold_method: Method used to calculate the foreground threshold.
        threshold_correction_factor: Multiplier applied to the calculated threshold.
        threshold_min: Lowest threshold value permitted after calculation.
        threshold_max: Highest threshold value permitted after calculation.
        distance_to_dilate: Expansion distance in pixels for distance-based segmentation.
        regularization_factor: Propagation balance between image gradients and distance.
        fill_holes: Whether holes inside segmented secondary objects are filled.
        discard_edge_objects: Whether objects touching the image border are discarded.
    Returns:
        The shared typed segmentation, measurement, relationship, and label result.
    """
    profile_total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    morphology = MorphologyBackendStrategy.for_callable(
        identify_secondary_objects, backend_provider=morphology_backend_provider
    )
    input_mask = image.mask
    if input_mask is not None:
        input_mask = np.asarray(input_mask, dtype=bool)
        if input_mask.ndim != 2:
            raise ValueError(
                "IdentifySecondaryObjects requires a runtime-projected 2-D image mask."
            )
    raw_image_data = image.data
    proven_unit_interval_scale = unit_interval_scale_for_threshold_selection(
        np.asarray(raw_image_data), image.metadata
    )
    inputs = SecondaryInputNormalization(
        raw_image_data, primary_labels
    ).object_label_request()
    img = normalize_cellprofiler_image(np.asarray(inputs.image))
    runtime_profiler.log(
        "iso_prepare_inputs",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    threshold = CellProfilerThresholdRequest.for_image(
        img,
        CellProfilerThresholdSettings.from_options(
            use_advanced_settings=True,
            threshold_scope=threshold_scope,
            threshold_method=threshold_method,
            threshold_smoothing_scale=threshold_smoothing_scale,
            threshold_correction_factor=threshold_correction_factor,
            threshold_min=threshold_min,
            threshold_max=threshold_max,
            manual_threshold=manual_threshold,
            otsu_class_count=otsu_class_count,
            assign_middle_to_foreground=assign_middle_to_foreground,
            log_transform=log_transform,
            adaptive_window_size=adaptive_window_size,
            lower_outlier_fraction=lower_outlier_fraction,
            upper_outlier_fraction=upper_outlier_fraction,
            averaging_method=averaging_method,
            variance_method=variance_method,
            number_of_deviations=number_of_deviations,
        ),
        image_mask=input_mask,
        proven_unit_interval_scale=proven_unit_interval_scale,
        enabled=method.requires_threshold,
    ).calculate()
    runtime_profiler.log(
        "iso_threshold",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    raw_labels = SecondarySegmentationStrategy.for_request(
        method,
        SecondarySegmentationRequest(
            inputs=SourceImageObjectLabelBuildRequest(
                image=img, labels=inputs.labels, variants=inputs.variants
            ),
            thresholded=threshold.mask,
            distance_to_dilate=distance_to_dilate,
            regularization_factor=regularization_factor,
            watershed_backend_provider=watershed_backend_provider,
            distance_backend_provider=distance_backend_provider,
            propagation_backend_provider=propagation_backend_provider,
        ),
    ).segment()
    runtime_profiler.log(
        "iso_segment",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    object_labels = SecondaryObjectLabels.from_raw_labels(
        raw_labels,
        fill_holes=fill_holes,
        discard_edge_objects=discard_edge_objects,
        primary_labels=inputs.labels,
        morphology=morphology,
    )
    runtime_profiler.log(
        "iso_label_variants",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    secondary_output = SourceImageObjectLabelBuildRequest(
        image=image,
        labels=object_labels.segmented,
        variants={
            UneditedLabels: object_labels.unedited_segmented,
            SmallRemovedLabels: object_labels.small_removed_segmented,
        },
        declared_object_count=object_labels.object_count,
    ).payload()
    primary_secondary_relationship = object_label_parent_child_payload(
        primary_labels,
        secondary_output,
    )
    runtime_profiler.log(
        "iso_relationships",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    runtime_profiler.log(
        "iso_total",
        time.perf_counter() - profile_total_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    measurement_rows = (
        threshold.measurement_rows()
        if method.requires_threshold
        else MeasurementSparseColumnarRows.from_rows((), fields=())
    )
    return IdentifySecondaryObjectsExecution(
        image=img.astype(np.float32),
        measurement_rows=measurement_rows,
        primary_secondary_relationship=primary_secondary_relationship,
        secondary_output=secondary_output,
    )


@numpy(contract=Pure2DContract)
@special_inputs("primary_labels")
def identify_secondary_objects(
    image: ImagePayload,
    primary_labels: ObjectLabelValue,
    method: SecondaryMethod = SecondaryMethod.PROPAGATION,
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    threshold_smoothing_scale: float = 0.0,
    threshold_correction_factor: float = 1.0,
    threshold_min: float = 0.0,
    threshold_max: float = 1.0,
    manual_threshold: float = 0.0,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    adaptive_window_size: int = 10,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
    variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2.0,
    distance_to_dilate: int = 10,
    regularization_factor: float = 0.05,
    fill_holes: bool = True,
    discard_edge_objects: bool = False,
    watershed_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    distance_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    propagation_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IdentifySecondaryObjectsOutput:
    """Identify secondary objects without a replacement-primary output."""

    execution = _execute_identify_secondary_objects(
        image,
        primary_labels,
        method=method,
        threshold_scope=threshold_scope,
        threshold_method=threshold_method,
        threshold_smoothing_scale=threshold_smoothing_scale,
        threshold_correction_factor=threshold_correction_factor,
        threshold_min=threshold_min,
        threshold_max=threshold_max,
        manual_threshold=manual_threshold,
        otsu_class_count=otsu_class_count,
        assign_middle_to_foreground=assign_middle_to_foreground,
        log_transform=log_transform,
        adaptive_window_size=adaptive_window_size,
        lower_outlier_fraction=lower_outlier_fraction,
        upper_outlier_fraction=upper_outlier_fraction,
        averaging_method=averaging_method,
        variance_method=variance_method,
        number_of_deviations=number_of_deviations,
        distance_to_dilate=distance_to_dilate,
        regularization_factor=regularization_factor,
        fill_holes=fill_holes,
        discard_edge_objects=discard_edge_objects,
        watershed_backend_provider=watershed_backend_provider,
        morphology_backend_provider=morphology_backend_provider,
        distance_backend_provider=distance_backend_provider,
        propagation_backend_provider=propagation_backend_provider,
    )
    return (
        execution.image,
        execution.measurement_rows,
        execution.primary_secondary_relationship,
        execution.secondary_output,
    )


@numpy(contract=Pure2DContract)
@special_inputs("primary_labels")
def identify_secondary_objects_with_replacement_primary(
    image: ImagePayload,
    primary_labels: ObjectLabelValue,
    method: SecondaryMethod = SecondaryMethod.PROPAGATION,
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    threshold_smoothing_scale: float = 0.0,
    threshold_correction_factor: float = 1.0,
    threshold_min: float = 0.0,
    threshold_max: float = 1.0,
    manual_threshold: float = 0.0,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    adaptive_window_size: int = 10,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
    variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2.0,
    distance_to_dilate: int = 10,
    regularization_factor: float = 0.05,
    fill_holes: bool = True,
    discard_edge_objects: bool = True,
    watershed_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    distance_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    propagation_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IdentifySecondaryObjectsReplacementPrimaryOutput:
    """Execute the contract variant that emits replacement-primary artifacts."""

    execution = _execute_identify_secondary_objects(
        image,
        primary_labels,
        method=method,
        threshold_scope=threshold_scope,
        threshold_method=threshold_method,
        threshold_smoothing_scale=threshold_smoothing_scale,
        threshold_correction_factor=threshold_correction_factor,
        threshold_min=threshold_min,
        threshold_max=threshold_max,
        manual_threshold=manual_threshold,
        otsu_class_count=otsu_class_count,
        assign_middle_to_foreground=assign_middle_to_foreground,
        log_transform=log_transform,
        adaptive_window_size=adaptive_window_size,
        lower_outlier_fraction=lower_outlier_fraction,
        upper_outlier_fraction=upper_outlier_fraction,
        averaging_method=averaging_method,
        variance_method=variance_method,
        number_of_deviations=number_of_deviations,
        distance_to_dilate=distance_to_dilate,
        regularization_factor=regularization_factor,
        fill_holes=fill_holes,
        discard_edge_objects=discard_edge_objects,
        watershed_backend_provider=watershed_backend_provider,
        morphology_backend_provider=morphology_backend_provider,
        distance_backend_provider=distance_backend_provider,
        propagation_backend_provider=propagation_backend_provider,
    )
    replacement_primary_output = _replacement_primary_output_from_relationship(
        image,
        primary_labels,
        execution.primary_secondary_relationship,
    )
    primary_replacement_relationship = object_label_parent_child_payload(
        primary_labels,
        replacement_primary_output,
    )
    replacement_secondary_relationship = object_label_parent_child_payload(
        replacement_primary_output,
        execution.secondary_output,
    )
    return (
        execution.image,
        execution.measurement_rows,
        execution.primary_secondary_relationship,
        primary_replacement_relationship,
        replacement_secondary_relationship,
        execution.secondary_output,
        replacement_primary_output,
    )


@processing_prepare(identify_secondary_objects)
def _prepare_identify_secondary_objects() -> None:
    """Compile secondary-object threshold, distance, and propagation kernels."""
    SecondaryDistanceTransformBackendStrategy.prepare_registered_family()
    SecondaryPropagationBackendStrategy.prepare_registered_family()
    image = np.zeros((64, 64), dtype=np.float32)
    yy, xx = np.ogrid[:64, :64]
    image[(yy - 24) ** 2 + (xx - 24) ** 2 <= 18 * 18] = 0.7
    image[(yy - 40) ** 2 + (xx - 40) ** 2 <= 14 * 14] = 0.5
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[20:28, 20:28] = 1
    labels[36:44, 36:44] = 2
    primary_labels = SourceImageObjectLabelBuildRequest(
        image=image,
        labels=labels,
        declared_object_ids=(1, 2),
    ).payload()
    identify_secondary_objects.__wrapped__(
        image,
        primary_labels,
        method=SecondaryMethod.PROPAGATION,
        threshold_method=CellProfilerThresholdMethod.OTSU,
        threshold_smoothing_scale=1.3488,
        regularization_factor=0.05,
    )
    identify_secondary_objects.__wrapped__(
        image,
        primary_labels,
        method=SecondaryMethod.DISTANCE_B,
        threshold_method=CellProfilerThresholdMethod.OTSU,
        threshold_smoothing_scale=1.3488,
        distance_to_dilate=8,
    )
