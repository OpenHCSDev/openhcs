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
from typing import Tuple, TypeAlias
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import (
    SecondaryMethod,
    SecondarySegmentationRequest,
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
from arraypipe.util.numba_runtime import njit
from dataclasses import dataclass


def normalize_secondary_inputs(
    image: np.ndarray,
    primary_labels: ObjectLabelValue,
) -> SourceImageObjectLabelBuildRequest:
    """Normalize secondary-object image and primary-label inputs."""
    image_array = np.asarray(image)
    labels = object_label_dense_array(primary_labels, dtype=np.int32)
    unedited_labels = np.asarray(
        primary_labels.variant_data.labels_for_variant(UneditedLabels),
        dtype=np.int32,
    )
    if any(arr.ndim != 2 for arr in (image_array, labels, unedited_labels)):
        raise ValueError(
            "IdentifySecondaryObjects requires runtime-projected 2-D image and label planes."
        )
    return SourceImageObjectLabelBuildRequest(
        image=image_array,
        labels=labels,
        variants={UneditedLabels: _secondary_seed_labels(labels, unedited_labels)},
    )

def filter_secondary_object_labels(
    labels: np.ndarray,
    *,
    fill_holes: bool,
    discard_edge_objects: bool,
    primary_labels: np.ndarray,
    morphology: MorphologyBackendStrategy,
) -> tuple[np.ndarray, np.ndarray]:
    """Return filtered segmented and small-removed secondary object label arrays."""
    small_removed = labels
    if fill_holes and small_removed.max() > 0:
        small_removed = morphology.fill_labeled_holes(
            small_removed,
            mask=small_removed == 0,
        )
    segmented = _filter_labels(small_removed, primary_labels)
    if discard_edge_objects and segmented.max() > 0:
        segmented = _discard_edge_objects(segmented, morphology)
    return (
        segmented.astype(np.int32, copy=False),
        small_removed.astype(np.int32, copy=False),
    )

def _secondary_seed_labels(
    final_labels: np.ndarray, unedited_labels: np.ndarray
) -> np.ndarray:
    """Match CellProfiler's secondary-object seed contract.

    CellProfiler seeds secondary segmentation from unedited primary labels, but
    removes rejected non-edge labels. Edge-touching rejected labels remain so
    they can constrain propagated secondary boundaries without becoming accepted
    parent objects.
    """
    labels_in = np.asarray(unedited_labels, dtype=np.int32).copy()
    if labels_in.size == 0 or labels_in.max() <= 0:
        return labels_in
    final = np.asarray(final_labels, dtype=np.int32)
    if final.shape != labels_in.shape:
        raise ValueError(
            "Secondary seed labels must share one explicitly aligned spatial "
            f"domain; got final={final.shape!r}, unedited={labels_in.shape!r}."
        )
    edge_labels = np.unique(
        np.concatenate(
            (labels_in[0, :], labels_in[-1, :], labels_in[:, 0], labels_in[:, -1])
        )
    )
    is_touching_lookup = np.zeros(int(labels_in.max()) + 1, dtype=bool)
    is_touching_lookup[edge_labels.astype(int)] = True
    return _secondary_seed_label_filter_numba(
        np.ascontiguousarray(labels_in, dtype=np.int32),
        np.ascontiguousarray(final, dtype=np.int32),
        is_touching_lookup,
    )

@njit(cache=True)
def _secondary_seed_label_filter_numba(
    unedited_labels: np.ndarray, final_labels: np.ndarray, is_touching_edge: np.ndarray
) -> np.ndarray:
    output = unedited_labels.copy()
    flat_unedited = unedited_labels.ravel()
    flat_final = final_labels.ravel()
    output_flat = output.ravel()
    for index in range(flat_unedited.size):
        unedited_label = int(flat_unedited[index])
        if (
            unedited_label > 0
            and not is_touching_edge[unedited_label]
            and int(flat_final[index]) == 0
        ):
            output_flat[index] = 0
    return output

def _filter_labels(labels_out: np.ndarray, primary_labels: np.ndarray) -> np.ndarray:
    """Keep secondary labels associated with accepted primary labels."""
    max_out = int(np.max(labels_out))
    if max_out <= 0:
        return labels_out.copy()
    if primary_labels.shape != labels_out.shape:
        raise ValueError(
            "Secondary and primary labels must share one explicitly aligned "
            f"spatial domain; got secondary={labels_out.shape!r}, "
            f"primary={primary_labels.shape!r}."
        )
    return _filter_labels_numba(
        np.ascontiguousarray(labels_out, dtype=np.int32),
        np.ascontiguousarray(primary_labels, dtype=np.int32),
        max_out,
    )

@njit(cache=True)
def _filter_labels_numba(
    labels_out: np.ndarray, aligned_primary: np.ndarray, max_out: int
) -> np.ndarray:
    lookup = np.zeros(max_out + 1, dtype=np.int32)
    labels_flat = labels_out.ravel()
    primary_flat = aligned_primary.ravel()
    for index in range(labels_flat.size):
        label = int(labels_flat[index])
        if label <= 0:
            continue
        primary_label = int(primary_flat[index])
        if primary_label > lookup[label]:
            lookup[label] = primary_label
    lookup[0] = 0
    filtered = np.empty(labels_out.shape, dtype=np.int32)
    filtered_flat = filtered.ravel()
    for index in range(labels_flat.size):
        filtered_flat[index] = lookup[int(labels_flat[index])]
    return filtered

def _discard_edge_objects(
    labels: np.ndarray, morphology: MorphologyBackendStrategy
) -> np.ndarray:
    edge_labels = np.unique(
        np.concatenate([labels[0, :], labels[-1, :], labels[:, 0], labels[:, -1]])
    )
    labels_out = labels.copy()
    for edge_label in edge_labels:
        if edge_label > 0:
            labels_out[labels_out == edge_label] = 0
    if labels_out.max() == 0:
        return labels_out
    relabeled, _count = morphology.relabel_sequential(labels_out)
    return relabeled.astype(np.int32, copy=False)

IdentifySecondaryObjectsOutput: TypeAlias = Tuple[
    np.ndarray,
    ColumnarRows,
    DirectedObjectRelationshipPayload,
    ObjectLabelValue,
]

IdentifySecondaryObjectsReplacementPrimaryOutput: TypeAlias = Tuple[
    np.ndarray,
    ColumnarRows,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    ObjectLabelValue,
    ObjectLabelValue,
]

@dataclass(frozen=True)
class IdentifySecondaryObjectsExecution:
    """Typed result shared by the two exact public output ABIs."""

    image: np.ndarray
    measurement_rows: ColumnarRows
    primary_secondary_relationship: DirectedObjectRelationshipPayload
    secondary_output: ObjectLabelValue

def _replacement_primary_output_from_relationship(
    image: np.ndarray,
    primary_labels: ObjectLabelValue,
    primary_secondary_relationship: DirectedObjectRelationshipPayload,
) -> ObjectLabelValue:
    """Return retained primary labels in the secondary object's ID domain."""

    primary_array = object_label_dense_array(primary_labels, dtype=np.int32)
    max_primary_id = int(np.max(primary_array)) if primary_array.size else 0
    secondary_id_by_primary_id = np.zeros(max_primary_id + 1, dtype=np.int32)
    for primary_id, secondary_id in zip(
        primary_secondary_relationship.source_ids,
        primary_secondary_relationship.target_ids,
        strict=True,
    ):
        if primary_id <= 0 or primary_id > max_primary_id or secondary_id <= 0:
            raise ValueError(
                "IdentifySecondaryObjects replacement-primary relationship contains "
                f"an invalid ID pair {(primary_id, secondary_id)!r}."
            )
        previous_secondary_id = int(secondary_id_by_primary_id[primary_id])
        if previous_secondary_id not in (0, secondary_id):
            raise ValueError(
                "IdentifySecondaryObjects replacement-primary relationship maps "
                f"primary object {primary_id} to multiple secondary objects."
            )
        secondary_id_by_primary_id[primary_id] = secondary_id

    replacement_labels = secondary_id_by_primary_id[primary_array]
    variants = primary_labels.variant_data
    declared_ids = tuple(dict.fromkeys(primary_secondary_relationship.target_ids))
    return SourceImageObjectLabelBuildRequest(
        image=image,
        labels=replacement_labels,
        variants=variants.variants,
        declared_object_ids=declared_ids,
        parent_image_source_voxel_spacing=(
            primary_labels.parent_image_source_voxel_spacing
        ),
    ).payload()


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
    inputs = normalize_secondary_inputs(raw_image_data, primary_labels)
    img = normalize_cellprofiler_image(np.asarray(inputs.image))
    runtime_profiler.log(
        "iso_prepare_inputs",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    threshold = CellProfilerThresholdRequest(
        img,
        CellProfilerThresholdSettings(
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
    raw_labels = method.segment(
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
        )
    )
    runtime_profiler.log(
        "iso_segment",
        time.perf_counter() - phase_started_at,
        function="identify_secondary_objects",
        method=method.value,
    )
    phase_started_at = time.perf_counter()
    segmented_labels, small_removed_labels = filter_secondary_object_labels(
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
        labels=segmented_labels,
        variants={
            UneditedLabels: small_removed_labels,
            SmallRemovedLabels: small_removed_labels,
        },
        declared_object_count=int(np.max(segmented_labels)) if segmented_labels.size else 0,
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
