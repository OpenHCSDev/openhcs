from __future__ import annotations
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import (
    SecondaryMethod,
    SecondarySegmentationRequest,
    SecondarySegmentationStrategy,
)

"""Secondary-object backend strategies for CellProfiler-compatible processing."""

import logging
import time
from dataclasses import dataclass
from typing import Callable, ClassVar, Tuple, TypeAlias

import numpy as np
from openhcs.utils.numba_runtime import njit
from python_introspect import set_signature_analysis_target

from openhcs.interop.cellprofiler.object_label_variants import (
    SmallRemovedLabels,
    UneditedLabels,
)
from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.artifacts.relations import (
    InputGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.callable.callable_decorators import processing_prepare
from openhcs.core.memory import numpy
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.pipeline.function_contracts import (
    special_inputs,
)
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.object_labels.runtime_object_label_building import (
    SourceImageObjectLabelBuildRequest,
)
from openhcs.core.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    object_label_parent_child_payload,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.module_object_artifact_declarations import (
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.measurement_recording import AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.object_input_policies import PrimaryObjectLabelInputPolicy
from openhcs.interop.cellprofiler.setting_names import (
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)

from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting


from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerAveragingMethod,
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    CellProfilerVarianceMethod,
    normalize_cellprofiler_image,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdMethod,
    CellProfilerThresholdScope,
    CellProfilerThresholdSettings,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import (
    CellProfilerThresholdRequest,
    unit_interval_scale_for_threshold_selection,
)
from openhcs.core.payload.runtime_image_values import ImagePayload

logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


@dataclass(frozen=True)
class SecondaryInputNormalization:
    """Normalize secondary-object image and primary-label inputs."""

    image: np.ndarray
    primary_labels: ObjectLabelValue

    def object_label_request(self) -> SourceImageObjectLabelBuildRequest:
        image = np.asarray(self.image)
        labels = object_label_dense_array(self.primary_labels, dtype=np.int32)
        unedited_labels = np.asarray(
            self.primary_labels.variant_data.labels_for_variant(UneditedLabels),
            dtype=np.int32,
        )
        if image.ndim != 2 or labels.ndim != 2 or unedited_labels.ndim != 2:
            raise ValueError(
                "IdentifySecondaryObjects requires runtime-projected 2-D image and label planes."
            )
        return SourceImageObjectLabelBuildRequest(
            image=image,
            labels=labels,
            variants={UneditedLabels: _secondary_seed_labels(labels, unedited_labels)},
        )


@dataclass(frozen=True)
class SecondaryObjectLabels:
    """CellProfiler object-container label variants for secondary objects."""

    segmented: np.ndarray
    unedited_segmented: np.ndarray
    small_removed_segmented: np.ndarray

    @classmethod
    def from_raw_labels(
        cls,
        labels: np.ndarray,
        *,
        fill_holes: bool,
        discard_edge_objects: bool,
        primary_labels: np.ndarray,
        morphology: MorphologyBackendStrategy,
    ) -> SecondaryObjectLabels:
        small_removed = labels
        if fill_holes and small_removed.max() > 0:
            small_removed = morphology.fill_labeled_holes(
                small_removed,
                mask=small_removed == 0,
            )
        segmented = _filter_labels(small_removed, primary_labels)
        if discard_edge_objects and segmented.max() > 0:
            segmented = _discard_edge_objects(segmented, morphology)
        segmented = segmented.astype(np.int32, copy=False)
        small_removed = small_removed.astype(np.int32, copy=False)
        return cls(
            segmented=segmented,
            unedited_segmented=small_removed,
            small_removed_segmented=small_removed,
        )

    @property
    def object_count(self) -> int:
        if not self.segmented.size:
            return 0
        return int(np.max(self.segmented))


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


class IdentifySecondaryObjectsReplacementPrimarySourceRelation(
    SourceStackLineageSourceRelation
):
    """Mark the replacement-primary output and its exact source object set."""

    relation_key: ClassVar[str] = (
        "identify_secondary_objects_replacement_primary_source"
    )
    source_artifact_type = ObjectLabelsArtifactType
    target_artifact_type = ObjectLabelsArtifactType

    def replacement_primary_source(self) -> ArtifactSpecRef:
        return self.source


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
    threshold = CellProfilerThresholdRequest(
        image=img,
        image_mask=input_mask,
        settings=CellProfilerThresholdSettings(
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
    raw_labels = SecondarySegmentationStrategy.for_enum_member(method).segment(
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


set_signature_analysis_target(
    identify_secondary_objects,
    _execute_identify_secondary_objects,
)
set_signature_analysis_target(
    identify_secondary_objects_with_replacement_primary,
    _execute_identify_secondary_objects,
)


class IdentifySecondaryObjectsModule(
    AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin,
    PrimaryObjectLabelInputPolicy,
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
    ThresholdSettingsModule,
):
    module_name = "IdentifySecondaryObjects"
    function_name = "identify_secondary_objects"
    function_variants = ("identify_secondary_objects_with_replacement_primary",)

    input_image_setting = "Select the input image"
    input_objects_setting = "Select the input objects"
    output_objects_setting = "Name the objects to be identified"
    method_setting = "Select the method to identify the secondary objects"
    distance_to_dilate_setting = (
        "Number of pixels by which to expand the primary objects"
    )
    regularization_factor_setting = "Regularization factor"
    fill_holes_setting = "Fill holes in identified objects?"
    discard_edge_objects_setting = (
        "Discard secondary objects touching the border of the image?"
    )
    discard_associated_primary_objects_setting = (
        "Discard the associated primary objects?"
    )
    replacement_primary_objects_setting = "Name the new primary objects"
    secondary_output_binding = SettingToKeywordBinding.output(
        output_objects_setting, ObjectLabelsArtifactType
    )
    replacement_primary_output_binding = SettingToKeywordBinding.output(
        replacement_primary_objects_setting, ObjectLabelsArtifactType
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.input(
            input_objects_setting,
            ObjectLabelsArtifactType,
            runtime_parameter_name="primary_labels",
        ),
        secondary_output_binding,
        replacement_primary_output_binding,
        SettingToKeywordBinding(method_setting, "method"),
        SettingToKeywordBinding(
            distance_to_dilate_setting,
            "distance_to_dilate",
        ),
        SettingToKeywordBinding(
            regularization_factor_setting,
            "regularization_factor",
        ),
        SettingToKeywordBinding(fill_holes_setting, "fill_holes"),
        SettingToKeywordBinding(
            discard_edge_objects_setting,
            "discard_edge_objects",
        ),
    )
    ignored_settings = (discard_associated_primary_objects_setting,)

    @classmethod
    def threshold_measurement_object_name(cls, request) -> str:
        """Qualify threshold rows by the secondary output declaration."""

        secondary_outputs = tuple(
            spec
            for spec in request.callable_contract.artifact_outputs.of_artifact_type(
                ObjectLabelsArtifactType
            )
            if not any(
                relation.replacement_primary_source() is not None
                for relation in spec.relations
            )
        )
        if len(secondary_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one secondary object output, "
                f"got {[spec.name for spec in secondary_outputs]!r}."
            )
        return secondary_outputs[0].name

    @classmethod
    def replacement_primary_output_active(cls, module: ModuleBlock) -> bool:
        """Return the one declaration-owned replacement-primary condition."""

        discard_edge_value = cls.setting_value(
            module,
            cls.discard_edge_objects_setting,
        )
        discard_primary_value = cls.setting_value(
            module,
            cls.discard_associated_primary_objects_setting,
        )
        return (
            discard_edge_value is not None
            and discard_primary_value is not None
            and parse_cellprofiler_bool(discard_edge_value)
            and parse_cellprofiler_bool(discard_primary_value)
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        """Expose replacement primaries only for the active module topology."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None or cls.replacement_primary_output_active(module):
            return bindings
        return tuple(
            binding
            for binding in bindings
            if binding is not cls.replacement_primary_output_binding
        )

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the callable from the module-owned replacement-primary setting."""

        del contract, source_bindings
        if cls.replacement_primary_output_active(module):
            return cls.require_callable(cls.function_variants[0])
        return cls.require_callable()

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Reconstruct replacement-primary topology from the explicit callable."""


        setting_key = cls.normalize_setting_name(
            cls.discard_associated_primary_objects_setting
        )
        own_records = (
            (
                ModuleSetting(
                    cls.discard_associated_primary_objects_setting,
                    "Yes",
                ),
            )
            if invocation.contract.function_name == cls.function_variants[0]
            and setting_key
            not in cls._normalized_record_setting_names(existing_records)
            else ()
        )
        return (
            *own_records,
            *super()._derived_identity_setting_records(
                invocation=invocation,
                block_position=block_position,
                existing_records=(*existing_records, *own_records),
                step_context=step_context,
            ),
        )

    @staticmethod
    def segmentation_inputs(
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ArtifactSpec]:
        """Return primary-object and image inputs from their nominal kinds."""

        object_inputs = artifact_inputs.for_artifact_type(
            ObjectLabelsArtifactType
        ).specs
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if len(object_inputs) != 1 or len(image_inputs) != 1:
            raise ValueError(
                "IdentifySecondaryObjects requires one object and one image input, "
                f"got objects={object_inputs!r}, images={image_inputs!r}."
            )
        return object_inputs[0], image_inputs[0]

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        object_input, image_input = cls.segmentation_inputs(inputs)
        projected_object_input = object_input.with_group_scope_relation(
            InputGroupLineageSourceRelation(source=image_input.ref())
        )
        return tuple(
            projected_object_input if spec.ref() == object_input.ref() else spec
            for spec in inputs.specs
        )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        object_input, image_input = cls.segmentation_inputs(artifact_inputs)
        replacement_primary_active = cls.replacement_primary_output_active(module)
        output_name = required_setting_value(module, cls.output_objects_setting)
        output_objects = ArtifactSpec.output(
            output_name,
            ObjectLabelsArtifactType,
            relations=(SourceStackLineageSourceRelation(source=image_input.ref()),),
        )
        replacement_primary_objects = (
            ArtifactSpec.output(
                required_setting_value(
                    module,
                    cls.replacement_primary_objects_setting,
                ),
                ObjectLabelsArtifactType,
                relations=(
                    IdentifySecondaryObjectsReplacementPrimarySourceRelation(
                        source=object_input.ref()
                    ),
                ),
            )
            if replacement_primary_active
            else None
        )
        relationship_outputs = [
            cls.parent_child_relationship_output_artifact(
                module,
                step_context=step_context,
                parent=object_input,
                child=output_objects,
                lineage_source=image_input,
            )
        ]
        if replacement_primary_objects is not None:
            relationship_outputs.extend(
                (
                    cls.parent_child_relationship_output_artifact(
                        module,
                        step_context=step_context,
                        parent=object_input,
                        child=replacement_primary_objects,
                        lineage_source=image_input,
                    ),
                    cls.parent_child_relationship_output_artifact(
                        module,
                        step_context=step_context,
                        parent=replacement_primary_objects,
                        child=output_objects,
                        lineage_source=image_input,
                    ),
                )
            )
        inherited_outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        outputs = [
            *inherited_outputs,
            *relationship_outputs,
            output_objects,
        ]
        if replacement_primary_objects is not None:
            outputs.append(replacement_primary_objects)
        return tuple(outputs)


@processing_prepare(identify_secondary_objects)
def _prepare_identify_secondary_objects() -> None:
    """Compile secondary-object threshold, distance, and propagation kernels."""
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

