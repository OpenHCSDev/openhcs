from __future__ import annotations
from openhcs.processing.backends.cellprofiler.segmentation.secondary_label_filters import (
    IdentifySecondaryObjectsExecution,
    IdentifySecondaryObjectsOutput,
    IdentifySecondaryObjectsReplacementPrimaryOutput,
    SecondaryInputNormalization,
    SecondaryObjectLabels,
    _replacement_primary_output_from_relationship,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_backends import (
    SecondaryDistanceTransformBackendStrategy,
    SecondaryPropagationBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.segmentation.secondary_strategies import (
    SecondaryMethod,
    SecondarySegmentationRequest,
    SecondarySegmentationStrategy,
)

"""Secondary-object backend strategies for CellProfiler-compatible processing."""

import logging
import time
from typing import Callable, ClassVar

import numpy as np
from python_introspect import set_signature_analysis_target

from openhcs.interop.cellprofiler.object_label_variants import (
    SmallRemovedLabels,
    UneditedLabels,
)
from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import (
    InputGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.memory import numpy
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.pipeline.function_contracts import special_inputs
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.object_labels.runtime_object_label_building import SourceImageObjectLabelBuildRequest
from arraypipe.object_labels.relationship_payload_strategies import object_label_parent_child_payload
from openhcs.interop.cellprofiler.module_object_lineage_declarations import ParentChildLineageArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import AnswerClearSourceWhenRowsDeclareObjectNameCurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.object_input_policies import PrimaryObjectLabelInputPolicy
from openhcs.interop.cellprofiler.setting_names import (
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from arraypipe.callable.processing_contracts import Pure2DContract

from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting


from openhcs.processing.backends.cellprofiler.shared._backend import (
    BackendProviderInput,
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
)
from arraypipe.payload.runtime_profile import RuntimeProfiler
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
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
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    OutputObjectThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_application import CellProfilerThresholdRequest
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding import unit_interval_scale_for_threshold_selection
from arraypipe.payload.runtime_image_values import ImagePayload

logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)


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
        owned_objects = tuple(
            spec for spec in (output_objects, replacement_primary_objects) if spec is not None
        )
        return (
            *cls.outputs_not_redeclared(
                inherited_outputs, (spec.ref() for spec in owned_objects)
            ),
            *relationship_outputs,
            *owned_objects,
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

