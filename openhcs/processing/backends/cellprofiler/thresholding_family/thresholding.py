"""Threshold diagnostic backends for CellProfiler-compatible processing."""

from __future__ import annotations

import logging

import numpy as np
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.payload_relations import ImageMeasurementSubjectRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.axes.axis_declarations import Axis
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_execution_modes import (
    FullStackExecution,
    ImagePayloadExecutionMode,
    NaturalExecution,
)
from arraypipe.payload.image_mask_domain import image_intensity_scale_for_dtype
from arraypipe.payload.runtime_image_values import ImagePayload, ImagePayloadMetadata
from arraypipe.pipeline.function_contracts import runtime_bound_parameters
from arraypipe.steps.function_runtime import RuntimeCallableKwargs

from arraypipe.artifacts.relations import ArtifactSpecRelation
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    ProducedImagePayloadMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    normalize_cellprofiler_setting_name,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_application import (
    CellProfilerThresholdRequest,
    ThresholdSmoothingBackendStrategy,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_modules import (
    ProducedImageThresholdMeasurementRecordRowsMixin,
    ThresholdSettingsModule,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_diagnostics import ThresholdDiagnosticsBackendStrategy
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitive_backends import ThresholdPrimitiveBackendStrategy
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    MAX_THRESHOLD_SELECTION_UNIT_INTERVAL_SCALE,
    Assignment,
    AveragingMethod,
    CellProfilerAveragingMethod,
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    CellProfilerVarianceMethod,
    VarianceMethod,
    _ThresholdEmbeddedMaskRuntimeParameter,
)

from openhcs.interop.cellprofiler.image_normalization import (
    normalize_cellprofiler_image_payload,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
    CellProfilerThresholdSettings,
    RobustBackgroundThresholdSettings,
    ThresholdMethod,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdScope,
    ThresholdScope,
)

logger = logging.getLogger(__name__)


def unit_interval_scale_for_threshold_selection(
    image_data: np.ndarray, metadata: ImagePayloadMetadata
) -> int | None:
    """Return one consistent unit-interval source codebook scale."""
    image_array = np.asarray(image_data)
    dtype_scale = (
        image_intensity_scale_for_dtype(image_array.dtype)
        if np.issubdtype(image_array.dtype, np.integer)
        else None
    )
    source_intensity_scales = tuple(
        metadata.intensity_scale_for_source_plane(plane_index)
        for plane_index in range(metadata.source_plane_metadata_count)
    )
    source_dtype_scales = tuple(
        image_intensity_scale_for_dtype(
            metadata.for_source_plane(plane_index).source_dtype
        )
        for plane_index in range(metadata.source_plane_metadata_count)
    )
    candidates: set[int] = set()
    for scale in (
        metadata.common_unit_interval_intensity_scale(),
        *source_intensity_scales,
        *source_dtype_scales,
        dtype_scale,
    ):
        if scale is None:
            continue
        integer_scale = int(scale)
        if float(scale) != float(integer_scale):
            continue
        if _threshold_selection_scale_is_supported(integer_scale):
            candidates.add(integer_scale)
    if len(candidates) != 1:
        return None
    return candidates.pop()


def _threshold_selection_scale_is_supported(scale: int) -> bool:
    """Return whether dense unit-interval threshold selection supports ``scale``."""
    return 1 < scale <= MAX_THRESHOLD_SELECTION_UNIT_INTERVAL_SCALE


def get_threshold_robust_background(
    image: np.ndarray,
    *,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: CellProfilerAveragingMethod = CellProfilerAveragingMethod.MEAN,
    variance_method: CellProfilerVarianceMethod = CellProfilerVarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2,
) -> float:
    return RobustBackgroundThresholdSettings.from_values(
        lower_outlier_fraction=lower_outlier_fraction,
        upper_outlier_fraction=upper_outlier_fraction,
        averaging_method=averaging_method,
        variance_method=variance_method,
        number_of_deviations=number_of_deviations,
    ).threshold(image)


def cellprofiler_threshold(
    image: np.ndarray,
    *,
    use_advanced_settings: bool,
    threshold_scope: CellProfilerThresholdScope,
    threshold_method: CellProfilerThresholdMethod,
    otsu_class_count: CellProfilerOtsuMethod,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
    log_transform: bool,
    threshold_correction_factor: float,
    threshold_min: float,
    threshold_max: float,
    threshold_smoothing_scale: float,
    adaptive_window_size: int,
    lower_outlier_fraction: float,
    upper_outlier_fraction: float,
    averaging_method: CellProfilerAveragingMethod,
    variance_method: CellProfilerVarianceMethod,
    number_of_deviations: float,
    manual_threshold: float,
    mask: np.ndarray | None = None,
    smooth_threshold_application: bool = True,
    proven_unit_interval_scale: int | None = None,
) -> tuple[np.ndarray, float, float]:
    """Apply CellProfiler threshold semantics without a CP workspace."""
    computed = CellProfilerThresholdRequest.for_image(
        image,
        CellProfilerThresholdSettings.from_options(
            use_advanced_settings=use_advanced_settings,
            threshold_scope=threshold_scope,
            threshold_method=threshold_method,
            threshold_correction_factor=threshold_correction_factor,
            threshold_min=threshold_min,
            threshold_max=threshold_max,
            threshold_smoothing_scale=threshold_smoothing_scale,
            otsu_class_count=otsu_class_count,
            assign_middle_to_foreground=assign_middle_to_foreground,
            log_transform=log_transform,
            adaptive_window_size=adaptive_window_size,
            lower_outlier_fraction=lower_outlier_fraction,
            upper_outlier_fraction=upper_outlier_fraction,
            averaging_method=averaging_method,
            variance_method=variance_method,
            number_of_deviations=number_of_deviations,
            manual_threshold=manual_threshold,
            smooth_threshold_application=smooth_threshold_application,
        ),
        image_mask=mask,
        proven_unit_interval_scale=proven_unit_interval_scale,
    )._compute_threshold()
    return (computed.mask, computed.final_threshold, computed.original_threshold)


@runtime_bound_parameters(_ThresholdEmbeddedMaskRuntimeParameter)
@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=Pure2DContract)
def threshold(
    image: ImagePayload,
    mask: np.ndarray | None = None,
    threshold_scope: ThresholdScope = ThresholdScope.GLOBAL,
    threshold_method: ThresholdMethod = ThresholdMethod.OTSU,
    assign_middle_to_foreground: Assignment = Assignment.FOREGROUND,
    log_transform: bool = False,
    threshold_correction_factor: float = 1.0,
    threshold_min: float = 0.0,
    threshold_max: float = 1.0,
    window_size: int = 50,
    smoothing: float = 0.0,
    lower_outlier_fraction: float = 0.05,
    upper_outlier_fraction: float = 0.05,
    averaging_method: AveragingMethod = AveragingMethod.MEAN,
    variance_method: VarianceMethod = VarianceMethod.STANDARD_DEVIATION,
    number_of_deviations: float = 2.0,
    predefined_threshold: float | None = None,
    automatic: bool = False,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    use_advanced_settings: bool = True,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Apply CP-compatible thresholding and emit the module measurement row.

    Args:
        mask: Optional boolean region restricting threshold estimation and output.
        threshold_min: Lowest permitted final threshold in normalized intensity
            units.
        threshold_max: Highest permitted final threshold in normalized intensity
            units.
        window_size: Adaptive-threshold neighborhood width in pixels.
        smoothing: Gaussian smoothing scale in pixels applied during thresholding.
        predefined_threshold: Fixed normalized threshold; providing a value selects
            manual thresholding.
        automatic: Use the CellProfiler automatic global minimum-cross-entropy
            preset.
        use_advanced_settings: Honor the explicit method, scope, smoothing, and
            correction controls instead of the simplified Threshold defaults.
    """
    source_payload = normalize_cellprofiler_image_payload(
        image,
        dtype=np.float32,
    )
    image = np.asarray(source_payload.data, dtype=np.float32)
    metadata = source_payload.metadata
    projected_mask = source_payload.mask_for_data(image, mask=mask)
    mask = None if projected_mask is None else np.asarray(projected_mask, dtype=bool)
    proven_unit_interval_scale = unit_interval_scale_for_threshold_selection(
        image, metadata
    )
    settings = CellProfilerThresholdSettings.from_options(
        use_advanced_settings=use_advanced_settings,
        threshold_scope=threshold_scope,
        threshold_method=threshold_method,
        otsu_class_count=otsu_class_count,
        assign_middle_to_foreground=assign_middle_to_foreground,
        log_transform=log_transform,
        threshold_correction_factor=threshold_correction_factor,
        threshold_min=threshold_min,
        threshold_max=threshold_max,
        threshold_smoothing_scale=smoothing,
        adaptive_window_size=window_size,
        lower_outlier_fraction=lower_outlier_fraction,
        upper_outlier_fraction=upper_outlier_fraction,
        averaging_method=averaging_method,
        variance_method=variance_method,
        number_of_deviations=number_of_deviations,
        manual_threshold=0.0,
        smooth_threshold_application=True,
    ).with_threshold_module_controls(
        automatic=automatic, predefined_threshold=predefined_threshold
    )
    threshold_result = CellProfilerThresholdRequest.for_image(
        image,
        settings,
        image_mask=mask,
        proven_unit_interval_scale=proven_unit_interval_scale,
    ).calculate()
    output_image = (
        source_payload.metadata
        .without_unit_interval_intensity_scale()
        .payload_with(threshold_result.mask.astype(np.float32), mask)
    )
    return (
        output_image,
        threshold_result.measurement_rows(),
    )


def prepare_threshold() -> None:
    """Warm threshold backend strategy families before timed execution."""
    ThresholdSmoothingBackendStrategy.prepare_registered_family()
    ThresholdDiagnosticsBackendStrategy.prepare_registered_family()
    ThresholdPrimitiveBackendStrategy.prepare_registered_family()


threshold.__arraypipe_prepare__ = prepare_threshold


class ThresholdModule(
    ProducedImageThresholdMeasurementRecordRowsMixin,
    NoObjectNameMeasurementRecordMixin,
    ProducedImagePayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    ThresholdSettingsModule,
):
    module_name = "Threshold"
    function_name = "threshold"
    measurement_category_prefixes = (("threshold",),)
    measurement_feature_part_rewrites = {
        ("otsu",): ("threshold", "otsu"),
    }
    output_image_binding = SettingToKeywordBinding.output(
        "Name the output image",
        ImageArtifactType,
    )
    setting_bindings = (
        SettingToKeywordBinding.input("Select the input image", ImageArtifactType),
        output_image_binding,
    )
    threshold_parameter_aliases = {
        "threshold_smoothing_scale": "smoothing",
        "adaptive_window_size": "window_size",
    }

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Declare that Threshold measurements are qualified by its image output."""

        output_names = cls.artifact_names_for_binding(
            module,
            cls.output_image_binding,
        )
        if len(output_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one image output identity, "
                f"got {output_names!r}."
            )
        output_spec = ArtifactSpec.output(
            output_names[0],
            cls.output_image_binding.require_artifact_type(),
        )
        return (
            *super().measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
            ImageMeasurementSubjectRelation(source=output_spec.ref()),
        )

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        """Execute CP volumetric thresholding only over a declared Z stack."""

        del cls, image, kwargs
        if any(axis.is_stack_axis() for axis in variable_components):
            return default

        return NaturalExecution

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        kwargs = dict(bound.kwargs)
        for source_name, target_name in cls.threshold_parameter_aliases.items():
            if source_name in kwargs:
                kwargs[target_name] = kwargs.pop(source_name)
        manual_threshold = kwargs.pop("manual_threshold", None)
        if (
            manual_threshold is not None
            and normalize_cellprofiler_setting_name(kwargs.get("threshold_method", ""))
            == "manual"
        ):
            kwargs["predefined_threshold"] = manual_threshold
        return BoundModuleSettings(
            kwargs,
            bound.unmapped_kwargs,
            bound.setting_coverage,
        )


