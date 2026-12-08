"""Illumination backends for CellProfiler-compatible processing."""

from __future__ import annotations
from openhcs.core.callable.callable_decorators import processing_prepare
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule

from abc import ABC, abstractmethod
from dataclasses import dataclass, field, replace
from enum import Enum
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
import logging
import time
from typing import Any, ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta
from openhcs.processing.backends.cellprofiler.enhancement.illumination_convex_hull import ConvexHullSmoothingBackendStrategy
from openhcs.processing.backends.cellprofiler.enhancement.illumination_polynomial import (
    fit_polynomial_surface_masked,
    fit_polynomial_surface_unmasked,
)
from openhcs.processing.backends.cellprofiler.enhancement.illumination_rank_median_numba import (
    _rank_median_codes_2d_sliding_histogram_numba,
    _rank_median_fft_zero_mask_candidate,
    _rank_median_global_minimum_is_majority_everywhere_numba,
    _rank_median_small_codes_2d_sliding_histogram_numba,
    _rank_median_small_codes_exact_mask_runs_numba,
    _rank_median_small_codes_minimum_majority_hybrid_numba,
    _rank_median_uint16_2d_sliding_histogram_numba,
    _rank_median_zero_exact_mask_fft,
)
from openhcs.processing.backends.cellprofiler.image_processing.smoothing import MaskedLinearFilterRequest
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    BackendProviderSelectionInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyBackend,
    MethodKeyedStrategy,
    NativeNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import (
    capture_array_fixture,
    capture_enabled,
)

from openhcs.core.payload.aligned_image_payload import (
    FullStackExecution,
    ImagePayloadExecutionMode,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.relations import (
    GroupLineageSourceRelation,
    InputStackBroadcastSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import special_inputs
from metaclass_registry.strategies import EnumKeyedStrategyMixin
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
    project_image_mask_to_data_domain,
)
from openhcs.core.steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    PreservesMainFlowOutputModule,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_settings import BoundModuleSettings
from openhcs.interop.cellprofiler.parser import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
)
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.callable.function_patterns import FunctionInvocationKey
class IntensityChoice(Enum):
    """CellProfiler CorrectIlluminationCalculate intensity source."""

    REGULAR = "regular"
    BACKGROUND = "background"

class SmoothingMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler CorrectIlluminationCalculate smoothing method."""

    NONE = "none"
    CONVEX_HULL = "convex_hull"
    FIT_POLYNOMIAL = "fit_polynomial"
    MEDIAN_FILTER = "median_filter"
    GAUSSIAN_FILTER = "gaussian_filter"
    TO_AVERAGE = "to_average"
    SPLINES = "splines"

SmoothingMethod.NONE.cellprofiler_literals = ("No smoothing",)

class FilterSizeMethod(Enum):
    """CellProfiler CorrectIlluminationCalculate filter-size mode."""

    AUTOMATIC = "automatic"
    OBJECT_SIZE = "object_size"
    MANUALLY = "manually"

class RescaleOption(Enum):
    """CellProfiler CorrectIlluminationCalculate output rescale mode."""

    YES = "yes"
    NO = "no"
    MEDIAN = "median"

    def rescale_image(
        self,
        pixel_data: np.ndarray,
        mask: np.ndarray | None,
    ) -> np.ndarray:
        if self is RescaleOption.NO:
            return pixel_data
        projected_mask = project_image_mask_to_data_domain(mask, pixel_data)
        if projected_mask is not None:
            sorted_data = pixel_data[(pixel_data > 0) & projected_mask]
        else:
            sorted_data = pixel_data[pixel_data > 0]
        if sorted_data.size == 0:
            return pixel_data
        if self is RescaleOption.YES:
            idx = int(len(sorted_data) * ROBUST_FACTOR)
            robust_minimum = np.partition(sorted_data, idx)[idx]
            result = pixel_data.copy()
            result[result < robust_minimum] = robust_minimum
            return result / robust_minimum if robust_minimum != 0 else result
        idx = len(sorted_data) // 2
        robust_minimum = np.partition(sorted_data, idx)[idx]
        result = pixel_data.copy()
        return result / robust_minimum if robust_minimum != 0 else result

class SplineBgMode(Enum):
    """CellProfiler CorrectIlluminationCalculate spline background mode."""

    AUTO = "auto"
    DARK = "dark"
    BRIGHT = "bright"
    GRAY = "gray"

class CalculationScope(Enum):
    """CellProfiler CorrectIlluminationCalculate image aggregation scope."""

    EACH = "each"
    ALL_FIRST_CYCLE = "all_first_cycle"
    ALL_ACROSS_CYCLES = "all_across_cycles"

    @property
    def uses_all_images(self) -> bool:
        return self is not CalculationScope.EACH

    def spatial_shape(self, shape: tuple[int, ...]) -> tuple[int, ...]:
        if self is not CalculationScope.EACH:
            return tuple(shape[1:])
        return tuple(shape)

    def slice_mask(self, mask: np.ndarray, slice_index: int) -> np.ndarray:
        if self is CalculationScope.EACH:
            raise ValueError(
                "Illumination stack-mask projection requires an all-images "
                "calculation scope."
            )
        return np.asarray(mask[slice_index], dtype=bool)

    def output_mask(self, mask: np.ndarray) -> np.ndarray:
        if self is not CalculationScope.EACH:
            return np.any(mask, axis=0)
        return mask

    def compute_average_image(
        self, request: IlluminationCalculationRequest
    ) -> np.ndarray:
        if self is CalculationScope.EACH:
            return request.preprocess_for_averaging()
        if request.image_data.shape[0] == 0:
            raise ValueError(
                "All-image illumination calculation requires at least one image."
            )
        averaged_inputs = [
            request.for_stack_slice(slice_index).preprocess_for_averaging()
            for slice_index in range(request.image_data.shape[0])
        ]
        return np.mean(np.stack(averaged_inputs, axis=0), axis=0)

class IlluminationCorrectionMethod(Enum):
    DIVIDE = "divide"
    SUBTRACT = "subtract"

class CorrectIlluminationApplyModule(
    ValidatedHighConfidenceModule, CellProfilerModule,
):
    module_name = "CorrectIlluminationApply"
    function_name = "correct_illumination_apply"

    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    illumination_function_setting = "Select the illumination function"
    method_setting = "Select how the illumination function is applied"
    truncate_low_setting = "Set output image values less than 0 equal to 0?"
    truncate_high_setting = "Set output image values greater than 1 equal to 1?"
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    illumination_function_binding = SettingToKeywordBinding.input(
        illumination_function_setting,
        ImageArtifactType,
        runtime_parameter_name="illumination_function",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        illumination_function_binding,
        output_image_binding,
        SettingToKeywordBinding(
            method_setting,
            "method",
            cellprofiler_enum_setting_parser(IlluminationCorrectionMethod),
        ),
        SettingToKeywordBinding(
            truncate_low_setting,
            "truncate_low",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            truncate_high_setting,
            "truncate_high",
            parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        image_names = setting_values(module, cls.input_image_setting)
        illumination_names = setting_values(
            module,
            cls.illumination_function_setting,
        )
        if not illumination_names:
            return inputs.specs
        if len(image_names) != len(illumination_names):
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires one "
                "illumination function for each input image."
            )
        related_inputs = ArtifactSpecCollection(
            illumination.with_group_scope_relation(
                InputStackBroadcastSourceRelation(source=image.ref()),
            )
            for image_name, illumination_name in zip(
                image_names,
                illumination_names,
                strict=True,
            )
            for image in (
                inputs.require_by_name_and_artifact_type(
                    image_name,
                    ImageArtifactType,
                ),
            )
            for illumination in (
                inputs.require_by_name_and_artifact_type(
                    illumination_name,
                    ImageArtifactType,
                ),
            )
            if illumination.ref() != image.ref()
        ).unique(conflict_context="illumination stack-broadcast input")
        replacements = {spec.ref(): spec for spec in related_inputs}
        return tuple(replacements.get(spec.ref(), spec) for spec in inputs.specs)

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        del (
            invocation_key,
            step_context,
            binding,
        )
        image_names = setting_values(module, cls.input_image_setting)
        if not image_names or output_position >= len(image_names):
            raise ValueError(
                f"Module {module.name}({module.module_num}) output {name!r} at "
                f"position {output_position} has no corresponding input image."
            )
        source = artifact_inputs.require_by_name_and_artifact_type(
            image_names[output_position],
            ImageArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def invocation_module_blocks(cls, module: ModuleBlock) -> tuple[ModuleBlock, ...]:
        """Keep each repeated image/function/output tuple as one invocation."""

        image_names = setting_values(module, cls.input_image_setting)
        illumination_names = setting_values(module, cls.illumination_function_setting)
        output_names = setting_values(module, cls.output_image_setting)
        pair_count = len(image_names)
        if (
            pair_count <= 1
            or len(illumination_names) != pair_count
            or len(output_names) != pair_count
        ):
            return super().invocation_module_blocks(module)

        pair_setting_names = {
            cls.input_image_setting,
            cls.illumination_function_setting,
            cls.output_image_setting,
            cls.method_setting,
            cls.truncate_low_setting,
            cls.truncate_high_setting,
        }
        split_blocks: list[ModuleBlock] = []
        for pair_index in range(pair_count):
            occurrences: dict[str, int] = {}
            records: list[ModuleSetting] = []
            for record in module.iter_settings():
                if record.name not in pair_setting_names:
                    records.append(record)
                    continue
                values = module.get_setting_values(record.name)
                if len(values) != pair_count:
                    records.append(record)
                    continue
                occurrence = occurrences.get(record.name, 0)
                occurrences[record.name] = occurrence + 1
                if occurrence == pair_index:
                    records.append(record)
            module_num = module.module_num * 1000 + pair_index + 1
            split_blocks.append(
                replace(
                    module,
                    module_num=module_num,
                    setting_records=records,
                    metadata={**module.metadata, "module_num": str(module_num)},
                )
            )
        return tuple(split_blocks)

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        repeated_kwargs: dict[str, Any] = {}
        method_values = setting_values(module, cls.method_setting)
        if len(method_values) > 1:
            repeated_kwargs["method"] = tuple(
                coerce_cellprofiler_enum(IlluminationCorrectionMethod, value)
                for value in method_values
            )
        repeated_kwargs.update(
            cls._repeated_bool_setting(
                module,
                cls.truncate_low_setting,
                "truncate_low",
            )
        )
        repeated_kwargs.update(
            cls._repeated_bool_setting(
                module,
                cls.truncate_high_setting,
                "truncate_high",
            )
        )
        return bound.with_kwargs(repeated_kwargs)

    @staticmethod
    def _repeated_bool_setting(
        module: ModuleBlock, setting_name: str, parameter_name: str
    ) -> dict[str, tuple[bool, ...]]:
        values = setting_values(module, setting_name)
        if len(values) <= 1:
            return {}
        return {
            parameter_name: tuple((parse_cellprofiler_bool(value) for value in values))
        }

class IlluminationCalculationScopeExecutionModePolicy:
    """Run all-image illumination calculation once over the full image stack."""

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image: RuntimeCallableArgument,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        del cls, image, variable_components
        scope = kwargs.get("calculation_scope", CalculationScope.EACH)
        if scope.uses_all_images:
            return FullStackExecution
        return default

class CorrectIlluminationCalculateModule(
    ValidatedHighConfidenceModule,
    IlluminationCalculationScopeExecutionModePolicy,
    PreservesMainFlowOutputModule,
):
    module_name = "CorrectIlluminationCalculate"
    function_name = "correct_illumination_calculate"

    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    retain_average_setting = "Retain the averaged image?"
    average_image_setting = "Name the averaged image"
    retain_dilated_setting = "Retain the dilated image?"
    dilated_image_setting = "Name the dilated image"
    calculation_scope_setting = (
        "Calculate function for each image individually, or based on all images?"
    )
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    average_image_binding = SettingToKeywordBinding.output(
        average_image_setting,
        ImageArtifactType,
        "average_image_name",
    )
    dilated_image_binding = SettingToKeywordBinding.output(
        dilated_image_setting,
        ImageArtifactType,
        "dilated_image_name",
    )

    @staticmethod
    def calculation_scope_literal(value: str) -> str:
        cleaned = (
            value.replace("\x00", "")
            .replace("\ufeff", "")
            .replace("ÿþ", "")
            .replace("þÿ", "")
        )
        return coerce_cellprofiler_enum(CalculationScope, cleaned).value

    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        output_image_binding,
        average_image_binding,
        dilated_image_binding,
        SettingToKeywordBinding(
            retain_average_setting,
            "retain_average",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            retain_dilated_setting,
            "retain_dilated",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Select how the illumination function is calculated",
            "intensity_choice",
            cellprofiler_enum_setting_parser(IntensityChoice),
        ),
        SettingToKeywordBinding(
            "Dilate objects in the final averaged image?",
            "dilate_objects",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Dilation radius", "object_dilation_radius", parse_cellprofiler_int
        ),
        SettingToKeywordBinding("Block size", "block_size", parse_cellprofiler_int),
        SettingToKeywordBinding(
            "Rescale the illumination function?",
            "rescale_option",
            cellprofiler_enum_setting_parser(RescaleOption),
        ),
        SettingToKeywordBinding(
            calculation_scope_setting,
            "calculation_scope",
            calculation_scope_literal,
        ),
        SettingToKeywordBinding(
            "Smoothing method",
            "smoothing_method",
            cellprofiler_enum_setting_parser(SmoothingMethod),
        ),
        SettingToKeywordBinding(
            "Method to calculate smoothing filter size",
            "filter_size_method",
            cellprofiler_enum_setting_parser(FilterSizeMethod),
        ),
        SettingToKeywordBinding(
            SettingNameFamily(
                "Approximate object diameter", aliases=("Approximate object size",)
            ),
            "object_width",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Smoothing filter size", "manual_filter_size", parse_cellprofiler_int
        ),
        SettingToKeywordBinding(
            "Automatically calculate spline parameters?",
            "automatic_splines",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Background mode",
            "spline_bg_mode",
            cellprofiler_enum_setting_parser(SplineBgMode),
        ),
        SettingToKeywordBinding(
            "Number of spline points", "spline_points", parse_cellprofiler_int
        ),
        SettingToKeywordBinding(
            "Background threshold", "spline_threshold", parse_cellprofiler_float
        ),
        SettingToKeywordBinding(
            "Image resampling factor", "spline_rescale", parse_cellprofiler_float
        ),
        SettingToKeywordBinding(
            "Maximum number of iterations",
            "spline_max_iterations",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Residual value for convergence",
            "spline_convergence",
            parse_cellprofiler_float,
        ),
    )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retain_average = parse_cellprofiler_bool(
            optional_setting_value(module, cls.retain_average_setting) or "No"
        )
        retain_dilated = parse_cellprofiler_bool(
            optional_setting_value(module, cls.retain_dilated_setting) or "No"
        )
        return tuple(
            binding
            for binding in bindings
            if retain_average or binding is not cls.average_image_binding
            if retain_dilated or binding is not cls.dilated_image_binding
        )

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        del invocation_key, binding, name
        del step_context, output_position
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if not image_inputs:
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires an image input."
            )
        scope = coerce_cellprofiler_enum(
            CalculationScope,
            required_setting_value(module, cls.calculation_scope_setting),
        )
        relation_type = (
            GroupLineageSourceRelation
            if scope.uses_all_images
            else SourceStackLineageSourceRelation
        )
        return (relation_type(source=image_inputs[0].ref()),)

NDIMAGE_CONSTANT_MODE = "constant"
ROBUST_FACTOR = 0.02
CORRECT_ILLUMINATION_CALCULATE_NAME = "correct_illumination_calculate"
logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)

def illumination_gaussian_filter(
    pixel_data: np.ndarray, mask: np.ndarray | None, sigma: float
) -> np.ndarray:
    """Apply CellProfiler Gaussian filtering with an implicit all-valid mask."""
    from scipy.ndimage import gaussian_filter

    return MaskedLinearFilterRequest(
        pixels=pixel_data,
        mask=mask,
        operation=lambda image: gaussian_filter(
            image, sigma, mode=NDIMAGE_CONSTANT_MODE, cval=0
        ),
    ).apply()

IlluminationCalculationResult = RuntimeArrayData | AlignedImageStack

class IlluminationCorrectionStrategy(
    MethodKeyedStrategy,
    EnumKeyedStrategyMixin[IlluminationCorrectionMethod], ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal correction implementation for one CellProfiler method."""

    method: ClassVar[IlluminationCorrectionMethod]

    @abstractmethod
    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        """Apply the correction method."""

class DivideIlluminationCorrectionStrategy(IlluminationCorrectionStrategy):
    method = IlluminationCorrectionMethod.DIVIDE

    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        output_dtype = np.result_type(image_pixels, illumination_function, 1e-10)
        output = np.empty(image_pixels.shape, dtype=output_dtype)
        nonzero = illumination_function != 0
        np.divide(image_pixels, illumination_function, out=output, where=nonzero)
        if not np.all(nonzero):
            np.divide(
                image_pixels, output_dtype.type(1e-10), out=output, where=~nonzero
            )
        return output

class SubtractIlluminationCorrectionStrategy(IlluminationCorrectionStrategy):
    method = IlluminationCorrectionMethod.SUBTRACT

    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        output = np.empty(
            image_pixels.shape,
            dtype=np.result_type(image_pixels, illumination_function, 0.0),
        )
        np.subtract(image_pixels, illumination_function, out=output)
        return output

@dataclass(slots=True)
class IlluminationCalculationRequest:
    """Complete semantic request for CorrectIlluminationCalculate."""

    image_data: np.ndarray
    mask: np.ndarray | None
    intensity_choice: IntensityChoice
    dilate_objects: bool
    object_dilation_radius: int
    block_size: int
    rescale_option: RescaleOption
    smoothing_method: SmoothingMethod
    filter_size_method: FilterSizeMethod
    object_width: int
    manual_filter_size: int
    automatic_splines: bool
    spline_bg_mode: SplineBgMode
    spline_points: int
    spline_threshold: float
    spline_rescale: float
    spline_max_iterations: int
    spline_convergence: float
    calculation_scope: CalculationScope
    morphology: MorphologyBackendStrategy
    convex_hull_backend_provider: BackendProviderSelectionInput
    rank_median_backend_provider: BackendProviderSelectionInput
    retain_average: bool = False
    retain_dilated: bool = False
    slice_index: int = 0
    image_metadata: ImagePayloadMetadata = field(default_factory=ImagePayloadMetadata)

    def __post_init__(self) -> None:
        if self.mask is None:
            return
        self.mask = project_image_mask_to_data_domain(
            self.mask,
            self.image_data,
            metadata=self.image_metadata,
        )

    def resolved_mask(self, pixel_data: np.ndarray) -> np.ndarray:
        """Return a concrete 2-D boolean mask matching ``pixel_data``."""
        if self.mask is None:
            return np.ones(pixel_data.shape, dtype=bool)
        return np.asarray(self.mask, dtype=bool)

    @property
    def spatial_image_shape(self) -> tuple[int, ...]:
        return self.calculation_scope.spatial_shape(self.image_data.shape)

    def mask_for_stack_slice(self, slice_index: int) -> np.ndarray | None:
        if self.mask is None:
            return None
        return self.calculation_scope.slice_mask(self.mask, slice_index)

    def mask_for_output(self, illumination: np.ndarray) -> np.ndarray | None:
        if self.mask is None:
            return None
        output_mask = self.calculation_scope.output_mask(self.mask)
        return project_image_mask_to_data_domain(output_mask, illumination)

    def for_stack_slice(self, slice_index: int) -> IlluminationCalculationRequest:
        return replace(
            self,
            image_data=np.asarray(self.image_data[slice_index]),
            mask=self.mask_for_stack_slice(slice_index),
            calculation_scope=CalculationScope.EACH,
            slice_index=slice_index,
        )

    def calculate(
        self,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        total_started_at = time.perf_counter()
        filter_size = self.filter_size()
        avg_image = self.average_image()
        dilated_image = self.apply_dilation(avg_image)
        smoothed_image = self.smooth(dilated_image, filter_size)
        output_image = self.apply_scaling(smoothed_image)
        runtime_profiler.log(
            "cic_total",
            time.perf_counter() - total_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
        )
        return (output_image, avg_image, dilated_image)

    def filter_size(self) -> float:
        phase_started_at = time.perf_counter()
        filter_size = SmoothingFilterSizeStrategy.for_enum_member(
            self.filter_size_method
        ).calculate(self)
        runtime_profiler.log(
            "cic_filter_size",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.filter_size_method.value,
            smoothing=self.smoothing_method.value,
        )
        return filter_size

    def average_image(self) -> np.ndarray:
        phase_started_at = time.perf_counter()
        average_image = self.calculation_scope.compute_average_image(self)
        runtime_profiler.log(
            "cic_average_image",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.intensity_choice.value,
            scope=self.calculation_scope.value,
        )
        return average_image

    def preprocess_for_averaging(self) -> np.ndarray:
        if (
            self.intensity_choice == IntensityChoice.REGULAR
            or self.smoothing_method == SmoothingMethod.SPLINES
        ):
            result = self.image_data.copy()
            if self.mask is not None:
                result[~self.mask] = 0
            return result
        if self.mask is None:
            return self.morphology.blockwise_minimum(self.image_data, self.block_size)
        return self.morphology.blockwise_minimum_masked(
            self.image_data, self.mask, self.block_size
        )

    def apply_dilation(self, pixel_data: np.ndarray) -> np.ndarray:
        phase_started_at = time.perf_counter()
        if not self.dilate_objects:
            result = pixel_data
        else:
            result = illumination_gaussian_filter(
                pixel_data, self.mask, self.object_dilation_radius
            )
            if self.mask is not None:
                result[~self.mask] = 0
        runtime_profiler.log(
            "cic_dilation",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            enabled=self.dilate_objects,
        )
        return result

    def smooth(self, pixel_data: np.ndarray, filter_size: float) -> np.ndarray:
        phase_started_at = time.perf_counter()
        smoothed_image = SmoothingPlaneStrategy.for_enum_member(
            self.smoothing_method
        ).smooth(self, pixel_data, filter_size)
        runtime_profiler.log(
            "cic_smoothing",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.smoothing_method.value,
        )
        return smoothed_image

    def apply_scaling(self, pixel_data: np.ndarray) -> np.ndarray:
        phase_started_at = time.perf_counter()
        result = self.rescale_option.rescale_image(pixel_data, self.mask)
        runtime_profiler.log(
            "cic_scaling",
            time.perf_counter() - phase_started_at,
            function=CORRECT_ILLUMINATION_CALCULATE_NAME,
            method=self.rescale_option.value,
        )
        return result

    def calculate_payload(
        self, metadata: ImagePayloadMetadata
    ) -> IlluminationCalculationResult:
        illumination, average, dilated = self.calculate()
        output_metadata = (
            metadata.plane_axis.collapse_leading_axis_on(metadata)
            if self.calculation_scope.uses_all_images
            else metadata
        )
        return self.payload_result(
            illumination,
            average,
            dilated,
            metadata=output_metadata,
        )

    def payload_result(
        self,
        illumination: np.ndarray,
        average: np.ndarray,
        dilated: np.ndarray,
        *,
        metadata: ImagePayloadMetadata,
    ) -> IlluminationCalculationResult:
        image_outputs = [self.image_payload(illumination, metadata)]
        if self.retain_average:
            image_outputs.append(self.image_payload(average, metadata))
        if self.retain_dilated:
            image_outputs.append(self.image_payload(dilated, metadata))
        main_output = (
            image_outputs[0]
            if len(image_outputs) == 1
            else AlignedImageStack(tuple(image_outputs))
        )
        return main_output

    def image_payload(
        self,
        image: np.ndarray,
        metadata: ImagePayloadMetadata,
    ) -> RuntimeArrayData:
        return metadata.payload_with(image, self.mask_for_output(image))

    def for_request_smooth(self, pixel_data: np.ndarray):
        """Handle request presence for AverageSmoothingPlaneStrategy.smooth."""
        if self.mask is not None:
            mean_val = np.mean(pixel_data[self.mask])
        else:
            mean_val = np.mean(pixel_data)
        return mean_val

    def subtract_masked_mean(self, result):
        """Handle request presence for SplinesSmoothingPlaneStrategy.smooth."""
        if self.mask is not None:
            result[self.mask] -= np.mean(result[self.mask])
        else:
            result -= np.mean(result)
        return result

    def fit_polynomial_surface(self, pixel_data: np.ndarray) -> np.ndarray:
        """Fit a polynomial illumination surface using this request's mask state."""
        if self.mask is None:
            return fit_polynomial_surface_unmasked(pixel_data)
        return fit_polynomial_surface_masked(pixel_data, self.mask)

@numpy(contract=FlexibleContract)
def correct_illumination_calculate(
    image: ImagePayload,
    intensity_choice: IntensityChoice = IntensityChoice.REGULAR,
    dilate_objects: bool = False,
    object_dilation_radius: int = 1,
    block_size: int = 60,
    rescale_option: RescaleOption = RescaleOption.YES,
    smoothing_method: SmoothingMethod = SmoothingMethod.FIT_POLYNOMIAL,
    filter_size_method: FilterSizeMethod = FilterSizeMethod.AUTOMATIC,
    object_width: int = 10,
    manual_filter_size: int = 10,
    automatic_splines: bool = True,
    spline_bg_mode: SplineBgMode = SplineBgMode.AUTO,
    spline_points: int = 5,
    spline_threshold: float = 2.0,
    spline_rescale: float = 2.0,
    spline_max_iterations: int = 40,
    spline_convergence: float = 0.001,
    calculation_scope: CalculationScope = CalculationScope.EACH,
    retain_average: bool = False,
    retain_dilated: bool = False,
    convex_hull_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    rank_median_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> IlluminationCalculationResult:
    """Estimate a smooth illumination correction function from image data.

    Use this for repeatable spatial shading or background bias. ``EACH`` fits
    from the current invocation; an all-images scope averages the leading-axis
    observations before fitting one shared field. Apply the result with
    ``correct_illumination_apply`` using division for multiplicative shading or
    subtraction for additive background.

    Do not use the fitted field as a substitute for local object-scale
    background removal, and do not pool acquisition channels or conditions that
    have distinct illumination profiles. Validate the field itself and
    raw/corrected images across representative plate positions; it should track
    acquisition bias rather than foreground biology.
    """
    morphology = MorphologyBackendStrategy.for_callable(correct_illumination_calculate)
    pixel_data = np.asarray(image.data)
    raw_mask = image.mask
    metadata = image.metadata.without_unit_interval_intensity_scale()
    request = IlluminationCalculationRequest(
        image_data=pixel_data,
        mask=None if raw_mask is None else np.asarray(raw_mask, dtype=bool),
        intensity_choice=intensity_choice,
        dilate_objects=dilate_objects,
        object_dilation_radius=object_dilation_radius,
        block_size=block_size,
        rescale_option=rescale_option,
        smoothing_method=smoothing_method,
        filter_size_method=filter_size_method,
        object_width=object_width,
        manual_filter_size=manual_filter_size,
        automatic_splines=automatic_splines,
        spline_bg_mode=spline_bg_mode,
        spline_points=spline_points,
        spline_threshold=spline_threshold,
        spline_rescale=spline_rescale,
        spline_max_iterations=spline_max_iterations,
        spline_convergence=spline_convergence,
        calculation_scope=calculation_scope,
        retain_average=retain_average,
        retain_dilated=retain_dilated,
        morphology=morphology,
        convex_hull_backend_provider=convex_hull_backend_provider,
        rank_median_backend_provider=rank_median_backend_provider,
        image_metadata=metadata,
    )
    return request.calculate_payload(metadata)

@processing_prepare(correct_illumination_calculate)
def _prepare_correct_illumination_calculate() -> None:
    """Compile common illumination kernels outside measured step execution."""
    RankMedianSmoothingBackendStrategy.prepare_registered_family()
    ConvexHullSmoothingBackendStrategy.prepare_registered_family()
    image = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32).reshape((64, 64))
    correct_illumination_calculate.__wrapped__(
        image,
        smoothing_method=SmoothingMethod.FIT_POLYNOMIAL,
        filter_size_method=FilterSizeMethod.AUTOMATIC,
        rescale_option=RescaleOption.YES,
    )
    # Polynomial fitting canonicalizes dtype/layout, but retains read-only
    # contiguous arrays. Prepare masked and unmasked mutability signatures.
    polynomial_image = np.ascontiguousarray(image, dtype=np.float64)
    polynomial_mask = np.ones(image.shape, dtype=np.bool_)
    for image_writeable in (True, False):
        polynomial_image.flags.writeable = image_writeable
        fit_polynomial_surface_unmasked(polynomial_image)
        for mask_writeable in (True, False):
            polynomial_mask.flags.writeable = mask_writeable
            fit_polynomial_surface_masked(polynomial_image, polynomial_mask)
    convex_hull_image = np.linspace(0.0, 1.0, 32 * 32, dtype=np.float32).reshape(
        (32, 32)
    )
    correct_illumination_calculate.__wrapped__(
        convex_hull_image,
        smoothing_method=SmoothingMethod.CONVEX_HULL,
        filter_size_method=FilterSizeMethod.AUTOMATIC,
        rescale_option=RescaleOption.NO,
    )
    background = np.zeros((64, 64), dtype=np.float32)
    background[::8, ::8] = 1.0
    correct_illumination_calculate.__wrapped__(
        background,
        intensity_choice=IntensityChoice.BACKGROUND,
        block_size=8,
        smoothing_method=SmoothingMethod.MEDIAN_FILTER,
        filter_size_method=FilterSizeMethod.MANUALLY,
        manual_filter_size=32,
        rescale_option=RescaleOption.NO,
    )
    nonconstant_background = np.linspace(0.0, 1.0, 96 * 96, dtype=np.float32).reshape(
        (96, 96)
    )
    correct_illumination_calculate.__wrapped__(
        nonconstant_background,
        intensity_choice=IntensityChoice.REGULAR,
        smoothing_method=SmoothingMethod.MEDIAN_FILTER,
        filter_size_method=FilterSizeMethod.MANUALLY,
        manual_filter_size=96,
        rescale_option=RescaleOption.NO,
    )

@numpy(contract=Pure2DContract)
@special_inputs("illumination_function")
def correct_illumination_apply(
    image: ImagePayload,
    *,
    illumination_function: RuntimeArrayData,
    method: IlluminationCorrectionMethod = IlluminationCorrectionMethod.DIVIDE,
    truncate_low: bool = True,
    truncate_high: bool = True,
) -> RuntimeArrayData:
    """Apply one illumination artifact to one runtime image slice.

    Args:
        illumination_function: Correction-function image with the same shape as
            the input, divided into or subtracted from it according to ``method``.
    """

    image_pixels = np.asarray(image.data)
    illumination_pixels = np.asarray(ImagePayload.of(illumination_function).data)
    if image_pixels.shape != illumination_pixels.shape:
        raise ValueError(
            f"Input image shape {image_pixels.shape} and illumination function "
            f"shape {illumination_pixels.shape} must be equal."
        )
    output_pixels = IlluminationCorrectionStrategy.for_enum_member(method).apply(
        image_pixels, illumination_pixels
    )
    if truncate_low:
        np.maximum(output_pixels, 0.0, out=output_pixels)
    if truncate_high:
        np.minimum(output_pixels, 1.0, out=output_pixels)
    mask = image.mask
    return (
        image.metadata
        .without_unit_interval_intensity_scale()
        .payload_with(
            output_pixels, None if mask is None else np.asarray(mask, dtype=bool)
        )
    )

class SmoothingFilterSizeStrategy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[FilterSizeMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal filter-size derivation for one closed CellProfiler mode."""

    @abstractmethod
    def calculate(self, request: IlluminationCalculationRequest) -> float:
        """Return the smoothing filter size."""

class ManualSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.MANUALLY

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return float(request.manual_filter_size)

class ObjectWidthSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.OBJECT_SIZE

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return request.object_width * 2.35 / 3.5

class AutomaticSmoothingFilterSizeStrategy(SmoothingFilterSizeStrategy):
    method = FilterSizeMethod.AUTOMATIC

    def calculate(self, request: IlluminationCalculationRequest) -> float:
        return min(30.0, float(np.max(request.spatial_image_shape)) / 40.0)

class SmoothingPlaneStrategy(
    MethodKeyedStrategy, EnumKeyedStrategyMixin[SmoothingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal smoothing implementation for one closed CellProfiler mode."""

    @abstractmethod
    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        """Return the smoothed illumination plane."""

class NoSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.NONE

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del request, filter_size
        return pixel_data

class FitPolynomialSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.FIT_POLYNOMIAL

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size
        return request.fit_polynomial_surface(pixel_data)

class GaussianFilterSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.GAUSSIAN_FILTER

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        return illumination_gaussian_filter(
            pixel_data, request.mask, filter_size / 2.35
        )

class MedianFilterSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.MEDIAN_FILTER

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        filter_sigma = max(1, int(filter_size / 2.35 + 0.5))
        return RankMedianSmoothingBackendStrategy.for_memory_type(
            backend_provider=request.rank_median_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=request.mask,
            radius=filter_sigma,
            morphology=request.morphology,
        )

class AverageSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.TO_AVERAGE

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size
        mean_val = request.for_request_smooth(pixel_data)
        return np.full(pixel_data.shape, mean_val, dtype=pixel_data.dtype)

class ConvexHullSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.CONVEX_HULL

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        return ConvexHullSmoothingBackendStrategy.for_memory_type(
            backend_provider=request.convex_hull_backend_provider
        ).smooth_background_plane(
            pixel_data,
            mask=request.resolved_mask(pixel_data),
            filter_size=filter_size,
            morphology=request.morphology,
        )

class SplinesSmoothingPlaneStrategy(SmoothingPlaneStrategy):
    method = SmoothingMethod.SPLINES

    def smooth(
        self,
        request: IlluminationCalculationRequest,
        pixel_data: np.ndarray,
        filter_size: float,
    ) -> np.ndarray:
        del filter_size
        from scipy.interpolate import RectBivariateSpline

        h, w = pixel_data.shape
        if request.automatic_splines:
            shortest_side = min(h, w)
            scale = max(1, shortest_side // 200)
            n_points = 5
        else:
            scale = int(request.spline_rescale)
            n_points = request.spline_points
        downsampled = pixel_data[::scale, ::scale]
        dh, dw = downsampled.shape
        y_points = np.linspace(0, dh - 1, n_points)
        x_points = np.linspace(0, dw - 1, n_points)
        yi = np.clip(np.round(y_points).astype(int), 0, dh - 1)
        xi = np.clip(np.round(x_points).astype(int), 0, dw - 1)
        spline = RectBivariateSpline(
            y_points, x_points, downsampled[np.ix_(yi, xi)], kx=3, ky=3
        )
        result = spline(np.linspace(0, dh - 1, h), np.linspace(0, dw - 1, w))
        result = request.subtract_masked_mean(result)
        return result

class RankMedianSmoothingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Rank-median illumination smoothing keyed by OpenHCS memory/provider."""

    @staticmethod
    def disk_rows(footprint: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Collapse a dense disk footprint into per-row horizontal radii."""
        center_y = footprint.shape[0] // 2
        center_x = footprint.shape[1] // 2
        rows: list[int] = []
        radii: list[int] = []
        for y in range(footprint.shape[0]):
            xs = np.flatnonzero(footprint[y])
            if xs.size == 0:
                continue
            rows.append(y - center_y)
            radii.append(int(np.max(np.abs(xs - center_x))))
        return (np.asarray(rows, dtype=np.int64), np.asarray(radii, dtype=np.int64))

    def _validate_plane_image(self, image: np.ndarray) -> None:
        del image

    def smooth_background_plane(
        self,
        pixel_data: np.ndarray,
        *,
        mask: np.ndarray | None,
        radius: int,
        morphology: MorphologyBackendStrategy,
    ) -> np.ndarray:
        """Return a rank-median smoothed illumination background plane."""
        image = np.asarray(pixel_data, dtype=np.float32)
        self._validate_plane_image(image)
        projected_mask = project_image_mask_to_data_domain(mask, image)
        mask_array = (
            None
            if projected_mask is None
            else np.asarray(projected_mask, dtype=np.bool_)
        )
        if mask_array is not None and mask_array.shape != image.shape:
            raise ValueError(
                f"Rank-median illumination mask must match the image shape; got mask {mask_array.shape!r} for image {image.shape!r}."
            )
        footprint = np.asarray(morphology.disk_footprint(radius), dtype=np.bool_)
        scaled = (image * 65535.0).astype(np.uint16)
        effective_scaled = scaled if mask_array is None else scaled.copy()
        if mask_array is not None:
            effective_scaled[~mask_array] = np.uint16(0)
        return self._smooth_effective_scaled(
            effective_scaled, footprint, radius=radius
        )

    @abstractmethod
    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        """Smooth a validated uint16 plane with mask already applied."""

@dataclass(frozen=True, slots=True)
class RankMedianProfilerPhase:
    """Single authority for rank-median profiler event construction."""

    radius: int
    started_at: float

    @classmethod
    def start(cls, radius: int) -> RankMedianProfilerPhase:
        return cls(radius=radius, started_at=time.perf_counter())

    def log(self, event_name: str, **fields: object) -> None:
        runtime_profiler.log(
            event_name,
            time.perf_counter() - self.started_at,
            radius=self.radius,
            **fields,
        )

class NumbaNumpyRankMedianSmoothingBackendStrategy(
    NumbaNumpyBackend,
    RankMedianSmoothingBackendStrategy,
):
    """NumPy-memory rank median matching skimage rank median border semantics."""

    def prepare_backend(self) -> None:
        """Compile rank-median numba kernels during compiler preparation."""
        footprint = np.ones((3, 3), dtype=np.bool_)
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        scaled = np.arange(16, dtype=np.uint16).reshape((4, 4))
        code_image = np.arange(16, dtype=np.int32).reshape((4, 4))
        mask = np.ones(scaled.shape, dtype=np.bool_)
        _rank_median_global_minimum_is_majority_everywhere_numba(
            scaled, row_offsets_y, row_radii_x, np.uint16(0)
        )
        _rank_median_codes_2d_sliding_histogram_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        _rank_median_uint16_2d_sliding_histogram_numba(
            scaled, mask, row_offsets_y, row_radii_x
        )

    def _validate_plane_image(self, image: np.ndarray) -> None:
        if image.ndim != 2:
            raise NotImplementedError(
                f"Rank-median illumination smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
            )

    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        minimum_value = np.min(effective_scaled)
        phase = RankMedianProfilerPhase.start(radius)
        if np.all(effective_scaled == minimum_value):
            phase.log("rank_median_constant_minimum")
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        phase.log("rank_median_constant_minimum")
        phase = RankMedianProfilerPhase.start(radius)
        if _rank_median_global_minimum_is_majority_everywhere_numba(
            np.ascontiguousarray(effective_scaled),
            row_offsets_y,
            row_radii_x,
            minimum_value,
        ):
            phase.log("rank_median_minimum_majority", result=True)
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        phase.log("rank_median_minimum_majority", result=False)
        phase = RankMedianProfilerPhase.start(radius)
        values, inverse = np.unique(effective_scaled, return_inverse=True)
        phase.log("rank_median_unique_codes", value_count=int(values.size))
        phase = RankMedianProfilerPhase.start(radius)
        code_image = inverse.reshape(effective_scaled.shape).astype(np.int32, copy=False)
        result_codes = _rank_median_codes_2d_sliding_histogram_numba(
            np.ascontiguousarray(code_image),
            row_offsets_y,
            row_radii_x,
            int(values.size),
        )
        phase.log("rank_median_numba_codes", value_count=int(values.size))
        result = values[result_codes]
        return result.astype(np.float32) / 65535.0

class NativeNumpyRankMedianSmoothingBackendStrategy(NativeNumpyBackend, RankMedianSmoothingBackendStrategy):
    """Compact-domain skimage rank-median backend for NumPy planes."""

    is_default_backend = True

    def prepare_backend(self) -> None:
        """Compile exact compact-domain rank-median kernels during preparation."""
        code_image = np.arange(16, dtype=np.uint8).reshape((4, 4))
        footprint = np.ones((3, 3), dtype=np.bool_)
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        _rank_median_small_codes_2d_sliding_histogram_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        _rank_median_small_codes_minimum_majority_hybrid_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        exact_mask = _rank_median_zero_exact_mask_fft(
            code_image, footprint, row_offsets_y, row_radii_x
        )
        _rank_median_small_codes_exact_mask_runs_numba(
            code_image, exact_mask, row_offsets_y, row_radii_x, int(code_image.size)
        )

    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        del radius
        return self._smooth_compact_rank_median(effective_scaled, footprint)

    @staticmethod
    def _smooth_compact_rank_median(
        scaled: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        effective_scaled = np.asarray(scaled, dtype=np.uint16)
        if capture_enabled():
            capture_array_fixture(
                "rank_median_compact_domain",
                scaled=effective_scaled,
                footprint=np.asarray(footprint, dtype=np.bool_),
            )
        values, inverse, counts = np.unique(
            effective_scaled, return_inverse=True, return_counts=True
        )
        profile_started_at = time.perf_counter()
        if values.size == 1:
            runtime_profiler.log(
                "rank_median_compact_domain",
                time.perf_counter() - profile_started_at,
                value_count=int(values.size),
                branch="constant",
                minimum_count=int(counts[0]),
                pixel_count=int(effective_scaled.size),
            )
            return (
                np.full(effective_scaled.shape, values[0], dtype=np.float32) / 65535.0
            )
        code_dtype = (
            np.uint8 if values.size <= np.iinfo(np.uint8).max + 1 else np.uint16
        )
        code_image = inverse.reshape(effective_scaled.shape).astype(code_dtype)
        if code_dtype == np.uint8:
            row_offsets_y, row_radii_x = RankMedianSmoothingBackendStrategy.disk_rows(
                footprint
            )
            contiguous_codes = np.ascontiguousarray(code_image)
            if counts[0] > effective_scaled.size // 2:
                use_fft_zero_mask = _rank_median_fft_zero_mask_candidate(
                    contiguous_codes, footprint
                )
                if use_fft_zero_mask:
                    exact_mask = _rank_median_zero_exact_mask_fft(
                        contiguous_codes,
                        np.asarray(footprint, dtype=np.bool_),
                        row_offsets_y,
                        row_radii_x,
                    )
                    result_codes = _rank_median_small_codes_exact_mask_runs_numba(
                        contiguous_codes,
                        exact_mask,
                        row_offsets_y,
                        row_radii_x,
                        int(values.size),
                    )
                else:
                    result_codes = (
                        _rank_median_small_codes_minimum_majority_hybrid_numba(
                            contiguous_codes,
                            row_offsets_y,
                            row_radii_x,
                            int(values.size),
                        )
                    )
                runtime_profiler.log(
                    "rank_median_compact_domain",
                    time.perf_counter() - profile_started_at,
                    value_count=int(values.size),
                    branch=(
                        "minimum_majority_fft_runs"
                        if use_fft_zero_mask
                        else "minimum_majority_hybrid"
                    ),
                    minimum_count=int(counts[0]),
                    pixel_count=int(effective_scaled.size),
                )
            else:
                result_codes = _rank_median_small_codes_2d_sliding_histogram_numba(
                    contiguous_codes,
                    row_offsets_y,
                    row_radii_x,
                    int(values.size),
                )
                runtime_profiler.log(
                    "rank_median_compact_domain",
                    time.perf_counter() - profile_started_at,
                    value_count=int(values.size),
                    branch="small_sliding_histogram",
                    minimum_count=int(counts[0]),
                    pixel_count=int(effective_scaled.size),
                )
            return values[result_codes].astype(np.float32) / 65535.0
        import skimage.filters

        result_codes = skimage.filters.median(code_image, footprint, behavior="rank")
        runtime_profiler.log(
            "rank_median_compact_domain",
            time.perf_counter() - profile_started_at,
            value_count=int(values.size),
            branch="skimage_rank",
            minimum_count=int(counts[0]),
            pixel_count=int(effective_scaled.size),
        )
        return values[result_codes].astype(np.float32) / 65535.0

