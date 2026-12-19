"""Illumination backends for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.axes.axis_declarations import Axis
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.payload.aligned_image_execution_modes import (
    FullStackExecution,
    ImagePayloadExecutionMode,
)
from arraypipe.payload.runtime_image_values import project_image_mask_to_data_domain
from arraypipe.array_steps.function_runtime import (
    RuntimeCallableArgument,
    RuntimeCallableKwargs,
)


from collections.abc import Callable
from enum import Enum
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
import logging
from typing import ClassVar

import numpy as np
from openhcs.interop.cellprofiler.parser_models import ModuleBlock

from arraypipe.artifacts.relations import (
    GroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    PreservesMainFlowOutputModule,
    StandardImageInputOutputSettingsMixin,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)

class IntensityChoice(Enum):
    """CellProfiler CorrectIlluminationCalculate intensity source."""

    REGULAR = "regular"
    BACKGROUND = "background"

_SmoothingPlaneFn = Callable[
    [
        np.ndarray,
        float,
        Callable[[np.ndarray], np.ndarray],
        Callable[[np.ndarray, float], np.ndarray],
        Callable[[np.ndarray, float], np.ndarray],
        Callable[[np.ndarray], np.ndarray],
        Callable[[np.ndarray, float], np.ndarray],
        Callable[[np.ndarray], np.ndarray],
    ],
    np.ndarray,
]


class SmoothingMethod(CellProfilerLiteralEnumMixin, Enum):
    """CellProfiler CorrectIlluminationCalculate smoothing method."""

    _smooth_fn: _SmoothingPlaneFn

    def __new__(cls, value: str, smooth_fn: _SmoothingPlaneFn) -> SmoothingMethod:
        member = object.__new__(cls)
        member._value_ = value
        member._smooth_fn = smooth_fn
        return member

    NONE = ("none", lambda px, _fs, _fp, _g, _m, _a, _c, _s: px)
    CONVEX_HULL = ("convex_hull", lambda px, fs, _fp, _g, _m, _a, c, _s: c(px, fs))
    FIT_POLYNOMIAL = ("fit_polynomial", lambda px, _fs, fp, _g, _m, _a, _c, _s: fp(px))
    MEDIAN_FILTER = ("median_filter", lambda px, fs, _fp, _g, m, _a, _c, _s: m(px, fs))
    GAUSSIAN_FILTER = (
        "gaussian_filter",
        lambda px, fs, _fp, g, _m, _a, _c, _s: g(px, fs / 2.35),
    )
    TO_AVERAGE = ("to_average", lambda px, _fs, _fp, _g, _m, a, _c, _s: a(px))
    SPLINES = ("splines", lambda px, _fs, _fp, _g, _m, _a, _c, s: s(px))

    def smooth(
        self,
        pixel_data: np.ndarray,
        filter_size: float,
        *,
        fit_polynomial: Callable[[np.ndarray], np.ndarray],
        gaussian_plane: Callable[[np.ndarray, float], np.ndarray],
        median_plane: Callable[[np.ndarray, float], np.ndarray],
        average_plane: Callable[[np.ndarray], np.ndarray],
        convex_hull_plane: Callable[[np.ndarray, float], np.ndarray],
        splines_plane: Callable[[np.ndarray], np.ndarray],
    ) -> np.ndarray:
        """Return the smoothed illumination plane for this mode."""
        return self._smooth_fn(
            pixel_data,
            filter_size,
            fit_polynomial,
            gaussian_plane,
            median_plane,
            average_plane,
            convex_hull_plane,
            splines_plane,
        )


SmoothingMethod.NONE.cellprofiler_literals = ("No smoothing",)


def _filter_size_automatic(
    _manual_filter_size: int,
    _object_width: int,
    spatial_image_shape: tuple[int, ...],
) -> float:
    return min(30.0, float(np.max(spatial_image_shape)) / 40.0)


def _filter_size_object_size(
    _manual_filter_size: int,
    object_width: int,
    _spatial_image_shape: tuple[int, ...],
) -> float:
    return object_width * 2.35 / 3.5


def _filter_size_manual(
    manual_filter_size: int,
    _object_width: int,
    _spatial_image_shape: tuple[int, ...],
) -> float:
    return float(manual_filter_size)


class FilterSizeMethod(Enum):
    """CellProfiler CorrectIlluminationCalculate filter-size mode."""

    _calculate_fn: Callable[[int, int, tuple[int, ...]], float]

    def __new__(
        cls,
        value: str,
        calculate_fn: Callable[[int, int, tuple[int, ...]], float],
    ) -> FilterSizeMethod:
        member = object.__new__(cls)
        member._value_ = value
        member._calculate_fn = calculate_fn
        return member

    AUTOMATIC = ("automatic", _filter_size_automatic)
    OBJECT_SIZE = ("object_size", _filter_size_object_size)
    MANUALLY = ("manually", _filter_size_manual)

    def calculate(
        self,
        *,
        manual_filter_size: int,
        object_width: int,
        spatial_image_shape: tuple[int, ...],
    ) -> float:
        """Return the smoothing filter size for this mode."""
        return self._calculate_fn(
            manual_filter_size,
            object_width,
            spatial_image_shape,
        )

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
        self, request: object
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


class CorrectIlluminationCalculateModule(
    StandardImageInputOutputSettingsMixin,
    PreservesMainFlowOutputModule,
):
    module_name = "CorrectIlluminationCalculate"
    function_name = "correct_illumination_calculate"

    retain_average_setting = "Retain the averaged image?"
    average_image_setting = "Name the averaged image"
    retain_dilated_setting = "Retain the dilated image?"
    dilated_image_setting = "Name the dilated image"
    calculation_scope_setting = (
        "Calculate function for each image individually, or based on all images?"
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
        StandardImageInputOutputSettingsMixin.input_image_binding,
        StandardImageInputOutputSettingsMixin.output_image_binding,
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
        scope = coerce_cellprofiler_enum(
            CalculationScope, kwargs.get("calculation_scope", CalculationScope.EACH)
        )
        if scope.uses_all_images:
            return FullStackExecution
        return default
ROBUST_FACTOR = 0.02
logger = logging.getLogger(__name__)

