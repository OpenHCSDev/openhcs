from __future__ import annotations
from collections.abc import Sequence
from functools import singledispatch

from typing import ClassVar, Optional, Tuple

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import OptionalArrayRuntimeParameter
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectArtifactInputModule
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import PriorMeasurementArtifactInputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import CellProfilerObjectMeasurementVectorBinding
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    setting_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler_setting_normalization import normalize_cellprofiler_setting_name
from openhcs.processing.backends.cellprofiler.image_processing.color_formats import coerce_rgb_color
from openhcs.processing.backends.cellprofiler.io_and_display.display_data_on_image_renderer import (
    ColorMapScale,
    DisplayDataOnImageRequest,
    DisplayMode,
    ObjectsOrImage,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_modules import DisplayModule


class _DisplayMeasurementsRuntimeParameter(OptionalArrayRuntimeParameter):
    """Runtime-bound object measurement vector rendered by DisplayDataOnImage."""

    parameter_name = "measurements"


@numpy(contract=Pure2DContract)
@special_inputs("labels")
@runtime_bound_parameters(_DisplayMeasurementsRuntimeParameter)
def display_data_on_image(
    image: ImagePayload,
    labels: Optional[ObjectLabelValue] = None,
    measurements: Optional[np.ndarray] = None,
    measurement_feature: Optional[str] = None,
    objects_or_image: ObjectsOrImage = ObjectsOrImage.OBJECTS,
    display_mode: DisplayMode = DisplayMode.TEXT,
    wants_background_image: bool = True,
    text_color: Tuple[float, float, float] = (1.0, 0.0, 0.0),
    font_size: int = 10,
    decimals: int = 2,
    offset: int = 0,
    colormap: str = "viridis",
    color_map_scale_choice: ColorMapScale = ColorMapScale.USE_MEASUREMENT_RANGE,
    color_map_scale_min: float = 0.0,
    color_map_scale_max: float = 1.0,
    use_scientific_notation: bool = False,
    image_measurement_value: Optional[float] = None,
) -> np.ndarray:
    """
    Display measurement data on top of an image.

    This function overlays measurement values on an image, either as text
    annotations at object centers or as a color map applied to object regions.

    Args:
        image: Input image, shape (D, H, W) or (H, W)
        labels: Optional label image for objects, shape matching image
        measurements: Optional array of measurement values per object
        measurement_feature: CellProfiler feature selected for runtime measurement lookup
        objects_or_image: Whether displaying object or image measurements
        display_mode: TEXT for numeric values, COLOR for colormap overlay
        wants_background_image: Whether to show background image or black
        text_color: RGB tuple for text color (0-1 range)
        font_size: Font size in points
        decimals: Number of decimal places to display
        offset: Pixel offset for text placement
        colormap: Name of matplotlib colormap
        color_map_scale_choice: Use measurement range or manual scale
        color_map_scale_min: Manual minimum for color scale
        color_map_scale_max: Manual maximum for color scale
        use_scientific_notation: Display values in scientific notation
        image_measurement_value: Single value for image-level measurement

    Returns:
        RGB image with measurements displayed, shape (D, H, W, 3) or (H, W, 3)
    """
    request = DisplayDataOnImageRequest(
        image=np.asarray(image.data),
        labels=labels,
        measurements=measurements,
        objects_or_image=objects_or_image,
        display_mode=display_mode,
        wants_background_image=wants_background_image,
        text_color=text_color,
        font_size=font_size,
        decimals=decimals,
        offset=offset,
        colormap=colormap,
        color_map_scale_choice=color_map_scale_choice,
        color_map_scale_min=color_map_scale_min,
        color_map_scale_max=color_map_scale_max,
        use_scientific_notation=use_scientific_notation,
        image_measurement_value=image_measurement_value,
    )

    output = request.render_slice()
    return image.with_pixels(output,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)



@singledispatch
def _coerce_bound_rgb_color(value: object) -> tuple[float, float, float]:
    raise ValueError(f"Unsupported CellProfiler color literal: {value!r}")


@_coerce_bound_rgb_color.register(str)
def _(value: str) -> tuple[float, float, float]:
    return coerce_rgb_color(value)


@_coerce_bound_rgb_color.register(Sequence)
def _(value: Sequence[object]) -> tuple[float, float, float]:
    channels: list[float] = []
    for item in value:
        if not isinstance(item, (int, float, str)):
            raise ValueError(f"Unsupported CellProfiler color channel: {item!r}")
        channels.append(float(item))
    return coerce_rgb_color(channels)


class DisplayDataOnImageModule(
    PriorMeasurementArtifactInputModule,
    ObjectArtifactInputModule,
    DisplayModule,
):
    """Resolve display annotations from object labels and measurement tables."""

    module_name = "DisplayDataOnImage"
    function_name = "display_data_on_image"

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        object_inputs = request.object_inputs
        object_spec = object_inputs[0]
        special_inputs = super().bind_runtime_inputs(request)
        if len(special_inputs) != 1:
            raise ValueError(
                f"{request.adapter.request.require_callable_contract().module_name} requires one special object-label "
                f"parameter, got {tuple(special_inputs)!r}."
            )
        labels_parameter, labels = next(iter(special_inputs.items()))
        feature_name = request.require_string_kwarg("measurement_feature")
        return {
            labels_parameter: labels,
            _DisplayMeasurementsRuntimeParameter.require_parameter_name(): CellProfilerObjectMeasurementVectorBinding.for_object(
                request,
                object_ref=object_spec,
                feature_name=feature_name,
                labels=labels,
            )
            .vector()
            .runtime_value,
        }
    image_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the image on which to display the measurements"
    )
    object_input_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Select the input objects"
    )
    image_output_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Name the output image that has the measurements displayed"
    )
    object_or_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Display object or image measurements?"
    )
    measurement_feature_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Measurement to display"
    )
    display_mode_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Display mode"
    )
    background_image_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Display background image?"
    )
    text_color_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Text color")
    font_size_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Font size (points)",
        aliases=("Font size",),
    )
    decimals_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Number of decimals"
    )
    annotation_offset_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Annotation offset (in pixels)",
        aliases=("Annotation offset",),
    )
    colormap_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Color map")
    color_map_scale_choice_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Color map scale"
    )
    color_map_range_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Color map range"
    )
    scientific_notation_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Use scientific notation?"
    )
    font_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Font")
    font_weight_setting: ClassVar[SettingNameFamily] = SettingNameFamily("Font weight")
    image_elements_setting: ClassVar[SettingNameFamily] = SettingNameFamily(
        "Image elements to save"
    )
    object_or_image_parameter: ClassVar[str] = "objects_or_image"
    measurement_feature_parameter: ClassVar[str] = "measurement_feature"
    default_object_or_image: ClassVar[str] = "Object"
    measurement_feature_binding = MeasurementFeatureSettingBinding(
        measurement_feature_setting,
        measurement_feature_parameter,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        SettingToKeywordBinding.input(image_input_setting, ImageArtifactType),
        SettingToKeywordBinding.input(
            object_input_setting,
            ObjectLabelsArtifactType,
            runtime_parameter_name="labels",
        ),
        SettingToKeywordBinding.output(image_output_setting, ImageArtifactType),
        SettingToKeywordBinding(
            object_or_image_setting,
            object_or_image_parameter,
        ),
        measurement_feature_binding,
        SettingToKeywordBinding(display_mode_setting, "display_mode"),
        SettingToKeywordBinding(
            background_image_setting,
            "wants_background_image",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(text_color_setting, "text_color"),
        SettingToKeywordBinding(
            font_size_setting,
            "font_size",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            decimals_setting,
            "decimals",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            annotation_offset_setting,
            "offset",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(colormap_setting, "colormap"),
        SettingToKeywordBinding(
            color_map_scale_choice_setting,
            "color_map_scale_choice",
        ),
        SettingToKeywordBinding(
            scientific_notation_setting,
            "use_scientific_notation",
            parse_cellprofiler_bool,
        ),
    )
    ignored_settings = (image_elements_setting,)

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        unsupported_font_settings = tuple(
            (setting_names(setting)[0], value)
            for setting in (cls.font_setting, cls.font_weight_setting)
            if (value := optional_setting_value(module, setting)) is not None
        )
        if unsupported_font_settings:
            raise NotImplementedError(
                "DisplayDataOnImage font settings are not supported by the public "
                "display_data_on_image callable: "
                f"{unsupported_font_settings!r}."
            )
        if cls.measurement_feature_parameter not in bound.kwargs:
            raise ValueError("DisplayDataOnImage requires a measurement feature.")
        kwargs = dict(bound.kwargs)
        color_map_range = optional_setting_value(module, cls.color_map_range_setting)
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        if color_map_range is not None:
            range_parts = tuple(
                part.strip() for part in color_map_range.split(",") if part.strip()
            )
            if len(range_parts) != 2:
                raise ValueError(
                    "DisplayDataOnImage color-map range must contain exactly two "
                    f"numeric values, got {color_map_range!r}."
                )
            kwargs["color_map_scale_min"] = float(range_parts[0])
            kwargs["color_map_scale_max"] = float(range_parts[1])
            for setting_name in setting_names(cls.color_map_range_setting):
                unmapped_kwargs.pop(
                    normalize_cellprofiler_setting_name(setting_name),
                    None,
                )
        if "text_color" in kwargs:

            kwargs["text_color"] = _coerce_bound_rgb_color(kwargs["text_color"])
        if kwargs.get("colormap") == "Default":
            kwargs["colormap"] = "viridis"
        bound = BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )
        if cls.object_or_image_parameter in bound.kwargs:
            return bound
        return bound.with_kwargs(
            {cls.object_or_image_parameter: cls.default_object_or_image}
        )
