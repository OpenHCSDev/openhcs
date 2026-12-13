from __future__ import annotations

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.axes.axis_declarations import Axis, ColourAxis
from arraypipe.callable.object_label_execution_modes import MatchImageStackLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_execution_modes import ImagePayloadExecutionMode
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)
from arraypipe.steps.function_runtime import RuntimeCallableKwargs

from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectArtifactInputModule
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_float,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_images import (
    ImageMode,
    ImageModeRenderer,
)


class OverlayObjectsModule(ObjectArtifactInputModule):
    module_name = "OverlayObjects"
    function_name = "overlay_objects"
    input_image_setting = SettingNameFamily(
        "Select the input image", aliases=("Input",)
    )
    input_objects_setting = SettingNameFamily(
        "Select objects to display", aliases=("Objects",)
    )
    output_image_setting = SettingNameFamily("Name the output image")
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        input_objects_binding,
        SettingToKeywordBinding("Opacity", "opacity", parse_cellprofiler_float),
    )
    ignored_settings = (output_image_setting,)

    @classmethod
    def execution_mode(
        cls,
        default: type[ImagePayloadExecutionMode],
        *,
        image: RuntimeArrayData,
        kwargs: RuntimeCallableKwargs,
        variable_components: tuple[type[Axis], ...],
    ) -> type[ImagePayloadExecutionMode]:
        """Preserve one payload-scoped object volume as one invocation."""

        del image, variable_components
        labels = kwargs[cls.input_objects_binding.require_runtime_parameter_name()]
        return ImagePayload.of(labels).resolve_label_execution_mode(default)


@numpy(contract=FlexibleContract)
@object_label_input_execution_mode(MatchImageStackLabels)
@special_inputs("labels")
def overlay_objects(
    image: ImagePayload,
    labels: ObjectLabelValue,
    opacity: float = 0.3,
    max_label: int | None = None,
    seed: int | None = None,
    colormap: str = "jet",
) -> np.ndarray:
    """Overlay object labels onto a 2-D image or one 3-D image volume.

    Args:
        labels: Two-dimensional label image or three-dimensional label volume whose
            regions receive colored overlays.
        max_label: Upper label ID used to normalize colormap sampling; omit to use
            the largest observed positive label.
        seed: Optional random seed for reproducible stochastic colormap behavior;
            omit for deterministic named colormaps.
        colormap: Matplotlib colormap name used to assign RGB colors across positive
            object labels.
    """
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError("OverlayObjects requires a runtime-projected ObjectLabelValue.")
    label_data = object_label_dense_array(labels, dtype=np.int32)
    image_data = np.asarray(image.data)
    channel_axis = image.metadata.axis_index(ColourAxis, image)
    grayscale = (
        np.mean(image_data, axis=channel_axis)
        if channel_axis is not None
        else image_data
    )
    renderer = ImageModeRenderer.for_enum_member(ImageMode.COLOR)
    label_count = int(label_data.max()) if max_label is None else int(max_label)
    del seed
    colors = renderer.blend_palette(colormap, label_count)
    overlay = renderer.blend_image(
        grayscale,
        label_data,
        opacity=opacity,
        colors=colors,
    )
    return image.with_pixels(overlay,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)
