from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    GroupLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import ColourAxis, TileAxis
from openhcs.core.callable.processing_contracts import Pure3DContract
from openhcs.core.memory.decorators import numpy
from openhcs.core.payload.aligned_image_contexts import AlignedImageSliceContext
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.pipeline.function_contracts import composed_image_payload
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
    ValidatedHighConfidenceModule,
)
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import required_setting_value
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
)


class OutputMode(Enum):
    """InvertForPrinting output layout."""

    COLOR = "color"
    GRAYSCALE = "grayscale"


class InvertInputMode(Enum):
    """InvertForPrinting input layout."""

    COLOR = "color"
    GRAYSCALE = "grayscale"


def _invert_for_printing_channels(
    image: RuntimeArrayData,
    *,
    input_mode: InvertInputMode,
    use_red_input: bool,
    use_green_input: bool,
    use_blue_input: bool,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return CellProfiler red, green, and blue input planes."""

    image_data = np.asarray(image.data)
    if input_mode is InvertInputMode.COLOR:
        if image_data.ndim != 3 or image_data.shape[-1] != 3:
            raise ValueError(
                "InvertForPrinting color input requires an HxWx3 image, got "
                f"shape {image_data.shape!r}."
            )
        return tuple(image_data[..., index] for index in range(3))

    enabled_inputs = (use_red_input, use_green_input, use_blue_input)
    enabled_count = sum(enabled_inputs)
    if enabled_count == 0:
        raise ValueError(
            "InvertForPrinting grayscale input requires at least one enabled image."
        )
    grayscale_stack = (
        image_data[np.newaxis, ...]
        if enabled_count == 1 and image_data.ndim == 2
        else image_data
    )
    if grayscale_stack.ndim != 3 or grayscale_stack.shape[0] != enabled_count:
        raise ValueError(
            "InvertForPrinting grayscale input requires one leading plane per "
            f"enabled channel; expected {enabled_count}, got shape "
            f"{grayscale_stack.shape!r}."
        )
    height, width = grayscale_stack.shape[1:]
    zero = np.zeros((height, width), dtype=grayscale_stack.dtype)
    planes = iter(grayscale_stack)
    return tuple(next(planes) if enabled else zero for enabled in enabled_inputs)


def _invert_for_printing_result(
    image: RuntimeArrayData,
    *,
    input_mode: InvertInputMode,
    use_red_input: bool,
    use_green_input: bool,
    use_blue_input: bool,
    output_mode: OutputMode,
    output_red: bool,
    output_green: bool,
    output_blue: bool,
    red_output_name: str,
    green_output_name: str,
    blue_output_name: str,
    color_output_name: str,
) -> RuntimeArrayData | AlignedImageStack | None:
    red_image, green_image, blue_image = _invert_for_printing_channels(
        image,
        input_mode=input_mode,
        use_red_input=use_red_input,
        use_green_input=use_green_input,
        use_blue_input=use_blue_input,
    )
    inverted_channels = (
        ((1.0 - green_image) * (1.0 - blue_image)).astype(np.float32),
        ((1.0 - red_image) * (1.0 - blue_image)).astype(np.float32),
        ((1.0 - red_image) * (1.0 - green_image)).astype(np.float32),
    )
    if output_mode is OutputMode.COLOR:
        outputs = (
            image.with_pixels(np.stack(inverted_channels, axis=-1),
                metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),),
        )
        output_names = (color_output_name,)
    else:
        enabled_outputs = (output_red, output_green, output_blue)
        output_names = tuple(
            name
            for enabled, name in zip(
                enabled_outputs,
                (red_output_name, green_output_name, blue_output_name),
                strict=True,
            )
            if enabled
        )
        output_metadata = image.metadata.without_axis(ColourAxis)
        outputs = tuple(
            image.with_pixels(output,
                metadata=output_metadata,)
            for enabled, output in zip(
                enabled_outputs,
                inverted_channels,
                strict=True,
            )
            if enabled
        )
    if not outputs:
        return None
    if any(not name.strip() for name in output_names):
        raise ValueError("InvertForPrinting output image names cannot be blank.")
    return pack_aligned_image_outputs(
        outputs,
        slice_contexts=tuple(
            AlignedImageSliceContext.independent_main_flow(
                name,
                artifact_kind=ImageArtifactType.value,
            )
            for name in output_names
        ),
    )


@composed_image_payload
@numpy(contract=Pure3DContract)
def invert_for_printing(
    image: ImagePayload,
    input_mode: InvertInputMode = InvertInputMode.COLOR,
    use_red_input: bool = True,
    use_green_input: bool = True,
    use_blue_input: bool = True,
    output_mode: OutputMode = OutputMode.COLOR,
    output_red: bool = True,
    output_green: bool = True,
    output_blue: bool = True,
    red_output_name: str = "InvertedRed",
    green_output_name: str = "InvertedGreen",
    blue_output_name: str = "InvertedBlue",
    color_output_name: str = "InvertedColor",
) -> np.ndarray | AlignedImageStack | None:
    """Invert fluorescent channels into the exact selected named outputs."""

    return _invert_for_printing_result(
        image,
        input_mode=input_mode,
        use_red_input=use_red_input,
        use_green_input=use_green_input,
        use_blue_input=use_blue_input,
        output_mode=output_mode,
        output_red=output_red,
        output_green=output_green,
        output_blue=output_blue,
        red_output_name=red_output_name,
        green_output_name=green_output_name,
        blue_output_name=blue_output_name,
        color_output_name=color_output_name,
    )


@composed_image_payload
@numpy(contract=Pure3DContract)
def invert_for_printing_grayscale(
    image: ImagePayload,
    input_mode: InvertInputMode = InvertInputMode.COLOR,
    use_red_input: bool = True,
    use_green_input: bool = True,
    use_blue_input: bool = True,
    output_mode: OutputMode = OutputMode.GRAYSCALE,
    output_red: bool = True,
    output_green: bool = True,
    output_blue: bool = True,
    red_output_name: str = "InvertedRed",
    green_output_name: str = "InvertedGreen",
    blue_output_name: str = "InvertedBlue",
    color_output_name: str = "InvertedColor",
) -> np.ndarray | AlignedImageStack:
    """Invert into one or more enabled grayscale output channels."""

    if output_mode is not OutputMode.GRAYSCALE:
        raise ValueError("invert_for_printing_grayscale requires grayscale output.")
    result = _invert_for_printing_result(
        image,
        input_mode=input_mode,
        use_red_input=use_red_input,
        use_green_input=use_green_input,
        use_blue_input=use_blue_input,
        output_mode=output_mode,
        output_red=output_red,
        output_green=output_green,
        output_blue=output_blue,
        red_output_name=red_output_name,
        green_output_name=green_output_name,
        blue_output_name=blue_output_name,
        color_output_name=color_output_name,
    )
    if result is None:
        raise ValueError(
            "invert_for_printing_grayscale requires at least one enabled output."
        )
    return result


@composed_image_payload
@numpy(contract=Pure3DContract)
def invert_for_printing_without_output(
    image: ImagePayload,
    input_mode: InvertInputMode = InvertInputMode.COLOR,
    use_red_input: bool = True,
    use_green_input: bool = True,
    use_blue_input: bool = True,
    output_mode: OutputMode = OutputMode.GRAYSCALE,
    output_red: bool = False,
    output_green: bool = False,
    output_blue: bool = False,
    red_output_name: str = "InvertedRed",
    green_output_name: str = "InvertedGreen",
    blue_output_name: str = "InvertedBlue",
    color_output_name: str = "InvertedColor",
) -> None:
    """Execute the valid grayscale topology that retains no output images."""

    result = _invert_for_printing_result(
        image,
        input_mode=input_mode,
        use_red_input=use_red_input,
        use_green_input=use_green_input,
        use_blue_input=use_blue_input,
        output_mode=output_mode,
        output_red=output_red,
        output_green=output_green,
        output_blue=output_blue,
        red_output_name=red_output_name,
        green_output_name=green_output_name,
        blue_output_name=blue_output_name,
        color_output_name=color_output_name,
    )
    if result is not None:
        raise ValueError(
            "invert_for_printing_without_output requires all grayscale outputs disabled."
        )
    return None


class InvertForPrintingModule(
    ValidatedHighConfidenceModule, CellProfilerModule,
):
    module_name = "InvertForPrinting"
    function_name = "invert_for_printing"
    function_variants = (
        "invert_for_printing_grayscale",
        "invert_for_printing_without_output",
    )
    group_by_role = TileAxis

    input_mode_setting = "Input image type"
    red_input_flag_setting = "Use a red image?"
    red_input_setting = "Select the red image"
    green_input_flag_setting = "Use a green image?"
    green_input_setting = "Select the green image"
    blue_input_flag_setting = "Use a blue image?"
    blue_input_setting = "Select the blue image"
    color_input_setting = "Select the color image"
    output_mode_setting = "Output image type"
    red_output_flag_setting = 'Select "*Yes*" to produce a red image.'
    red_output_setting = "Name the red image"
    green_output_flag_setting = 'Select "*Yes*" to produce a green image.'
    green_output_setting = "Name the green image"
    blue_output_flag_setting = 'Select "*Yes*" to produce a blue image.'
    blue_output_setting = "Name the blue image"
    color_output_setting = "Name the inverted color image"

    @dataclass(frozen=True, slots=True)
    class Channel:
        """One exact grayscale input/output channel declaration."""

        input_flag_setting: str
        input_binding: SettingToKeywordBinding
        output_flag_setting: str
        output_binding: SettingToKeywordBinding

    red_channel = Channel(
        red_input_flag_setting,
        SettingToKeywordBinding.input(
            red_input_setting,
            ImageArtifactType,
        ),
        red_output_flag_setting,
        SettingToKeywordBinding.output(
            red_output_setting,
            ImageArtifactType,
            "red_output_name",
        ),
    )
    green_channel = Channel(
        green_input_flag_setting,
        SettingToKeywordBinding.input(
            green_input_setting,
            ImageArtifactType,
        ),
        green_output_flag_setting,
        SettingToKeywordBinding.output(
            green_output_setting,
            ImageArtifactType,
            "green_output_name",
        ),
    )
    blue_channel = Channel(
        blue_input_flag_setting,
        SettingToKeywordBinding.input(
            blue_input_setting,
            ImageArtifactType,
        ),
        blue_output_flag_setting,
        SettingToKeywordBinding.output(
            blue_output_setting,
            ImageArtifactType,
            "blue_output_name",
        ),
    )
    rgb_channels = (red_channel, green_channel, blue_channel)
    color_input_binding = SettingToKeywordBinding.input(
        color_input_setting,
        ImageArtifactType,
    )
    color_output_binding = SettingToKeywordBinding.output(
        color_output_setting,
        ImageArtifactType,
        "color_output_name",
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        *(channel.input_binding for channel in rgb_channels),
        color_input_binding,
        *(channel.output_binding for channel in rgb_channels),
        color_output_binding,
        SettingToKeywordBinding(
            input_mode_setting,
            "input_mode",
            cellprofiler_enum_setting_parser(InvertInputMode),
        ),
        *(
            SettingToKeywordBinding(
                channel.input_flag_setting,
                parameter_name,
                parse_cellprofiler_bool,
            )
            for channel, parameter_name in zip(
                rgb_channels,
                ("use_red_input", "use_green_input", "use_blue_input"),
                strict=True,
            )
        ),
        SettingToKeywordBinding(
            output_mode_setting,
            "output_mode",
            cellprofiler_enum_setting_parser(OutputMode),
        ),
        *(
            SettingToKeywordBinding(
                channel.output_flag_setting,
                parameter_name,
                parse_cellprofiler_bool,
            )
            for channel, parameter_name in zip(
                rgb_channels,
                ("output_red", "output_green", "output_blue"),
                strict=True,
            )
        ),
    )

    @classmethod
    def input_mode(cls, module: ModuleBlock) -> InvertInputMode:
        return coerce_cellprofiler_enum(
            InvertInputMode,
            required_setting_value(module, cls.input_mode_setting),
        )

    @classmethod
    def output_mode(cls, module: ModuleBlock) -> OutputMode:
        return coerce_cellprofiler_enum(
            OutputMode,
            required_setting_value(module, cls.output_mode_setting),
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        if cls.input_mode(module) is InvertInputMode.COLOR:
            active_inputs = (cls.color_input_binding,)
        else:
            active_inputs = tuple(
                channel.input_binding
                for channel in cls.rgb_channels
                if parse_cellprofiler_bool(
                    required_setting_value(module, channel.input_flag_setting)
                )
            )
        if not active_inputs:
            raise ValueError(
                f"InvertForPrinting({module.module_num}) grayscale input requires "
                "at least one enabled image."
            )
        if cls.output_mode(module) is OutputMode.COLOR:
            active_outputs = (cls.color_output_binding,)
        else:
            active_outputs = tuple(
                channel.output_binding
                for channel in cls.rgb_channels
                if parse_cellprofiler_bool(
                    required_setting_value(module, channel.output_flag_setting)
                )
            )
        selected = frozenset((*active_inputs, *active_outputs))
        declared_images = frozenset(
            cls.declared_artifact_bindings(artifact_type=ImageArtifactType)
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in declared_images or binding in selected
        )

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
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Use the first active input as the composed output's parent context."""

        del cls, module, invocation_key, step_context, binding, name, output_position
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if not image_inputs:
            raise ValueError("InvertForPrinting requires at least one image input.")
        return (GroupLineageSourceRelation(source=image_inputs[0].ref()),)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the callable from the declared output mode and channel flags."""

        del contract, source_bindings
        mode = cls.output_mode(module)
        if mode is OutputMode.COLOR:
            return cls.require_callable()
        has_grayscale_output = any(
            parse_cellprofiler_bool(
                required_setting_value(module, channel.output_flag_setting)
            )
            for channel in cls.rgb_channels
        )
        return cls.require_callable(
            cls.function_variants[0]
            if has_grayscale_output
            else cls.function_variants[1]
        )
