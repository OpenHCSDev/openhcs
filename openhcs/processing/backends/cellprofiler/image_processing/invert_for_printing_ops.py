"""Channel inversion kernel and mode enums for CellProfiler invert-for-printing."""

from __future__ import annotations

from enum import Enum

import numpy as np

from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.axes.axis_declarations import ColourAxis
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_array_values import RuntimeArrayData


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
