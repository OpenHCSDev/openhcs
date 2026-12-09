from __future__ import annotations

from abc import ABC, abstractmethod
from enum import Enum

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.payload.runtime_array_values import RuntimeArrayData

from openhcs.processing.backends.processors.weighted_projection import (
    NumpyWeightedProjectionKernelPreparation,  # noqa: F401  registry warmup finds the family in its consumer module
    _indexed_weighted_projection,
)


class ColorToGrayScalarOutputProjection(ABC):
    """Own whether a scalar output selects a source channel or derives from all."""

    @abstractmethod
    def channel_output(
        self, image: RuntimeArrayData, *, channel_index: int, output: RuntimeArrayData
    ) -> RuntimeArrayData: ...


class SelectedColorChannelProjection(ColorToGrayScalarOutputProjection):
    def channel_output(
        self, image: RuntimeArrayData, *, channel_index: int, output: RuntimeArrayData
    ) -> RuntimeArrayData:
        return image.metadata.project_channel_payload(
            source_payload=image,
            source_data=image.data,
            channel_index=channel_index,
            channel_data=output,
            channel_axis=-1,
        )


class DerivedColorChannelProjection(ColorToGrayScalarOutputProjection):
    def channel_output(
        self, image: RuntimeArrayData, *, channel_index: int, output: RuntimeArrayData
    ) -> RuntimeArrayData:
        del channel_index
        return image.with_pixels(output,
            metadata=image.metadata.without_axis(ColourAxis),)


class ImageChannelType(Enum):
    def __new__(cls, value: str, projection: type[ColorToGrayScalarOutputProjection]):
        member = object.__new__(cls)
        member._value_ = value
        member._scalar_output_projection = projection()
        return member

    RGB = ("rgb", SelectedColorChannelProjection)
    HSV = ("hsv", DerivedColorChannelProjection)
    CHANNELS = ("numbered_channels", SelectedColorChannelProjection)

    @property
    def scalar_output_projection(self) -> ColorToGrayScalarOutputProjection:
        return self._scalar_output_projection


class ColorToGrayMode(Enum):
    COMBINE = "combine"
    SPLIT = "split"


def combine_color_to_gray(
    image: RuntimeArrayData,
    channel_indices: tuple[int, ...],
    contributions: tuple[float, ...],
) -> np.ndarray:
    if len(channel_indices) != len(contributions):
        raise ValueError("channel_indices and contributions must have same length.")
    color_stack = nhwc_color_stack(image)
    channels = np.asarray(channel_indices, dtype=int)
    weights = np.asarray(contributions, dtype=float) / float(sum(contributions))
    result = _indexed_weighted_projection(
        color_stack, channels, weights, axis=-1,
    )
    return restore_color_to_gray_shape(image, result)


def color_to_gray_combine_output_metadata(image: RuntimeArrayData):
    """Return metadata for a color-to-grayscale semantic collapse."""
    return (
        image.metadata
        .without_unit_interval_intensity_scale()
        .without_axis(ColourAxis)
    )


def split_color_to_gray(
    image: RuntimeArrayData, image_type: ImageChannelType, channel_indices: tuple[int, ...]
) -> tuple[np.ndarray, ...]:
    color_stack = nhwc_color_stack(image).astype(np.float32)
    source_stack = (
        rgb_to_hsv_stack(color_stack)
        if image_type is ImageChannelType.HSV
        else color_stack
    )
    return tuple(
        (
            restore_color_to_gray_shape(
                image, color_to_gray_channel(source_stack, index)
            )
            for index in channel_indices
        )
    )


def color_to_gray_channel(color_stack: np.ndarray, channel_index: int) -> np.ndarray:
    if channel_index >= color_stack.shape[-1]:
        raise ValueError(
            f"ColorToGray channel index {channel_index} is outside payload with {color_stack.shape[-1]} channels."
        )
    return color_stack[..., channel_index]


def nhwc_color_stack(image: RuntimeArrayData) -> np.ndarray:
    """Return NHWC pixels from explicitly declared image layout metadata."""
    image_data = np.asarray(image.data)
    metadata = image.metadata
    channel_axis = metadata.axis_index(ColourAxis, image_data)
    if channel_axis is None:
        raise ValueError(
            "ColorToGray requires a declared colour axis; "
            "array shape cannot declare color semantics."
        )
    channel_last = np.moveaxis(image_data, channel_axis, -1)
    if metadata.declares_colour_samples_plane(image_data):
        if channel_last.ndim != 3:
            raise ValueError(
                "ColorToGray image-plane storage must have one channel and two "
                f"spatial axes, got shape {image_data.shape!r}."
            )
        return channel_last[np.newaxis, ...]
    if channel_axis == 0:
        raise ValueError(
            "ColorToGray metadata cannot declare the leading plane axis as its "
            "source channel axis."
        )
    if channel_last.ndim != 4:
        raise ValueError(
            "ColorToGray image-stack storage must have one plane, one channel, "
            f"and two spatial axes, got shape {image_data.shape!r}."
        )
    return channel_last


def restore_color_to_gray_shape(original: RuntimeArrayData, stack: np.ndarray) -> np.ndarray:
    metadata = original.metadata
    if metadata.declares_colour_samples_plane(original):
        if stack.shape[0] != 1:
            raise ValueError(
                "ColorToGray plane output must contain exactly one projected "
                f"plane, got shape {stack.shape!r}."
            )
        return stack[0]
    if metadata.declares_colour_samples_stack(original):
        return stack
    raise ValueError(
        "ColorToGray output restoration requires declared source channel and "
        "runtime plane-axis metadata."
    )


def normalized_color_to_gray_weights(
    contributions: tuple[float, ...],
) -> tuple[float, ...]:
    total = sum(contributions)
    if total == 0:
        raise ValueError("Contributions cannot all be zero.")
    return tuple((float(contribution) / total for contribution in contributions))


def rgb_to_hsv_stack(rgb_stack: np.ndarray) -> np.ndarray:
    if rgb_stack.shape[-1] < 3:
        raise ValueError("HSV conversion requires at least three RGB channels.")
    rgb = rgb_stack[..., :3]
    if rgb.size and np.nanmax(rgb) > 1.0:
        rgb = rgb / 255.0
    red = rgb[..., 0]
    green = rgb[..., 1]
    blue = rgb[..., 2]
    max_channel = np.maximum(np.maximum(red, green), blue)
    min_channel = np.minimum(np.minimum(red, green), blue)
    delta = max_channel - min_channel
    value = max_channel
    saturation = np.divide(
        delta, max_channel, out=np.zeros_like(delta), where=max_channel != 0
    )
    hue = np.zeros_like(red)
    nonzero_delta = delta != 0
    red_is_max = (max_channel == red) & nonzero_delta
    green_is_max = (max_channel == green) & nonzero_delta
    blue_is_max = (max_channel == blue) & nonzero_delta
    hue[red_is_max] = (green[red_is_max] - blue[red_is_max]) / delta[red_is_max] % 6
    hue[green_is_max] = (blue[green_is_max] - red[green_is_max]) / delta[
        green_is_max
    ] + 2
    hue[blue_is_max] = (red[blue_is_max] - green[blue_is_max]) / delta[blue_is_max] + 4
    hue = hue / 6.0
    return np.stack((hue, saturation, value), axis=-1).astype(np.float32)
