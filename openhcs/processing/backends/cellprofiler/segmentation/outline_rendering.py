from __future__ import annotations

from collections.abc import Sequence
from enum import Enum

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.object_labels.object_label_storage import (
    ObjectLabelStorageStrategy,
    object_label_dense_array,
)
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.util.numba_runtime import njit

from openhcs.processing.backends.cellprofiler.image_processing.image_geometry import (
    align_binary_mask_to_shape,
    align_label_plane_to_shape,
)


@njit(cache=True)
def _outline_numba(labels: np.ndarray) -> np.ndarray:
    height, width = labels.shape
    output = np.zeros((height, width), dtype=labels.dtype)
    for y in range(height):
        for x in range(width):
            center = labels[y, x]
            if center <= 0:
                continue
            min_label = center
            max_label = center
            for dy in range(-1, 2):
                ny = y + dy
                for dx in range(-1, 2):
                    nx = x + dx
                    if ny < 0 or ny >= height or nx < 0 or (nx >= width):
                        value = 0
                    else:
                        value = labels[ny, nx]
                    if value < min_label:
                        min_label = value
                    if value > max_label:
                        max_label = value
            if max_label != min_label:
                output[y, x] = center
    return output


class LineMode(Enum):
    """Closed CellProfiler outline boundary modes."""

    INNER = ("inner", "Inner")
    OUTER = ("outer", "Outer")
    THICK = ("thick", "Thick")

    @property
    def skimage_mode(self) -> str:
        return self.value[0]


class OutlineDisplayMode(Enum):
    """Closed CellProfiler outline display modes."""

    COLOR = ("color", "Color")
    GRAYSCALE = ("grayscale", "Grayscale")

    def base_image(
        self,
        *,
        image_sources: tuple[np.ndarray, ...],
        object_labels: Sequence[ObjectLabelValue],
        blank_image: bool,
    ) -> np.ndarray:
        """Build the float32 rendering canvas for this display mode."""
        import skimage.color
        from skimage import img_as_float

        if blank_image:
            shape = _blank_shape(image_sources, object_labels)
            if self is OutlineDisplayMode.COLOR:
                return np.zeros((*shape, 3), dtype=np.float32)
            return np.zeros(shape, dtype=np.float32)
        if not image_sources:
            raise ValueError("OverlayOutlines requires a base image outside blank mode.")
        base = img_as_float(image_sources[0])
        if self is OutlineDisplayMode.COLOR:
            if base.ndim == 2:
                return skimage.color.gray2rgb(base).astype(np.float32)
            return base.astype(np.float32)
        if base.ndim == 3:
            return skimage.color.rgb2gray(base).astype(np.float32)
        return base.astype(np.float32)

    def paint_mask(
        self,
        output: np.ndarray,
        mask: np.ndarray,
        color: tuple[float, float, float],
        outline_intensity: float,
    ) -> np.ndarray:
        """Paint one boolean boundary mask onto the canvas for this mode."""
        import skimage.color

        if self is OutlineDisplayMode.COLOR:
            if output.ndim == 2:
                output = skimage.color.gray2rgb(output)
            output[mask] = color
            return output
        output[mask] = outline_intensity
        return output

    def finalize_output(self, output: np.ndarray) -> np.ndarray:
        """Finalize rendered pixels in the dimensionality owned by this mode."""
        import skimage.color

        if self is OutlineDisplayMode.GRAYSCALE and output.ndim == 3:
            return skimage.color.rgb2gray(output).astype(np.float32)
        return output.astype(np.float32)

    def colour_sample_position(self) -> int | None:
        """Return colour-sample axis presence for output payload metadata."""
        return -1 if self is OutlineDisplayMode.COLOR else None


def _blank_shape(
    image_sources: tuple[np.ndarray, ...], object_labels: Sequence[ObjectLabelValue]
) -> tuple[int, ...]:
    if object_labels:
        labels = object_label_dense_array(next(iter(object_labels)))
        if labels.ndim != 2:
            raise ValueError(
                "OverlayOutlines requires runtime-projected 2-D object labels."
            )
        return tuple(labels.shape)
    if image_sources:
        return tuple(image_sources[0].shape[:2])
    raise ValueError("OverlayOutlines blank mode requires an outline source.")


def _draw_object_labels(
    output: np.ndarray,
    labels: ObjectLabelValue,
    color: tuple[float, float, float],
    *,
    outline_intensity: float,
    display_mode: OutlineDisplayMode,
    line_mode: LineMode,
) -> np.ndarray:
    import skimage.segmentation

    for label_plane in ObjectLabelStorageStrategy.for_value(labels).rendering_layers(
        source_spatial_shape_yx=labels.source_spatial_shape_yx,
    ):
        if label_plane.ndim != 2:
            raise ValueError(
                "OverlayOutlines requires runtime-projected 2-D object labels."
            )
        labels_2d = align_label_plane_to_shape(label_plane, output.shape[:2])
        boundaries = skimage.segmentation.find_boundaries(
            labels_2d, mode=line_mode.skimage_mode
        )
        if np.any(boundaries):
            output = display_mode.paint_mask(
                output, boundaries, color, outline_intensity
            )
    return output


def _draw_outline_image(
    output: np.ndarray,
    outline_image: RuntimeArrayData,
    color: tuple[float, float, float],
    *,
    outline_intensity: float,
    display_mode: OutlineDisplayMode,
) -> np.ndarray:
    mask = _outline_image_mask(outline_image)
    mask = align_binary_mask_to_shape(mask, output.shape[:2])
    return display_mode.paint_mask(output, mask, color, outline_intensity)


def _outline_image_mask(outline_image: RuntimeArrayData) -> np.ndarray:
    outline_image = ImagePayload.of(outline_image)
    mask = np.asarray(outline_image.data) > 0
    channel_axis = outline_image.metadata.axis_index(ColourAxis, 
        outline_image
    )
    return mask if channel_axis is None else np.any(mask, axis=channel_axis)
