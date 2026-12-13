from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata


CropBoundaryPair = tuple[int | None, int | None] | None


@dataclass(frozen=True, slots=True)
class CropMeasurement:
    """Measurements from one Crop invocation."""

    slice_index: int
    original_area: int
    area_retained: int
    fraction_retained: float


@dataclass(frozen=True, slots=True)
class CropSpatialBounds:
    """Spatial context for a crop output in the parent image domain."""

    offset_yx: tuple[int, int]
    output_shape_yx: tuple[int, int]
    first_last_yx: tuple[int, int, int, int] | None

    def for_bounds_crop_output_metadata(self, input_shape_yx: tuple[int, int], metadata: ImagePayloadMetadata):
        """Handle bounds presence for crop_output_metadata."""
        if self.first_last_yx is None:
            physical_edges = (False, False, False, False)
        else:
            first_row, last_row, first_column, last_column = self.first_last_yx
            top_edge, bottom_edge, left_edge, right_edge = metadata.physical_border_edges_for_shape(input_shape_yx)
            physical_edges = (top_edge and first_row == 0, bottom_edge and last_row == input_shape_yx[0] - 1, left_edge and first_column == 0, right_edge and last_column == input_shape_yx[1] - 1)
        return physical_edges


@dataclass(frozen=True, slots=True)
class CropImageRequest:
    """Nominal request for CellProfiler Crop row/column projection."""

    image: np.ndarray
    crop_mask: np.ndarray
    crop_internal: bool = False

    @classmethod
    def crop(
        cls,
        image: np.ndarray,
        *,
        crop_mask: np.ndarray,
        crop_internal: bool = False,
    ) -> np.ndarray:
        return cls(
            image=image,
            crop_mask=crop_mask,
            crop_internal=crop_internal,
        ).cropped_pixels()

    def cropped_pixels(self) -> np.ndarray:
        i_histogram = self.crop_mask.sum(axis=1)
        i_cumsum = np.cumsum(i_histogram != 0)
        j_histogram = self.crop_mask.sum(axis=0)
        j_cumsum = np.cumsum(j_histogram != 0)
        if i_cumsum[-1] == 0:
            return np.zeros((0, 0), dtype=self.image.dtype)
        if self.crop_internal:
            i_keep = np.argwhere(i_histogram > 0).flatten()
            j_keep = np.argwhere(j_histogram > 0).flatten()
            return self.image[i_keep, :][:, j_keep].copy()
        i_first = int(np.argwhere(i_cumsum == 1)[0][0])
        i_last = int(np.argwhere(i_cumsum == i_cumsum.max())[0][0])
        j_first = int(np.argwhere(j_cumsum == 1)[0][0])
        j_last = int(np.argwhere(j_cumsum == j_cumsum.max())[0][0])
        return self.image[i_first : i_last + 1, j_first : j_last + 1].copy()


def ellipse_cropping(
    orig_image_pixels: np.ndarray,
    ellipse_center: tuple[float, float],
    ellipse_radius: tuple[float, float],
) -> np.ndarray:
    """Return a CP-compatible elliptical crop mask."""
    x_center, y_center = ellipse_center
    x_radius, y_radius = ellipse_radius
    x_max = orig_image_pixels.shape[1]
    y_max = orig_image_pixels.shape[0]
    if x_radius > y_radius:
        dist_x = np.sqrt(x_radius**2 - y_radius**2)
        dist_y = 0
        major_radius = x_radius
    else:
        dist_x = 0
        dist_y = np.sqrt(y_radius**2 - x_radius**2)
        major_radius = y_radius
    focus_1_x, focus_1_y = (x_center - dist_x, y_center - dist_y)
    focus_2_x, focus_2_y = (x_center + dist_x, y_center + dist_y)
    y, x = np.mgrid[0:y_max, 0:x_max]
    d1 = np.sqrt((x - focus_1_x) ** 2 + (y - focus_1_y) ** 2)
    d2 = np.sqrt((x - focus_2_x) ** 2 + (y - focus_2_y) ** 2)
    return d1 + d2 <= major_radius * 2


def rectangle_cropping(
    orig_image_pixels: np.ndarray,
    bounding_box: tuple[int | None, int | None, int | None, int | None],
) -> np.ndarray:
    """Return a CP-compatible rectangular crop mask."""
    cropping = np.ones(orig_image_pixels.shape[:2], bool)
    left, right, top, bottom = bounding_box
    if left and left > 0:
        cropping[:, :left] = False
    if right and right < cropping.shape[1]:
        cropping[:, right:] = False
    if top and top > 0:
        cropping[:top, :] = False
    if bottom and bottom < cropping.shape[0]:
        cropping[bottom:, :] = False
    return cropping


def crop_output_metadata(
    metadata: ImagePayloadMetadata,
    *,
    input_shape_yx: tuple[int, int],
    bounds: CropSpatialBounds,
) -> ImagePayloadMetadata:
    """Return image metadata with exact crop-local physical edge context."""
    physical_edges = bounds.for_bounds_crop_output_metadata(input_shape_yx, metadata)
    return metadata.with_spatial_crop(
        input_shape_yx=input_shape_yx,
        output_shape_yx=bounds.output_shape_yx,
        offset_yx=bounds.offset_yx,
        physical_border_edges_yx=physical_edges,
    )


def object_label_crop_mask(labels: ObjectLabelValue, image: np.ndarray) -> np.ndarray:
    """Return a foreground mask from one already-projected label plane."""
    label_array = object_label_dense_array(labels)
    image_shape = tuple(np.asarray(image).shape[:2])
    if label_array.ndim != 2:
        raise ValueError(
            "Crop object labels must be projected to one 2-D plane, got "
            f"shape {label_array.shape!r}."
        )
    if label_array.shape != image_shape:
        raise ValueError(
            "Crop projected object labels must match the input image XY shape; "
            f"got labels {label_array.shape!r} and image {image_shape!r}."
        )
    return label_array > 0


def rectangle_pair(value: CropBoundaryPair, name: str) -> tuple[int | None, int | None]:
    """Validate and normalize a rectangle boundary pair."""
    if value is None:
        return (None, None)
    if len(value) != 2:
        raise ValueError(f"{name} must contain exactly two values, got {value!r}.")
    return (value[0], value[1])


def float_pair(value: tuple[float, float], name: str) -> tuple[float, float]:
    """Validate and normalize a coordinate pair."""
    if len(value) != 2:
        raise ValueError(f"{name} must contain exactly two values, got {value!r}.")
    return (float(value[0]), float(value[1]))
