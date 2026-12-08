from __future__ import annotations

import numpy as np

from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_models import (
    ColocalizationImagePairContext,
    ColocalizationMeasurements,
    ColocalizationThresholdMaskGroup,
    ColocalizationThresholdMaskRuntimeOutput,
)


def _colocalization_image_measurement_rows(
    measurement: ColocalizationMeasurements,
) -> DataclassMeasurementColumnarRows:
    """Return one exact image-scoped row from its nominal dataclass schema."""
    return DataclassMeasurementColumnarRows(
        (measurement,),
        row_type=ColocalizationMeasurements,
    )


def _pixel_dtype_threshold(pixels: np.ndarray, threshold: float) -> float:
    """Round scalar thresholds into the pixel dtype before bin comparisons."""
    return float(np.asarray(threshold, dtype=np.asarray(pixels).dtype).item())


def _cellprofiler_float_pixels(image: np.ndarray) -> np.ndarray:
    """Return image pixels in CellProfiler's native float image domain."""
    return ColocalizationImagePairContext.cellprofiler_float_pixels(image)


def _colocalization_unit_interval_scale(
    image: object, channel_1: int, channel_2: int
) -> int | None:
    """Return a shared proof scale when both channels are exact unit interval."""
    metadata = image.metadata
    first_scale = metadata.unit_interval_intensity_scale_for_source_plane(channel_1)
    second_scale = metadata.unit_interval_intensity_scale_for_source_plane(channel_2)
    if first_scale is None or second_scale is None:
        return None
    if int(first_scale) != int(second_scale):
        return None
    return int(first_scale)


def _colocalization_threshold_mask_canonical_output(
    image: RuntimeArrayData,
    *,
    threshold_mask_groups: tuple[ColocalizationThresholdMaskGroup, ...],
    threshold_mask_outputs: tuple[ColocalizationThresholdMaskRuntimeOutput, ...],
    fallback_channel_index: int,
) -> RuntimeArrayData | AlignedImageStack:
    """Return saved masks in contract order or the ordinary fallback image."""

    runtime_groups = tuple(request.group for request in threshold_mask_outputs)
    if threshold_mask_groups != runtime_groups:
        raise ValueError(
            "MeasureColocalization runtime mask outputs do not match the public "
            f"saved-mask groups: {runtime_groups!r} != {threshold_mask_groups!r}."
        )
    image_data = np.asarray(image.data)
    if not threshold_mask_outputs:
        return image.metadata.project_channel_payload(
            image,
            image_data,
            fallback_channel_index,
        )
    return pack_aligned_image_outputs(
        tuple(
            _colocalization_threshold_mask(image, request)
            for request in threshold_mask_outputs
        )
    )


def _colocalization_threshold_mask(
    image: RuntimeArrayData,
    request: ColocalizationThresholdMaskRuntimeOutput,
) -> RuntimeArrayData:
    """Apply CellProfiler's whole-image or per-object percentage threshold."""

    image_data = np.asarray(image.data)
    if image_data.ndim < 3:
        raise ValueError(
            "MeasureColocalization saved masks require a composed channel image, "
            f"got shape {image_data.shape!r}."
        )
    if not 0 <= request.source_channel_index < image_data.shape[0]:
        raise ValueError(
            "MeasureColocalization saved-mask source channel is outside the "
            f"composed image: {request.source_channel_index} for "
            f"{image_data.shape[0]} channels."
        )
    pixels = np.asarray(image_data[request.source_channel_index])
    valid_mask = np.isfinite(pixels)
    payload_mask = image.mask
    if payload_mask is not None:
        mask_array = np.asarray(payload_mask, dtype=bool)
        if mask_array.shape == image_data.shape:
            valid_mask &= mask_array[request.source_channel_index]
        elif mask_array.shape == pixels.shape:
            valid_mask &= mask_array
        else:
            raise ValueError(
                "MeasureColocalization saved-mask image mask does not match its "
                f"source plane: {mask_array.shape!r} for {pixels.shape!r}."
            )
    output = np.zeros(pixels.shape, dtype=bool)
    if np.any(valid_mask):
        threshold_fraction = float(request.group.threshold_percent) / 100.0
        request.for_request_colocalization_threshold_mask(threshold_fraction, output, valid_mask, pixels)
    return _colocalization_source_plane_output(
        image,
        image_data,
        request.source_channel_index,
        output,
    )


def _colocalization_source_plane_output(
    image: RuntimeArrayData,
    image_data: np.ndarray,
    source_channel_index: int,
    output_data: np.ndarray,
) -> RuntimeArrayData:
    """Attach one declared composed-image source plane to a derived output."""

    return image.metadata.plane_axis.colocalization_source_plane_output(
        image, image_data, source_channel_index, output_data
    )


def _divide_measurements(numerator: object, denominator: object) -> np.ndarray:
    numerator_array = np.asarray(numerator, dtype=float)
    denominator_array = np.asarray(denominator, dtype=float)
    with np.errstate(divide="ignore", invalid="ignore"):
        return numerator_array / denominator_array
