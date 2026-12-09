from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from polystore.base import ImageSamplingResult
from python_introspect import JsonValue, to_jsonable

from openhcs.domains.microscopy.plate.plate_image_records import PlateImageRecord

JsonLike = str | int | float | bool | None


@dataclass(frozen=True)
class PlateImageSample:
    """Bounded pixel sample and summary statistics for one plate image."""

    record: PlateImageRecord
    shape: tuple[int, ...]
    resolution_shape: tuple[int, ...]
    dtype: str
    minimum: JsonLike
    maximum: JsonLike
    mean: float | None
    sample_origin_yx: tuple[int, int]
    sample_shape: tuple[int, ...]
    selected_resolution_index: int
    resolution_count: int
    downsample_yx: tuple[float, float]
    statistics_scope: str
    sample_included: bool
    sample_values: JsonValue = ()
    sample_omitted_reason: str | None = None


class PlateImageSampler:
    """Read and summarize plate images through a resolved image inventory record."""

    @staticmethod
    def sample(
        record: PlateImageRecord,
        image: object,
        *,
        y: int = 0,
        x: int = 0,
        height: int = 32,
        width: int = 32,
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> PlateImageSample:
        if y < 0 or x < 0:
            raise ValueError("Sample origin y/x must be nonnegative.")
        if height <= 0 or width <= 0:
            raise ValueError("Sample height/width must be positive.")
        if max_array_elements < 0:
            raise ValueError("max_array_elements must be nonnegative.")

        array = np.asarray(image)
        if array.ndim < 2:
            raise ValueError(
                f"Plate image {record.source_path!r} must have at least 2 dimensions."
            )

        y_stop = min(array.shape[-2], y + height)
        x_stop = min(array.shape[-1], x + width)
        sample = array[..., y:y_stop, x:x_stop]
        return PlateImageSampler._summarize(
            record,
            sample,
            statistics_array=array,
            source_shape=tuple(int(value) for value in array.shape),
            resolution_shape=tuple(int(value) for value in array.shape),
            sample_origin_yx=(int(y), int(x)),
            selected_resolution_index=0,
            resolution_count=1,
            downsample_yx=(1.0, 1.0),
            statistics_scope="source_resolution",
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    @staticmethod
    def from_storage_sample(
        record: PlateImageRecord,
        sampled: ImageSamplingResult,
        *,
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> PlateImageSample:
        """Summarize pixels already bounded by the owning data source."""

        if max_array_elements < 0:
            raise ValueError("max_array_elements must be nonnegative.")
        sample = np.asarray(sampled.data)
        statistics_array = np.asarray(sampled.statistics_data)
        if sample.ndim < 2:
            raise ValueError(
                f"Plate image {record.source_path!r} must have at least 2 dimensions."
            )
        return PlateImageSampler._summarize(
            record,
            sample,
            statistics_array=statistics_array,
            source_shape=sampled.source_shape,
            resolution_shape=sampled.resolution_shape,
            sample_origin_yx=sampled.sample_origin_yx,
            selected_resolution_index=sampled.selected_resolution_index,
            resolution_count=sampled.resolution_count,
            downsample_yx=sampled.downsample_yx,
            statistics_scope=sampled.statistics_scope.value,
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    @staticmethod
    def _summarize(
        record: PlateImageRecord,
        sample: np.ndarray,
        *,
        statistics_array: np.ndarray,
        source_shape: tuple[int, ...],
        resolution_shape: tuple[int, ...],
        sample_origin_yx: tuple[int, int],
        selected_resolution_index: int,
        resolution_count: int,
        downsample_yx: tuple[float, float],
        statistics_scope: str,
        include_array_values: bool,
        max_array_elements: int,
    ) -> PlateImageSample:
        sample_included = include_array_values and sample.size <= max_array_elements
        omitted_reason = None
        sample_values: JsonValue = ()
        if sample_included:
            sample_values = to_jsonable(sample)
        elif not include_array_values:
            omitted_reason = "include_array_values is false"
        else:
            omitted_reason = (
                f"sample has {sample.size} elements, above max_array_elements="
                f"{max_array_elements}"
            )

        return PlateImageSample(
            record=record,
            shape=tuple(int(value) for value in source_shape),
            resolution_shape=tuple(int(value) for value in resolution_shape),
            dtype=str(sample.dtype),
            minimum=(
                to_jsonable(statistics_array.min())
                if statistics_array.size
                else None
            ),
            maximum=(
                to_jsonable(statistics_array.max())
                if statistics_array.size
                else None
            ),
            mean=(float(statistics_array.mean()) if statistics_array.size else None),
            sample_origin_yx=sample_origin_yx,
            sample_shape=tuple(int(value) for value in sample.shape),
            selected_resolution_index=selected_resolution_index,
            resolution_count=resolution_count,
            downsample_yx=downsample_yx,
            statistics_scope=statistics_scope,
            sample_included=sample_included,
            sample_values=sample_values,
            sample_omitted_reason=omitted_reason,
        )
