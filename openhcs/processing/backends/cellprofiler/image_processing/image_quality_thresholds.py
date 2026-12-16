"""Image quality threshold calculations."""

from __future__ import annotations

from collections.abc import Callable
from enum import Enum

import numpy as np

from openhcs.processing.backends.cellprofiler.image_processing.image_quality_backend import image_quality_has_multiple_unique_values
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitive_backends import (
    ThresholdPrimitiveBackendStrategy,
    threshold_primitives,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import (
    running_variance_numba,
    sorted_three_class_otsu_thresholds,
    sorted_three_class_threshold_grid,
)


class ImageQualityOtsuObjective(Enum):
    """Objective used to select a CellProfiler image-quality Otsu threshold."""

    _descriptor_token: str

    WEIGHTED_VARIANCE = ("Weighted variance", "W")
    ENTROPY = ("Entropy", "S")

    def __new__(cls, value: str, descriptor_token: str) -> ImageQualityOtsuObjective:
        member = object.__new__(cls)
        member._value_ = value
        member._descriptor_token = descriptor_token
        return member

    @property
    def descriptor_token(self) -> str:
        """Return the token used by CellProfiler threshold feature names."""
        return self._descriptor_token


def _sorted_otsu_threshold(
    values: np.ndarray,
    *,
    entropy: bool,
    bins: int = 256,
) -> float:
    data = np.sort(np.asarray(values).ravel())
    if data.size <= 1:
        return float(data[0]) if data.size else 0.0
    bins = min(bins, len(data))
    step = len(data) // bins
    variance = running_variance_numba(data)
    reverse_variance = np.flipud(running_variance_numba(np.flipud(data)))
    thresholds = data[1 : len(data) : step]
    if entropy:
        low_weight = np.arange(0, len(data) - 1, step)
        high_weight = len(data) - np.arange(1, len(data), step)
        with np.errstate(divide="ignore", invalid="ignore"):
            low_score = low_weight * np.log(
                (variance[0 : len(data) - 1 : step] + 1.0 / 512.0)
                * low_weight
                * np.sqrt(2 * np.pi * np.e)
            )
            high_score = high_weight * np.log(
                (reverse_variance[1 : len(data) : step] + 1.0 / 512.0)
                * high_weight
                * np.sqrt(2 * np.pi * np.e)
            )
        low_score[np.isnan(low_score)] = 0
        high_score[np.isnan(high_score)] = 0
    else:
        low_score = variance[0 : len(data) - 1 : step] * np.arange(
            0, len(data) - 1, step
        )
        high_score = reverse_variance[1 : len(data) : step] * (
            len(data) - np.arange(1, len(data), step)
        )
    scores = low_score + high_score
    index = int(np.flatnonzero(scores == np.min(scores))[0]) if scores.size else 0
    low_index = max(0, index - 1)
    high_index = min(len(thresholds) - 1, index + 1)
    return float((thresholds[low_index] + thresholds[high_index]) / 2)


def _entropy_score(
    variance: np.ndarray,
    bins: int,
    weight: np.ndarray | None = None,
    *,
    decimate: bool = True,
) -> np.ndarray:
    if weight is None:
        count = len(variance)
        weight = np.arange(0, count, count // bins) / float(count)
    if decimate:
        count = len(variance)
        variance = variance[0 : count : count // bins]
    with np.errstate(divide="ignore", invalid="ignore"):
        score = weight * np.log(variance * weight * np.sqrt(2 * np.pi * np.e))
    score[np.isnan(score)] = np.inf
    return score


def _sorted_three_class_thresholds(
    values: np.ndarray,
    *,
    entropy: bool,
    bins: int = 128,
) -> tuple[float, float]:
    if not entropy:
        return sorted_three_class_otsu_thresholds(values, bins=bins)
    grid = sorted_three_class_threshold_grid(values, bins=bins, drop_nan=False)
    if grid is None:
        return 0.0, 0.0
    data, bins, step, thresholds, variance, reverse_variance, cumulative, cumulative_squared = grid
    low_score = _entropy_score(variance + 1.0 / 512.0, bins)
    high_score = np.flipud(
        _entropy_score(np.flipud(reverse_variance) + 1.0 / 512.0, bins)
    )
    first, second = np.mgrid[0 : len(low_score), 0 : len(high_score)] * step
    width = (second - first).astype(float)
    with np.errstate(divide="ignore", invalid="ignore"):
        mean = (cumulative[second] - cumulative[first]) / width
        mean_squared = (cumulative_squared[second] - cumulative_squared[first]) / width
    middle = _entropy_score(
        mean_squared - mean**2 + 1.0 / 512.0,
        bins,
        width / float(len(data)),
        decimate=False,
    )
    middle[(first >= second) | np.isnan(middle)] = np.inf
    score = low_score[first // step] + middle + high_score[second // step]
    best = np.argwhere(score == np.min(score))[0]
    return float(thresholds[best[0]]), float(thresholds[best[1]])


_ImageQualityThresholdFn = Callable[
    [
        np.ndarray,
        CellProfilerOtsuMethod,
        ImageQualityOtsuObjective,
        CellProfilerThresholdAssignment,
    ],
    float,
]


def _otsu_image_quality_threshold(
    pixel_data: np.ndarray,
    otsu_class_count: CellProfilerOtsuMethod,
    otsu_objective: ImageQualityOtsuObjective,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
) -> float:
    values = np.asarray(pixel_data.astype(np.float32, copy=False))
    values = values[np.isfinite(values) & (values >= 0)]
    if values.size == 0:
        return 1.0
    if np.all(values == values[0]):
        return float(values[0] + np.finfo(values.dtype).eps)
    transformed, conversion = threshold_primitives().log_transform(values)
    if otsu_class_count.is_two_class:
        transformed_threshold = _sorted_otsu_threshold(
            transformed,
            entropy=(otsu_objective is ImageQualityOtsuObjective.ENTROPY),
        )
    else:
        low, high = _sorted_three_class_thresholds(
            transformed,
            entropy=(otsu_objective is ImageQualityOtsuObjective.ENTROPY),
        )
        transformed_threshold = (
            low
            if assign_middle_to_foreground
            is CellProfilerThresholdAssignment.FOREGROUND
            else high
        )
    return float(
        threshold_primitives().inverse_log_transform(
            transformed_threshold,
            conversion,
        )
    )


def _primitive_image_quality_threshold(
    primitive: Callable[[ThresholdPrimitiveBackendStrategy, np.ndarray], float],
) -> _ImageQualityThresholdFn:
    def _compute(
        pixel_data: np.ndarray,
        otsu_class_count: CellProfilerOtsuMethod,
        otsu_objective: ImageQualityOtsuObjective,
        assign_middle_to_foreground: CellProfilerThresholdAssignment,
    ) -> float:
        del otsu_class_count, otsu_objective, assign_middle_to_foreground
        if pixel_data.size == 0 or not image_quality_has_multiple_unique_values(
            pixel_data
        ):
            return 0.0
        return float(
            primitive(
                threshold_primitives(),
                pixel_data.astype(np.float32, copy=False),
            )
        )

    return _compute


class ImageQualityThresholdMethod(Enum):
    """Threshold algorithms exposed by MeasureImageQuality settings."""

    _feature_field_name: str
    _threshold_fn: _ImageQualityThresholdFn

    def __new__(
        cls,
        value: str,
        feature_field_name: str,
        threshold_fn: _ImageQualityThresholdFn,
    ) -> ImageQualityThresholdMethod:
        member = object.__new__(cls)
        member._value_ = value
        member._feature_field_name = feature_field_name
        member._threshold_fn = threshold_fn
        return member

    OTSU = ("otsu", "threshold_otsu", _otsu_image_quality_threshold)
    LI = (
        "li",
        "threshold_li",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.li_threshold(values)
        ),
    )
    TRIANGLE = (
        "triangle",
        "threshold_triangle",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.triangle_threshold(values)
        ),
    )
    ISODATA = (
        "isodata",
        "threshold_isodata",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.isodata_threshold(values)
        ),
    )
    MINIMUM = (
        "minimum",
        "threshold_minimum",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.minimum_threshold(values)
        ),
    )
    MEAN = (
        "mean",
        "threshold_mean",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.mean_threshold(values)
        ),
    )
    YEN = (
        "yen",
        "threshold_yen",
        _primitive_image_quality_threshold(
            lambda primitives, values: primitives.yen_threshold(values)
        ),
    )

    @property
    def feature_field_name(self) -> str:
        """Return the field-derived native threshold feature member."""
        return self._feature_field_name

    def descriptor_scale(
        self,
        *,
        otsu_class_count: CellProfilerOtsuMethod,
        otsu_objective: ImageQualityOtsuObjective,
        assign_middle_to_foreground: CellProfilerThresholdAssignment,
    ) -> str | None:
        """Return the exact native descriptor for this threshold configuration."""
        if self is not ImageQualityThresholdMethod.OTSU:
            return None
        class_token = (
            "2"
            if otsu_class_count.is_two_class
            else (
                "3F"
                if assign_middle_to_foreground
                is CellProfilerThresholdAssignment.FOREGROUND
                else "3B"
            )
        )
        return f"{class_token}{otsu_objective.descriptor_token}"

    def threshold(
        self,
        pixel_data: np.ndarray,
        *,
        otsu_class_count: CellProfilerOtsuMethod,
        otsu_objective: ImageQualityOtsuObjective,
        assign_middle_to_foreground: CellProfilerThresholdAssignment,
    ) -> float:
        """Return the requested threshold for this MeasureImageQuality method."""
        return self._threshold_fn(
            pixel_data,
            otsu_class_count,
            otsu_objective,
            assign_middle_to_foreground,
        )


def image_quality_threshold(
    pixel_data: np.ndarray,
    method: ImageQualityThresholdMethod,
    *,
    object_fraction: float = 0.1,
    otsu_class_count: CellProfilerOtsuMethod = CellProfilerOtsuMethod.TWO_CLASS,
    otsu_objective: ImageQualityOtsuObjective = (
        ImageQualityOtsuObjective.WEIGHTED_VARIANCE
    ),
    assign_middle_to_foreground: CellProfilerThresholdAssignment = (
        CellProfilerThresholdAssignment.FOREGROUND
    ),
) -> float:
    """Calculate an automatic threshold using a MeasureImageQuality method."""
    del object_fraction
    return method.threshold(
        pixel_data,
        otsu_class_count=otsu_class_count,
        otsu_objective=otsu_objective,
        assign_middle_to_foreground=assign_middle_to_foreground,
    )
