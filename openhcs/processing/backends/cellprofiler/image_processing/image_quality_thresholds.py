"""Image quality threshold calculation strategies."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.image_processing.image_quality_backend import image_quality_has_multiple_unique_values
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerOtsuMethod,
    CellProfilerThresholdAssignment,
    threshold_primitives,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu_weighted import running_variance_numba


class ImageQualityThresholdMethod(Enum):
    """Threshold algorithms exposed by MeasureImageQuality settings."""

    def __new__(
        cls,
        value: str,
        feature_field_name: str,
    ):
        member = object.__new__(cls)
        member._value_ = value
        member._feature_field_name = feature_field_name
        return member

    OTSU = ("otsu", "threshold_otsu")
    LI = ("li", "threshold_li")
    TRIANGLE = ("triangle", "threshold_triangle")
    ISODATA = ("isodata", "threshold_isodata")
    MINIMUM = ("minimum", "threshold_minimum")
    MEAN = ("mean", "threshold_mean")
    YEN = ("yen", "threshold_yen")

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


class ImageQualityOtsuObjective(Enum):
    """Objective used to select a CellProfiler image-quality Otsu threshold."""

    WEIGHTED_VARIANCE = ("Weighted variance", "W")
    ENTROPY = ("Entropy", "S")

    def __new__(cls, value: str, descriptor_token: str):
        member = object.__new__(cls)
        member._value_ = value
        member._descriptor_token = descriptor_token
        return member

    @property
    def descriptor_token(self) -> str:
        """Return the token used by CellProfiler threshold feature names."""
        return self._descriptor_token


@dataclass(frozen=True, slots=True)
class ImageQualityThresholdRequest:
    """Exact MeasureImageQuality threshold settings for one image plane."""

    values: np.ndarray
    object_fraction: float
    otsu_class_count: CellProfilerOtsuMethod
    otsu_objective: ImageQualityOtsuObjective
    assign_middle_to_foreground: CellProfilerThresholdAssignment


class ImageQualityThresholdStrategy(ABC, metaclass=AutoRegisterMeta):
    """Registered threshold primitive for MeasureImageQuality threshold metrics."""

    __registry_key__ = "method"
    __skip_if_no_key__ = True
    method: ClassVar[ImageQualityThresholdMethod | None] = None

    @classmethod
    def for_method(
        cls, method: ImageQualityThresholdMethod
    ) -> ImageQualityThresholdStrategy:
        strategy_type = cls.__registry__.get(method)
        if strategy_type is None:
            raise NotImplementedError(f"Threshold method {method} not supported.")
        return strategy_type()

    @abstractmethod
    def threshold(self, request: ImageQualityThresholdRequest) -> float:
        """Return the requested threshold for a non-constant image."""


class PrimitiveImageQualityThresholdStrategy(ImageQualityThresholdStrategy):
    """MeasureImageQuality threshold backed by one generic threshold primitive."""

    primitive: ClassVar[Callable[[object, np.ndarray], float]]

    def threshold(self, request: ImageQualityThresholdRequest) -> float:
        return float(type(self).primitive(threshold_primitives(), request.values))


class OtsuImageQualityThresholdStrategy(ImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.OTSU

    def threshold(self, request: ImageQualityThresholdRequest) -> float:
        values = np.asarray(request.values)
        values = values[np.isfinite(values) & (values >= 0)]
        if values.size == 0:
            return 1.0
        if np.all(values == values[0]):
            return float(values[0] + np.finfo(values.dtype).eps)
        transformed, conversion = threshold_primitives().log_transform(values)
        if request.otsu_class_count.is_two_class:
            transformed_threshold = _sorted_otsu_threshold(
                transformed,
                entropy=(request.otsu_objective is ImageQualityOtsuObjective.ENTROPY),
            )
        else:
            low, high = _sorted_three_class_thresholds(
                transformed,
                entropy=(request.otsu_objective is ImageQualityOtsuObjective.ENTROPY),
            )
            transformed_threshold = (
                low
                if request.assign_middle_to_foreground
                is CellProfilerThresholdAssignment.FOREGROUND
                else high
            )
        return float(
            threshold_primitives().inverse_log_transform(
                transformed_threshold,
                conversion,
            )
        )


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
    data = np.sort(np.asarray(values).ravel())
    if data.size == 0:
        return 0.0, 0.0
    bins = min(bins, len(data))
    step = len(data) // bins
    thresholds = data[0 : len(data) : step]
    variance = running_variance_numba(data)
    reverse_variance = np.flipud(running_variance_numba(np.flipud(data)))
    if entropy:
        low_score = _entropy_score(variance + 1.0 / 512.0, bins)
        high_score = np.flipud(
            _entropy_score(np.flipud(reverse_variance) + 1.0 / 512.0, bins)
        )
    else:
        sample_indexes = np.arange(0, len(data), step)
        low_score = variance[::step] * sample_indexes
        high_score = reverse_variance[::step] * (len(data) - sample_indexes)
    cumulative = data.cumsum()
    cumulative_squared = (data**2).cumsum()
    first, second = np.mgrid[0 : len(low_score), 0 : len(high_score)] * step
    width = (second - first).astype(float)
    with np.errstate(divide="ignore", invalid="ignore"):
        mean = (cumulative[second] - cumulative[first]) / width
        mean_squared = (cumulative_squared[second] - cumulative_squared[first]) / width
    if entropy:
        middle = _entropy_score(
            mean_squared - mean**2 + 1.0 / 512.0,
            bins,
            width / float(len(data)),
            decimate=False,
        )
        middle[(first >= second) | np.isnan(middle)] = np.inf
        score = low_score[first // step] + middle + high_score[second // step]
    else:
        middle = width * (mean_squared - mean**2)
        middle[first >= second] = np.inf
        score = (
            low_score[first * bins // len(data)]
            + middle
            + high_score[second * bins // len(data)]
        )
    best = np.argwhere(score == np.min(score))[0]
    return float(thresholds[best[0]]), float(thresholds[best[1]])


class LiImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.LI
    primitive = lambda primitives, values: primitives.li_threshold(values)


class TriangleImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.TRIANGLE
    primitive = lambda primitives, values: primitives.triangle_threshold(values)


class IsodataImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.ISODATA
    primitive = lambda primitives, values: primitives.isodata_threshold(values)


class MinimumImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.MINIMUM
    primitive = lambda primitives, values: primitives.minimum_threshold(values)


class MeanImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.MEAN
    primitive = lambda primitives, values: primitives.mean_threshold(values)


class YenImageQualityThresholdStrategy(PrimitiveImageQualityThresholdStrategy):
    method = ImageQualityThresholdMethod.YEN
    primitive = lambda primitives, values: primitives.yen_threshold(values)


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
    if method is not ImageQualityThresholdMethod.OTSU and (
        pixel_data.size == 0 or not image_quality_has_multiple_unique_values(pixel_data)
    ):
        return 0.0
    values = pixel_data.astype(np.float32, copy=False)
    return ImageQualityThresholdStrategy.for_method(method).threshold(
        ImageQualityThresholdRequest(
            values=values,
            object_fraction=float(object_fraction),
            otsu_class_count=otsu_class_count,
            otsu_objective=otsu_objective,
            assign_middle_to_foreground=assign_middle_to_foreground,
        )
    )
