from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from functools import cached_property

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes import (
    thresholded_colocalization_metrics,
)
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_prefix_numba_pearson import (
    _cellprofiler_mean_variance_float32,
    _correlation_slopes_numba,
    _linear_costes_numba,
    _linear_costes_sorted_events_numba,
    _pearson_below_threshold_numba,
    _regression_line_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)


class ColocalizationCostesPixelPair(ABC):
    """Costes thresholding and correlation operations bound to one pixel pair."""

    @abstractmethod
    def linear_costes(
        self,
        scale_max: int,
        fast_mode: bool,
    ) -> tuple[float, float]:
        """Return CellProfiler linear Costes thresholds."""

    @abstractmethod
    def scaled_second_channel_costes(
        self,
        scale_max: int,
    ) -> tuple[float, float]:
        """Return CellProfiler scaled-bin second-channel Costes thresholds."""

    @abstractmethod
    def correlation_slopes(self) -> tuple[float, float, float]:
        """Return Pearson correlation plus forward/reverse regression slopes."""


class ColocalizationCostesBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Costes thresholding primitives keyed by OpenHCS memory/provider."""

    @abstractmethod
    def for_pixel_pair(
        self,
        first_pixels: np.ndarray,
        second_pixels: np.ndarray,
    ) -> ColocalizationCostesPixelPair:
        """Bind one pair of channel pixel arrays to this Costes backend."""


@dataclass(frozen=True)
class NumbaNumpyColocalizationCostesPixelPair(ColocalizationCostesPixelPair):
    """Numba implementation of Costes threshold searches bound to one pixel pair."""

    first_channel_pixels: np.ndarray
    second_channel_pixels: np.ndarray

    @cached_property
    def float64_pair(self) -> tuple[np.ndarray, np.ndarray]:
        return (
            np.ascontiguousarray(self.first_channel_pixels, dtype=np.float64),
            np.ascontiguousarray(self.second_channel_pixels, dtype=np.float64),
        )

    def linear_costes(
        self,
        scale_max: int,
        fast_mode: bool,
    ) -> tuple[float, float]:
        first, second = self.float64_pair
        valid, slope, intercept = _regression_line_numba(first, second)
        if not valid:
            return (0.0, 0.0)
        if slope > 0.0:
            event_threshold = np.minimum(first, (second - intercept) / slope)
            order = np.argsort(event_threshold)
            sorted_first = np.ascontiguousarray(first[order])
            sorted_second = np.ascontiguousarray(second[order])
            return _linear_costes_sorted_events_numba(
                (
                    np.ascontiguousarray(event_threshold[order]),
                    np.ascontiguousarray(np.cumsum(sorted_first)),
                    np.ascontiguousarray(np.cumsum(sorted_second)),
                    np.ascontiguousarray(np.cumsum(sorted_first * sorted_first)),
                    np.ascontiguousarray(np.cumsum(sorted_second * sorted_second)),
                    np.ascontiguousarray(np.cumsum(sorted_first * sorted_second)),
                    int(scale_max),
                    slope,
                    intercept,
                ),
                bool(fast_mode),
            )
        return _linear_costes_numba(first, second, int(scale_max), bool(fast_mode))

    def scaled_second_channel_costes(
        self,
        scale_max: int,
    ) -> tuple[float, float]:
        # CellProfiler retains the pixel dtype through its threshold search.
        # Promoting float32 pixels to float64 changes membership at quantized
        # boundaries and can select a different Costes threshold entirely.
        first = np.ascontiguousarray(self.first_channel_pixels)
        second = np.ascontiguousarray(self.second_channel_pixels)
        non_zero = (first > 0.0) | (second > 0.0)
        first_non_zero = first[non_zero]
        second_non_zero = second[non_zero]
        if (
            first.dtype == np.float32
            and second.dtype == np.float32
            and first_non_zero.size > 1
        ):
            first_mean, first_variance = _cellprofiler_mean_variance_float32(
                np.ascontiguousarray(first_non_zero)
            )
            second_mean, second_variance = _cellprofiler_mean_variance_float32(
                np.ascontiguousarray(second_non_zero)
            )
            _, summed_variance = _cellprofiler_mean_variance_float32(
                np.ascontiguousarray(first_non_zero + second_non_zero)
            )
            # CellProfiler's NumPy 1.24 promoted Python scalars only after
            # float32 array reductions. NumPy 2.x changed that scalar rule.
            covariance = 0.5 * float(
                np.float32(
                    summed_variance - np.float32(first_variance + second_variance)
                )
            )
            variance_delta = np.float32(second_variance - first_variance)
            variance_delta_squared = float(np.float32(variance_delta * variance_delta))
            first_mean = float(first_mean)
            second_mean = float(second_mean)
            variance_delta = float(variance_delta)
        else:
            first_variance = np.var(first_non_zero, axis=0, ddof=1)
            second_variance = np.var(second_non_zero, axis=0, ddof=1)
            first_mean = np.mean(first_non_zero, axis=0)
            second_mean = np.mean(second_non_zero, axis=0)
            summed_variance = np.var(
                first_non_zero + second_non_zero,
                axis=0,
                ddof=1,
            )
            covariance = 0.5 * (summed_variance - (first_variance + second_variance))
            variance_delta = second_variance - first_variance
            variance_delta_squared = variance_delta * variance_delta
        with np.errstate(divide="ignore", invalid="ignore"):
            slope = (
                variance_delta
                + np.sqrt(variance_delta_squared + 4.0 * covariance * covariance)
            ) / (2.0 * covariance)
        intercept = second_mean - slope * first_mean

        scale = int(scale_max)
        left = 1
        right = scale
        mid = ((right - left) // (6 / 5)) + left
        last_mid = 0
        valid_mid = 1
        while last_mid != mid:
            first_threshold = mid / scale
            second_threshold = slope * first_threshold + intercept
            count, correlation = _pearson_below_threshold_numba(
                first,
                second,
                first.dtype.type(first_threshold),
                second.dtype.type(second_threshold),
            )
            if count <= 2 or correlation < 0.0:
                left = mid - 1
            elif correlation >= 0.0:
                right = mid + 1
                valid_mid = mid
            last_mid = mid
            if right - left > 6:
                mid = ((right - left) // (6 / 5)) + left
            else:
                mid = ((right - left) // 2) + left

        first_threshold = (valid_mid - 1) / scale
        second_threshold = slope * first_threshold + intercept
        return float(first_threshold), float(second_threshold)

    def correlation_slopes(self) -> tuple[float, float, float]:
        first, second = self.float64_pair
        correlation, slope, reverse_slope = _correlation_slopes_numba(
            first,
            second,
        )
        return float(correlation), float(slope), float(reverse_slope)


class NumbaNumpyColocalizationCostesBackendStrategy(
    NumbaNumpyDefaultBackend, ColocalizationCostesBackendStrategy
):
    """Numba implementation of Costes threshold searches."""

    def for_pixel_pair(
        self,
        first_pixels: np.ndarray,
        second_pixels: np.ndarray,
    ) -> NumbaNumpyColocalizationCostesPixelPair:
        return NumbaNumpyColocalizationCostesPixelPair(
            first_channel_pixels=first_pixels,
            second_channel_pixels=second_pixels,
        )

    def prepare_backend(self) -> None:
        """Compile numba Costes kernels outside measured execution."""
        first = np.linspace(0.0, 1.0, 64 * 64, dtype=np.float32)
        second = np.flipud(first.reshape((64, 64))).ravel().copy()
        pair = self.for_pixel_pair(first, second)
        pair.correlation_slopes()
        thresholded_colocalization_metrics(first, second, 15.0, True, True, True)
        pair.linear_costes(255, False)
        # Positively correlated channels take the sorted-events search.
        self.for_pixel_pair(first, np.sqrt(first)).linear_costes(255, False)
        quantized_codes = np.arange(64 * 64, dtype=np.uint16) % 512 + 1024
        quantized = quantized_codes.astype(np.float32) / np.float32(65535)
        self.for_pixel_pair(quantized, quantized.copy()).scaled_second_channel_costes(
            255
        )


def costes_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ColocalizationCostesBackendStrategy:
    """Resolve the explicit/default Costes backend for NumPy data."""
    return ColocalizationCostesBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )
