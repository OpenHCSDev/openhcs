from __future__ import annotations

import logging
import time
from abc import abstractmethod
from dataclasses import dataclass, replace
from functools import lru_cache
from typing import Callable, Self

import numpy as np
from arraypipe.payload.runtime_profile import RuntimePhaseProfiler, RuntimeProfileLogger
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import (
    capture_array_fixture,
    capture_enabled,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_diagnostics import ThresholdDiagnosticsBackendStrategy
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_global_strategies import (
    cellprofiler_get_adaptive_threshold,
    cellprofiler_get_global_threshold,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE,
    CELLPROFILER_THRESHOLD_SMOOTHING_TRUNCATE_SIGMAS,
    SCIPY_CONSTANT_BOUNDARY_MODE,
    _masked_kernel_convolution_2d_numba,
    _threshold_smoothing_kernel,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
    CellProfilerThresholdSettings,
    GlobalThresholdMethodParameters,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdDiagnostics,
    CellProfilerThresholdResult,
    CellProfilerThresholdScope,
    clip_threshold,
    threshold_mask_for_image_domain,
)


logger = logging.getLogger(__name__)


def log_threshold_profile(label: str, seconds: float, **fields: object) -> None:
    """Emit threshold backend profile events through the shared runtime sink."""
    RuntimeProfileLogger.log(logger, label, seconds, **fields)


@dataclass(frozen=True)
class CellProfilerThresholdProfiler(RuntimePhaseProfiler):
    """Bound profiler for the CellProfiler threshold execution timeline."""

    sink: Callable[..., None]
    function_name: str = "cellprofiler_threshold"

    @classmethod
    def runtime(cls, function_name: str = "cellprofiler_threshold") -> Self:
        """Return the profiler selected by the runtime profiling declaration."""

        sink = log_threshold_profile if RuntimeProfileLogger.enabled() else cls.discard
        return cls(sink=sink, function_name=function_name)

    @staticmethod
    def discard(label: str, seconds: float, **fields: object) -> None:
        """Drop one threshold profile event."""

    def record(
        self, phase_name: str, phase_started_at: float, **metadata: object
    ) -> None:
        self.sink(
            phase_name,
            time.perf_counter() - phase_started_at,
            function=self.function_name,
            **metadata,
        )

    def record_global_raw(
        self,
        phase_started_at: float,
        threshold_method: CellProfilerThresholdMethod,
        selection_image: np.ndarray,
    ) -> None:
        self.record(
            "threshold_global_raw",
            phase_started_at,
            method=threshold_method.value,
            pixels=np.asarray(selection_image).size,
        )

    def record_apply(self, phase_started_at: float, smoothing: float) -> None:
        self.record("threshold_apply", phase_started_at, smoothing=float(smoothing))


@dataclass(frozen=True)
class ThresholdApplicationSmoothing:
    """CellProfiler threshold-application smoothing policy."""

    smoothing: float

    @property
    def sigma(self) -> float:
        return float(self.smoothing) / CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE

    @property
    def enabled(self) -> bool:
        return self.sigma > 0.0

    @staticmethod
    @lru_cache(maxsize=32)
    def gaussian_kernel_1d(sigma: float) -> np.ndarray:
        sigma_value = float(sigma)
        if sigma_value <= 0.0:
            return np.ones((1,), dtype=np.float64)
        radius = max(
            1,
            int(round(CELLPROFILER_THRESHOLD_SMOOTHING_TRUNCATE_SIGMAS * sigma_value)),
        )
        coordinates = np.arange(-radius, radius + 1, dtype=np.float64)
        kernel = np.exp(-0.5 * (coordinates / sigma_value) ** 2)
        kernel /= np.sum(kernel)
        kernel.setflags(write=False)
        return kernel

    def gaussian_filter(self, array: np.ndarray) -> np.ndarray:
        array_data = np.asarray(array)
        from scipy import ndimage as ndi

        output = np.empty(array_data.shape, dtype=np.float64)
        return ndi.gaussian_filter(
            array_data,
            sigma=self.sigma,
            mode=SCIPY_CONSTANT_BOUNDARY_MODE,
            cval=0,
            truncate=4.0,
            output=output,
        )

    @staticmethod
    @lru_cache(maxsize=32)
    def full_mask_weight(shape: tuple[int, ...], sigma: float) -> np.ndarray:
        mask = np.ones(shape, dtype=np.float64)
        from scipy import ndimage as ndi

        weight = ndi.gaussian_filter(
            mask, sigma=sigma, mode=SCIPY_CONSTANT_BOUNDARY_MODE, cval=0, truncate=4.0
        )
        weight.setflags(write=False)
        return weight

    def smooth(
        self, image: np.ndarray, mask: np.ndarray | None = None
    ) -> tuple[np.ndarray, float]:
        """Return the image CellProfiler thresholds against after estimation."""
        if not self.enabled:
            return (np.asarray(image), 0.0)
        image_array = np.asarray(image)
        mask_array = (
            None
            if mask is None
            else threshold_mask_for_image_domain(
                mask, image_array.shape, context="Threshold application"
            )
        )
        full_mask = mask_array is None
        if capture_enabled():
            capture_array_fixture(
                "threshold_application",
                image=image_array,
                mask=(
                    np.ones(image_array.shape, dtype=bool)
                    if mask_array is None
                    else mask_array
                ),
                smoothing=np.asarray(self.smoothing, dtype=np.float64),
            )
        masked_image = (
            image_array if full_mask else np.where(mask_array, image_array, 0.0)
        )
        smoothed_image = self.gaussian_filter(masked_image)
        mask_weight = (
            self.full_mask_weight(image_array.shape, self.sigma)
            if full_mask
            else self.gaussian_filter(mask_array.astype(np.float64))
        )
        denominator = mask_weight + np.finfo(float).eps
        if full_mask:
            smoothed_image /= denominator
            return (smoothed_image, self.sigma)
        output = np.zeros(image_array.shape, dtype=np.float64)
        valid = mask_weight != 0
        output[valid] = smoothed_image[valid] / denominator[valid]
        return (output, self.sigma)


@dataclass(frozen=True)
class ThresholdApplicationRequest:
    """Executable CellProfiler threshold application request."""

    image: np.ndarray
    threshold: float | np.ndarray
    mask: np.ndarray | None = None
    smoothing: float = 0.0

    @property
    def normalized_mask(self) -> np.ndarray | None:
        if self.mask is None:
            return None
        return threshold_mask_for_image_domain(
            self.mask, np.asarray(self.image).shape, context="Threshold application"
        )

    def apply(self) -> tuple[np.ndarray, float]:
        mask = self.normalized_mask
        if self.smoothing == 0:
            thresholded = np.asarray(self.image) >= self.threshold
            if mask is None:
                return (thresholded, 0.0)
            return (thresholded & mask, 0.0)
        blurred_image, sigma = ThresholdApplicationSmoothing(self.smoothing).smooth(
            self.image, mask
        )
        thresholded = blurred_image >= self.threshold
        if mask is None:
            return (thresholded, sigma)
        return (thresholded & mask, sigma)


class ThresholdSmoothingBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Memory-backend-specific threshold smoothing."""


    @abstractmethod
    def smooth_threshold_image(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        smoothing: float,
        threshold_method: object | None = None,
        log_transform: bool = False,
    ) -> tuple[np.ndarray, float]:
        """Return the smoothed image and effective Gaussian sigma."""


class NumbaNumpyThresholdSmoothingBackendStrategy(NumbaNumpyDefaultBackend, ThresholdSmoothingBackendStrategy):
    """NumPy-memory threshold smoothing with Numba convolution."""
    def prepare_backend(self) -> None:
        image = np.linspace(0.0, 1.0, 16, dtype=np.float64).reshape((4, 4))
        mask = np.ones(image.shape, dtype=np.bool_)
        self.smooth_threshold_image(image, mask, 1.0)

    def smooth_threshold_image(
        self,
        image: np.ndarray,
        mask: np.ndarray,
        smoothing: float,
        threshold_method: object | None = None,
        log_transform: bool = False,
    ) -> tuple[np.ndarray, float]:
        image_array = np.asarray(image, dtype=np.float64)
        mask_array = np.asarray(mask, dtype=np.bool_)
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler threshold smoothing currently supports 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        if mask_array.shape != image_array.shape:
            raise ValueError(
                f"Threshold smoothing mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
            )
        sigma, kernel = _threshold_smoothing_kernel(
            smoothing, threshold_method, log_transform=log_transform
        )
        return (
            _masked_kernel_convolution_2d_numba(image_array, mask_array, kernel),
            sigma,
        )


@dataclass(frozen=True)
class CellProfilerThresholdRequest:
    """Closed CP-compatible threshold execution contract."""

    image: np.ndarray
    image_mask: np.ndarray | None
    settings: CellProfilerThresholdSettings
    proven_unit_interval_scale: int | None = None
    enabled: bool = True

    @classmethod
    def for_image(
        cls,
        image: np.ndarray,
        settings: CellProfilerThresholdSettings,
        *,
        image_mask: np.ndarray | None = None,
        proven_unit_interval_scale: int | None = None,
        enabled: bool = True,
    ) -> CellProfilerThresholdRequest:
        """Build a threshold request for one image plane and normalized settings."""
        return cls(
            image=image,
            image_mask=image_mask,
            settings=settings,
            proven_unit_interval_scale=proven_unit_interval_scale,
            enabled=enabled,
        )

    def calculate(self) -> CellProfilerThresholdResult:
        """Apply thresholding and compute CP threshold diagnostics."""
        computed = self._compute_threshold()
        if not self.enabled:
            return computed
        diagnostics = cellprofiler_threshold_diagnostics(
            self.image,
            computed.mask,
            final_threshold=computed.final_threshold,
            original_threshold=computed.original_threshold,
            mask=self.image_mask,
            proven_unit_interval_scale=self.proven_unit_interval_scale,
        )
        return replace(
            computed,
            original_threshold=float(diagnostics.original_threshold),
            weighted_variance=float(diagnostics.weighted_variance),
            sum_of_entropies=float(diagnostics.sum_of_entropies),
        )

    def _compute_threshold(self) -> CellProfilerThresholdResult:
        """Apply thresholding and return the mask, thresholds, and optional guide."""
        settings = self.settings.normalized()
        if not self.enabled:
            return CellProfilerThresholdResult(
                mask=self.threshold_free_mask,
                final_threshold=0.0,
                original_threshold=0.0,
                guide_threshold=None,
                threshold_scope=settings.threshold_scope,
            )
        profiler = CellProfilerThresholdProfiler.runtime()
        total_started_at = time.perf_counter()
        phase_started_at = time.perf_counter()
        threshold_image = np.asarray(self.image)
        threshold_mask = (
            None
            if self.image_mask is None
            else threshold_mask_for_image_domain(
                self.image_mask,
                threshold_image.shape,
                context="CellProfiler threshold",
            )
        )
        profiler.record("threshold_coerce_settings", phase_started_at)
        if settings.threshold_method.is_measurement:
            raise NotImplementedError(
                "Measurement-based thresholding requires a prior measurement source."
            )
        method_parameters = settings.method_parameters()
        effective_method = settings.effective_method()
        guide_threshold = None
        if settings.threshold_method.is_manual:
            final_threshold: float | np.ndarray = float(settings.manual_threshold)
            original_threshold = float(settings.manual_threshold)
        elif settings.threshold_scope is CellProfilerThresholdScope.ADAPTIVE:
            adaptive_thresholds = self._adaptive_thresholds(
                settings=settings,
                effective_method=effective_method,
                method_parameters=method_parameters,
                threshold_image=threshold_image,
                threshold_mask=threshold_mask,
                profiler=profiler,
            )
            final_threshold, original_threshold, guide_threshold = adaptive_thresholds
        else:
            final_threshold, original_threshold = self._global_thresholds(
                settings=settings,
                effective_method=effective_method,
                method_parameters=method_parameters,
                threshold_image=threshold_image,
                threshold_mask=threshold_mask,
                profiler=profiler,
            )
        application_smoothing = settings.application_smoothing()
        phase_started_at = time.perf_counter()
        binary, _sigma = ThresholdApplicationRequest(
            image=self.image,
            threshold=final_threshold,
            mask=threshold_mask,
            smoothing=application_smoothing,
        ).apply()
        profiler.record_apply(phase_started_at, application_smoothing)
        phase_started_at = time.perf_counter()
        if threshold_mask is not None:
            binary = np.asarray(binary, dtype=bool) & threshold_mask
        result = CellProfilerThresholdResult(
            mask=binary.astype(bool),
            final_threshold=float(np.mean(np.atleast_1d(final_threshold))),
            original_threshold=float(original_threshold),
            guide_threshold=None if guide_threshold is None else float(guide_threshold),
            threshold_scope=settings.threshold_scope,
        )
        profiler.record("threshold_finalize", phase_started_at)
        profiler.record("threshold_total", total_started_at)
        return result

    @property
    def threshold_free_mask(self) -> np.ndarray:
        """Return the all-foreground mask for methods without thresholding."""
        if self.image_mask is None:
            return np.ones_like(self.image, dtype=bool)
        return np.asarray(self.image_mask, dtype=bool)

    def _adaptive_thresholds(
        self,
        *,
        settings: CellProfilerThresholdSettings,
        effective_method: CellProfilerThresholdMethod,
        method_parameters: GlobalThresholdMethodParameters,
        threshold_image: np.ndarray,
        threshold_mask: np.ndarray | None,
        profiler: CellProfilerThresholdProfiler,
    ) -> tuple[float | np.ndarray, float, float]:
        phase_started_at = time.perf_counter()
        final_threshold = cellprofiler_get_adaptive_threshold(
            threshold_image,
            mask=threshold_mask,
            threshold_method=effective_method,
            window_size=settings.adaptive_window_size,
            threshold_min=settings.threshold_min,
            threshold_max=settings.threshold_max,
            threshold_correction_factor=settings.threshold_correction_factor,
            assign_middle_to_foreground=settings.assign_middle_to_foreground,
            log_transform=settings.log_transform,
            method_parameters=method_parameters,
        )
        profiler.record_method(
            "threshold_adaptive_final", phase_started_at, effective_method
        )
        phase_started_at = time.perf_counter()
        original_threshold = float(
            np.mean(
                np.atleast_1d(
                    cellprofiler_get_adaptive_threshold(
                        threshold_image,
                        mask=threshold_mask,
                        threshold_method=effective_method,
                        window_size=settings.adaptive_window_size,
                        threshold_min=(
                            settings.threshold_min
                            if not settings.use_advanced_settings
                            else 0
                        ),
                        threshold_max=(
                            settings.threshold_max
                            if not settings.use_advanced_settings
                            else 1
                        ),
                        threshold_correction_factor=(
                            settings.threshold_correction_factor
                            if not settings.use_advanced_settings
                            else 1
                        ),
                        assign_middle_to_foreground=settings.assign_middle_to_foreground,
                        log_transform=settings.log_transform,
                        method_parameters=method_parameters,
                    )
                )
            )
        )
        profiler.record_method(
            "threshold_adaptive_original", phase_started_at, effective_method
        )
        guide_threshold, _unused_original_threshold = self._global_thresholds(
            settings=settings,
            effective_method=effective_method,
            method_parameters=method_parameters,
            threshold_image=threshold_image,
            threshold_mask=threshold_mask,
            profiler=profiler,
        )
        return (final_threshold, original_threshold, guide_threshold)

    def _global_thresholds(
        self,
        *,
        settings: CellProfilerThresholdSettings,
        effective_method: CellProfilerThresholdMethod,
        method_parameters: GlobalThresholdMethodParameters,
        threshold_image: np.ndarray,
        threshold_mask: np.ndarray | None,
        profiler: CellProfilerThresholdProfiler,
    ) -> tuple[float, float]:
        selection = effective_method.global_threshold_selection(
            log_transform=settings.log_transform,
            image=self.image,
            threshold_image=threshold_image,
            method_parameters=method_parameters,
        )
        phase_started_at = time.perf_counter()
        raw_threshold = cellprofiler_get_global_threshold(
            selection.image,
            mask=threshold_mask,
            threshold_method=effective_method,
            threshold_min=0,
            threshold_max=1,
            threshold_correction_factor=1,
            assign_middle_to_foreground=settings.assign_middle_to_foreground,
            log_transform=settings.log_transform,
            proven_unit_interval_scale=self.proven_unit_interval_scale,
            method_parameters=selection.method_parameters,
        )
        profiler.record_global_raw(phase_started_at, effective_method, selection.image)
        phase_started_at = time.perf_counter()
        final_threshold = clip_threshold(
            raw_threshold * settings.threshold_correction_factor,
            settings.threshold_min,
            settings.threshold_max,
        )
        original_threshold = (
            final_threshold
            if not settings.use_advanced_settings
            else clip_threshold(raw_threshold, 0, 1)
        )
        profiler.record_method("threshold_clip", phase_started_at, effective_method)
        return (final_threshold, original_threshold)


def cellprofiler_threshold_diagnostics(
    image: np.ndarray,
    binary: np.ndarray,
    *,
    final_threshold: float,
    original_threshold: float,
    mask: np.ndarray | None = None,
    proven_unit_interval_scale: int | None = None,
) -> CellProfilerThresholdDiagnostics:
    """Return CellProfiler's image-level threshold quality measurements."""
    log_profile = CellProfilerThresholdProfiler.runtime(
        "cellprofiler_threshold_diagnostics"
    ).sink
    total_started_at = time.perf_counter()
    phase_started_at = time.perf_counter()
    measurement_mask = None if mask is None else np.asarray(mask, dtype=bool)
    binary_image = np.asarray(binary, dtype=bool)
    if capture_enabled():
        capture_array_fixture(
            "threshold_diagnostics",
            image=np.asarray(image),
            binary=binary_image,
            mask=(
                np.ones_like(binary_image, dtype=bool)
                if measurement_mask is None
                else measurement_mask
            ),
            final_threshold=np.asarray(final_threshold, dtype=np.float64),
            original_threshold=np.asarray(original_threshold, dtype=np.float64),
        )
    log_profile(
        "threshold_diagnostics_prepare",
        time.perf_counter() - phase_started_at,
        function="cellprofiler_threshold_diagnostics",
    )
    phase_started_at = time.perf_counter()
    (
        weighted_variance,
        sum_of_entropies,
    ) = ThresholdDiagnosticsBackendStrategy.for_memory_type().diagnostics(
        image,
        measurement_mask,
        binary_image,
        proven_unit_interval_scale=proven_unit_interval_scale,
    )
    log_profile(
        "threshold_diagnostics_backend",
        time.perf_counter() - phase_started_at,
        function="cellprofiler_threshold_diagnostics",
        shape=tuple(np.shape(image)),
        proven_unit_interval_scale=proven_unit_interval_scale,
    )
    phase_started_at = time.perf_counter()
    result = CellProfilerThresholdDiagnostics(
        final_threshold=float(final_threshold),
        original_threshold=float(original_threshold),
        weighted_variance=float(np.mean(np.atleast_1d(weighted_variance))),
        sum_of_entropies=float(np.mean(np.atleast_1d(sum_of_entropies))),
    )
    log_profile(
        "threshold_diagnostics_finalize",
        time.perf_counter() - phase_started_at,
        function="cellprofiler_threshold_diagnostics",
    )
    log_profile(
        "threshold_diagnostics_total",
        time.perf_counter() - total_started_at,
        function="cellprofiler_threshold_diagnostics",
    )
    return result
