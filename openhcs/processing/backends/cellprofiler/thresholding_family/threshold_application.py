from __future__ import annotations

import logging
import time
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
from typing import Unpack
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitive_backends import (
    threshold_primitives,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CellProfilerThresholdAssignment,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdMethod,
    GlobalThresholdKeywordArguments,
    GlobalThresholdMethodParameters,
    GlobalThresholdRequest,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    clip_threshold,
    threshold_mask_for_image_domain,
)
import scipy.interpolate
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE,
    SCIPY_CONSTANT_BOUNDARY_MODE,
    _masked_kernel_convolution_2d_numba,
    _threshold_smoothing_kernel,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_settings import (
    CellProfilerThresholdSettings,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types import (
    CellProfilerThresholdDiagnostics,
    CellProfilerThresholdResult,
    CellProfilerThresholdScope,
)
from scipy import ndimage as ndi


def cellprofiler_get_global_threshold(
    image: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    threshold_min: float = 0,
    threshold_max: float = 1,
    threshold_correction_factor: float = 1,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    log_transform: bool = False,
    proven_unit_interval_scale: int | None = None,
    method_parameters: GlobalThresholdMethodParameters | None = None,
    **kwargs: Unpack[GlobalThresholdKeywordArguments],
) -> float:
    """Compute one global threshold using independent CP-compatible semantics."""
    primitives = threshold_primitives()
    method = threshold_method
    assignment = assign_middle_to_foreground
    if method_parameters is not None and kwargs:
        raise TypeError(
            "Pass either method_parameters or individual threshold method keyword arguments, not both."
        )
    resolved_parameters = (
        GlobalThresholdMethodParameters.from_kwargs(**kwargs)
        if method_parameters is None
        else method_parameters
    )
    threshold_image = np.asarray(image, dtype=np.float32)
    if log_transform:
        threshold_image, conversion = primitives.log_transform(threshold_image)
    else:
        conversion = None
    threshold_mask = (
        None
        if mask is None
        else threshold_mask_for_image_domain(
            mask, threshold_image.shape, context="Global threshold"
        )
    )
    values = (
        threshold_image[threshold_mask]
        if threshold_mask is not None
        else threshold_image.ravel()
    )
    finite_values = np.isfinite(values)
    if not bool(np.all(finite_values)):
        values = values[finite_values]
    if values.size == 0:
        threshold = 0.0
    elif np.all(values == values.ravel()[0]):
        threshold = float(values.ravel()[0])
    else:
        threshold = method.compute_global_threshold(
            GlobalThresholdRequest(
                primitives=primitives,
                threshold_image=threshold_image,
                threshold_mask=threshold_mask,
                values=values,
                assignment=assignment,
                log_transform=log_transform,
                proven_unit_interval_scale=(
                    proven_unit_interval_scale if not log_transform else None
                ),
                method_parameters=resolved_parameters,
            )
        )
    if conversion is not None:
        threshold = float(primitives.inverse_log_transform(threshold, conversion))
    threshold *= threshold_correction_factor
    return clip_threshold(threshold, threshold_min, threshold_max)

def cellprofiler_get_adaptive_threshold(
    image: np.ndarray,
    *,
    mask: np.ndarray | None = None,
    threshold_method: CellProfilerThresholdMethod = CellProfilerThresholdMethod.OTSU,
    window_size: int = 50,
    threshold_min: float = 0,
    threshold_max: float = 1,
    threshold_correction_factor: float = 1,
    assign_middle_to_foreground: CellProfilerThresholdAssignment = CellProfilerThresholdAssignment.FOREGROUND,
    global_limits: tuple[float, float] = (0.7, 1.5),
    log_transform: bool = False,
    method_parameters: GlobalThresholdMethodParameters | None = None,
    **kwargs: Unpack[GlobalThresholdKeywordArguments],
) -> np.ndarray:
    """Compute CP-style adaptive thresholds without depending on CP packages."""
    primitives = threshold_primitives()
    if method_parameters is not None and kwargs:
        raise TypeError(
            "Pass either method_parameters or individual threshold method keyword arguments, not both."
        )
    resolved_parameters = (
        GlobalThresholdMethodParameters.from_kwargs(**kwargs)
        if method_parameters is None
        else method_parameters
    )
    method = threshold_method
    assignment = assign_middle_to_foreground
    data = np.asarray(image, dtype=np.float32)
    if mask is not None:
        data = np.where(np.asarray(mask, dtype=bool), data, False)
    if log_transform:
        transformed, conversion = primitives.log_transform(data)
    else:
        transformed = data
        conversion = None
    if transformed.size == 0 or np.all(np.isnan(transformed)):
        thresholds = np.zeros_like(transformed)
    elif np.all(transformed == transformed.ravel()[0]):
        thresholds = np.full_like(transformed, transformed.ravel()[0])
    elif method.is_sauvola:
        if window_size % 2 == 0:
            window_size += 1
        thresholds = primitives.sauvola_threshold_image(
            transformed, window_size=window_size
        )
    else:
        thresholds = adaptive_threshold_blocks(
            transformed,
            window_size=window_size,
            threshold_method=method,
            assign_middle_to_foreground=assignment,
            method_parameters=resolved_parameters,
        )
    global_value = cellprofiler_get_global_threshold(
        transformed,
        mask=None,
        threshold_method=method,
        threshold_min=threshold_min,
        threshold_max=threshold_max,
        threshold_correction_factor=threshold_correction_factor,
        assign_middle_to_foreground=assignment,
        log_transform=False,
        method_parameters=resolved_parameters,
    )
    if conversion is not None:
        thresholds = primitives.inverse_log_transform(thresholds, conversion)
        global_value = float(primitives.inverse_log_transform(global_value, conversion))
    thresholds = thresholds * threshold_correction_factor
    t_min = max(threshold_min, global_value * global_limits[0])
    t_max = min(threshold_max, global_value * global_limits[1])
    thresholds[thresholds < t_min] = t_min
    thresholds[thresholds > t_max] = t_max
    return thresholds

def adaptive_threshold_blocks(
    image: np.ndarray,
    *,
    window_size: int,
    threshold_method: CellProfilerThresholdMethod,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
    method_parameters: GlobalThresholdMethodParameters,
) -> np.ndarray:

    image_size = np.array(image.shape[:2], dtype=int)
    nblocks = image_size // window_size
    if any((count < 2 for count in nblocks)):
        raise ValueError(
            f"Adaptive window cannot exceed 50% of an image dimension.\nWindow of {window_size}px is too large for a {image_size[1]}x{image_size[0]} image"
        )
    increment = np.array(image_size, dtype=float) / np.array(nblocks, dtype=float)
    block_threshold = np.zeros([nblocks[0], nblocks[1]])
    for row in range(nblocks[0]):
        row_start = int(row * increment[0])
        row_stop = int((row + 1) * increment[0])
        for column in range(nblocks[1]):
            column_start = int(column * increment[1])
            column_stop = int((column + 1) * increment[1])
            block = image[row_start:row_stop, column_start:column_stop]
            block = block[~np.logical_not(block)]
            block_threshold[row, column] = block_threshold_value(
                block,
                threshold_method=threshold_method,
                assign_middle_to_foreground=assign_middle_to_foreground,
                method_parameters=method_parameters,
            )
    spline_order = min(3, int(np.min(nblocks)) - 1)
    row_start = int(increment[0] / 2)
    row_end = int((nblocks[0] - 0.5) * increment[0])
    column_start = int(increment[1] / 2)
    column_end = int((nblocks[1] - 0.5) * increment[1])
    interpolation = scipy.interpolate.RectBivariateSpline(
        np.linspace(row_start, row_end, nblocks[0]),
        np.linspace(column_start, column_end, nblocks[1]),
        block_threshold,
        bbox=(0.5, image.shape[0] - 0.5, 0.5, image.shape[1] - 0.5),
        kx=spline_order,
        ky=spline_order,
    )
    return interpolation(
        np.linspace(0.5, int(nblocks[0] * increment[0]) - 0.5, image.shape[0]),
        np.linspace(0.5, int(nblocks[1] * increment[1]) - 0.5, image.shape[1]),
    )

def block_threshold_value(
    block: np.ndarray,
    *,
    threshold_method: CellProfilerThresholdMethod,
    assign_middle_to_foreground: CellProfilerThresholdAssignment,
    method_parameters: GlobalThresholdMethodParameters,
) -> float:
    if block.size == 0:
        return 0.0
    if np.all(block == block[0]):
        return float(block[0])
    if (
        threshold_method.is_multi_otsu
        and np.unique(block).size < 3
    ):
        return threshold_primitives().otsu_threshold(block)
    return cellprofiler_get_global_threshold(
        block,
        threshold_method=threshold_method,
        assign_middle_to_foreground=assign_middle_to_foreground,
        threshold_min=0,
        threshold_max=1,
        threshold_correction_factor=1,
        log_transform=False,
        method_parameters=method_parameters,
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


@lru_cache(maxsize=32)
def _full_threshold_mask_weight(shape: tuple[int, ...], sigma: float) -> np.ndarray:
    weight = ndi.gaussian_filter(
        np.ones(shape, dtype=np.float64),
        sigma=sigma,
        mode=SCIPY_CONSTANT_BOUNDARY_MODE,
        cval=0,
        truncate=4.0,
    )
    weight.setflags(write=False)
    return weight


def _threshold_gaussian_filter(array: np.ndarray, sigma: float) -> np.ndarray:
    array_data = np.asarray(array)
    return ndi.gaussian_filter(
        array_data,
        sigma=sigma,
        mode=SCIPY_CONSTANT_BOUNDARY_MODE,
        cval=0,
        truncate=4.0,
        output=np.empty(array_data.shape, dtype=np.float64),
    )


def smooth_threshold_application_image(
    image: np.ndarray,
    mask: np.ndarray,
    smoothing: float,
) -> tuple[np.ndarray, float]:
    """Return the masked image CellProfiler thresholds against after estimation."""
    sigma = float(smoothing) / CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE
    image_array = np.asarray(image)
    if sigma <= 0.0:
        return (image_array, 0.0)
    mask_array = threshold_mask_for_image_domain(
        mask, image_array.shape, context="Threshold application"
    )
    if mask_array is None:
        return _smooth_threshold_application_image_unmasked(image_array, smoothing)
    if capture_enabled():
        capture_array_fixture(
            "threshold_application",
            image=image_array,
            mask=mask_array,
            smoothing=np.asarray(smoothing, dtype=np.float64),
        )
    masked_image = np.where(mask_array, image_array, 0.0)
    smoothed_image = _threshold_gaussian_filter(masked_image, sigma)
    mask_weight = _threshold_gaussian_filter(mask_array.astype(np.float64), sigma)
    denominator = mask_weight + np.finfo(float).eps
    output = np.zeros(image_array.shape, dtype=np.float64)
    valid = mask_weight != 0
    output[valid] = smoothed_image[valid] / denominator[valid]
    return (output, sigma)


def _smooth_threshold_application_image_unmasked(
    image_array: np.ndarray,
    smoothing: float,
) -> tuple[np.ndarray, float]:
    """Return the unmasked image CellProfiler thresholds against after estimation."""
    sigma = float(smoothing) / CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE
    if sigma <= 0.0:
        return (image_array, 0.0)
    if capture_enabled():
        capture_array_fixture(
            "threshold_application",
            image=image_array,
            mask=np.ones(image_array.shape, dtype=bool),
            smoothing=np.asarray(smoothing, dtype=np.float64),
        )
    smoothed_image = _threshold_gaussian_filter(image_array, sigma)
    denominator = _full_threshold_mask_weight(image_array.shape, sigma) + np.finfo(float).eps
    smoothed_image /= denominator
    return (smoothed_image, sigma)


def _apply_threshold_to_image(
    image: np.ndarray,
    threshold: float | np.ndarray,
    mask: np.ndarray | None = None,
    smoothing: float = 0.0,
) -> tuple[np.ndarray, float]:
    image_array = np.asarray(image)
    normalized_mask = (
        None
        if mask is None
        else threshold_mask_for_image_domain(
            mask, image_array.shape, context="Threshold application"
        )
    )
    if normalized_mask is None:
        if smoothing == 0:
            blurred_image, sigma = image_array, 0.0
        else:
            blurred_image, sigma = _smooth_threshold_application_image_unmasked(
                image_array, smoothing
            )
        return (blurred_image >= threshold, sigma)
    if smoothing == 0:
        blurred_image, sigma = image_array, 0.0
    else:
        blurred_image, sigma = smooth_threshold_application_image(
            image_array, normalized_mask, smoothing
        )
    return ((blurred_image >= threshold) & normalized_mask, sigma)


class ThresholdSmoothingBackendStrategy(
    NumbaNumpyDefaultBackend,
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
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
        """Return the smoothed image and effective Gaussian sigma."""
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
    settings: CellProfilerThresholdSettings
    image_mask: np.ndarray | None = None
    proven_unit_interval_scale: int | None = None
    enabled: bool = True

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
        binary, _sigma = _apply_threshold_to_image(
            image=self.image,
            threshold=final_threshold,
            mask=threshold_mask,
            smoothing=application_smoothing,
        )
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
