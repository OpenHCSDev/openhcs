from __future__ import annotations

import math
from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.measurements.runtime_measurements import MeasurementScalarLiteral
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.util.numba_runtime import njit
from openhcs.interop.cellprofiler.image_normalization import normalize_cellprofiler_image_payload
from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    CentrosomeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_diagnostics import smooth_with_deterministic_noise
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu import (
    CELLPROFILER_LI_TOLERANCE,
    _binned_mode_numba,
    _finite_flat_float32,
    _finite_flat_float64,
    _inverse_log_transform_numba,
    _isodata_threshold_numba,
    _li_threshold_numba,
    _li_tolerance_numba,
    _log_transform_numba,
    _mad_numba,
    _mean_threshold_numba,
    _minimum_threshold_numba,
    _multiotsu_three_class_thresholds_numba,
    _otsu_threshold_numba,
    _sauvola_threshold_image_numba,
    _triangle_threshold_numba,
    _weighted_otsu_threshold_numba_compatible,
    _yen_threshold_numba,
)

CELLPROFILER_BASIC_THRESHOLD_SMOOTHING_SCALE = 1.3488


SCIPY_CONSTANT_BOUNDARY_MODE = "constant"


CELLPROFILER_THRESHOLD_SMOOTHING_TRUNCATE_SIGMAS = 4.0


CELLPROFILER_THRESHOLD_SMOOTHING_HALF_MASS_FACTOR = 0.6744


CELLPROFILER_MULTI_OTSU_BINS = 128


CELLPROFILER_LOG_MULTI_OTSU_BINS = 128


CELLPROFILER_LOG_MULTI_OTSU_BIN_CENTER_OFFSET = 0.0


MAX_THRESHOLD_SELECTION_UNIT_INTERVAL_SCALE = int(np.iinfo(np.uint16).max)


class CellProfilerThresholdAssignment(Enum):
    """Closed foreground/background assignment for multi-class CP thresholds."""

    FOREGROUND = "Foreground"
    BACKGROUND = "Background"


class CellProfilerAveragingMethod(Enum):
    """Closed CP robust-background center estimators."""

    MEAN = "Mean"
    MEDIAN = "Median"
    MODE = "Mode"


class CellProfilerOtsuMethod(Enum):
    """Closed CP Otsu class-count selector."""

    TWO_CLASS = "Two classes"
    THREE_CLASS = "Three classes"

    @property
    def is_two_class(self) -> bool:
        return self is CellProfilerOtsuMethod.TWO_CLASS

    @property
    def is_three_class(self) -> bool:
        return self is CellProfilerOtsuMethod.THREE_CLASS


class CellProfilerVarianceMethod(Enum):
    """Closed CP robust-background spread estimators."""

    STANDARD_DEVIATION = "Standard deviation"
    MEDIAN_ABSOLUTE_DEVIATION = "Median absolute deviation"


class RobustBackgroundCenterStrategy(
    EnumKeyedStrategyMixin[CellProfilerAveragingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal center estimator for CP robust-background thresholding."""

    __registry_key__ = "averaging_method_label"
    __enum_member_attr__ = "averaging_method"
    averaging_method: ClassVar[CellProfilerAveragingMethod | None] = None
    averaging_method_label: ClassVar[str | None] = None

    @classmethod
    def for_averaging_method(
        cls, averaging_method: CellProfilerAveragingMethod
    ) -> RobustBackgroundCenterStrategy:
        return cls.for_enum_member(averaging_method)

    def center(self, values: np.ndarray) -> float:
        """Return the robust-background center for trimmed values."""
        return float(type(self)._center(values))

    @staticmethod
    @abstractmethod
    def _center(values: np.ndarray) -> float:
        """Return the strategy-specific center estimate."""


class MeanRobustBackgroundCenterStrategy(RobustBackgroundCenterStrategy):
    averaging_method = CellProfilerAveragingMethod.MEAN

    @staticmethod
    def _center(values: np.ndarray) -> float:
        return float(np.mean(values))


class MedianRobustBackgroundCenterStrategy(RobustBackgroundCenterStrategy):
    averaging_method = CellProfilerAveragingMethod.MEDIAN

    @staticmethod
    def _center(values: np.ndarray) -> float:
        return float(np.median(values))


class RobustBackgroundSpreadStrategy(
    EnumKeyedStrategyMixin[CellProfilerVarianceMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal spread estimator for CP robust-background thresholding."""

    __registry_key__ = "variance_method_label"
    __enum_member_attr__ = "variance_method"
    variance_method: ClassVar[CellProfilerVarianceMethod | None] = None
    variance_method_label: ClassVar[str | None] = None

    @classmethod
    def for_variance_method(
        cls, variance_method: CellProfilerVarianceMethod
    ) -> RobustBackgroundSpreadStrategy:
        return cls.for_enum_member(variance_method)

    @abstractmethod
    def spread(self, values: np.ndarray) -> float:
        """Return the robust-background spread for trimmed values."""


class StandardDeviationRobustBackgroundSpreadStrategy(RobustBackgroundSpreadStrategy):
    variance_method = CellProfilerVarianceMethod.STANDARD_DEVIATION

    def spread(self, values: np.ndarray) -> float:
        return float(np.std(values))


def normalize_cellprofiler_image(image: RuntimeArrayData) -> np.ndarray:
    """Return an image in CellProfiler's normalized pixel-data convention."""
    return normalize_cellprofiler_image_payload( image, dtype=np.float32, ).data


def _threshold_smoothing_kernel(
    smoothing: float, threshold_method: object | None, *, log_transform: bool = False
) -> tuple[float, np.ndarray]:
    sigma, radius = _threshold_smoothing_kernel_parameters(smoothing)
    coordinates = np.arange(-radius, radius + 1, dtype=np.float64)
    y, x = np.meshgrid(coordinates, coordinates, indexing="ij")
    radius_squared = float(radius * radius)
    distance_squared = x * x + y * y
    effective_sigma = 2.0 * sigma
    kernel = np.exp(-0.5 * distance_squared / (effective_sigma * effective_sigma))
    kernel[distance_squared > radius_squared] = 0.0
    kernel /= np.sum(kernel)
    return (sigma, kernel.astype(np.float64, copy=False))


def _threshold_smoothing_kernel_parameters(smoothing: float) -> tuple[float, int]:
    sigma = float(smoothing) / CELLPROFILER_THRESHOLD_SMOOTHING_HALF_MASS_FACTOR
    radius = max(
        1, int(math.ceil(sigma * CELLPROFILER_THRESHOLD_SMOOTHING_TRUNCATE_SIGMAS))
    )
    return (sigma, radius)


@njit(cache=True)
def _masked_kernel_convolution_2d_numba(
    image: np.ndarray, mask: np.ndarray, kernel: np.ndarray
) -> np.ndarray:
    height, width = image.shape
    kernel_height, kernel_width = kernel.shape
    center_y = kernel_height // 2
    center_x = kernel_width // 2
    output = np.empty((height, width), dtype=np.float64)
    eps = np.finfo(np.float64).eps
    for y in range(height):
        for x in range(width):
            weighted_sum = 0.0
            weight = 0.0
            for ky in range(kernel_height):
                iy = y + ky - center_y
                if iy < 0 or iy >= height:
                    continue
                for kx in range(kernel_width):
                    ix = x + kx - center_x
                    if ix < 0 or ix >= width or (not mask[iy, ix]):
                        continue
                    kernel_value = kernel[ky, kx]
                    weight += kernel_value
                    weighted_sum += image[iy, ix] * kernel_value
            output[y, x] = weighted_sum / (weight + eps)
    return output


@dataclass(frozen=True)
class NumbaLogTransformConversion:
    """State needed to invert the CP-style log normalization."""

    noise_min: float
    log_min: float
    log_max: float


def threshold_histogram_bin_width(values: np.ndarray, nbins: int) -> float:
    values_array = np.asarray(values, dtype=np.float64)
    finite_values = values_array[np.isfinite(values_array)]
    if finite_values.size == 0 or nbins <= 0:
        return 0.0
    value_min = float(np.min(finite_values))
    value_max = float(np.max(finite_values))
    if value_max == value_min:
        return 0.0
    return (value_max - value_min) / float(nbins)


Assignment = CellProfilerThresholdAssignment


AveragingMethod = CellProfilerAveragingMethod


VarianceMethod = CellProfilerVarianceMethod


@dataclass(frozen=True)
class ThresholdMeasurementFeatureRecord(MeasurementFeatureRecord):
    """Record that can expose its threshold-diagnostic measurement fields."""

    def threshold_measurement_record(self) -> MeasurementFeatureRecord:
        """Return the row whose fields are emitted as Threshold measurements."""
        return self


@dataclass(frozen=True)
class GuideThresholdMeasurementField:
    """The measurement field present only for adaptive thresholding."""

    guide_threshold: float = 0.0


class _ThresholdEmbeddedMaskRuntimeParameter(KeywordRuntimeParameter):
    """Mask projected from the primary image payload when one is present."""

    parameter_name = "mask"
    annotation_type = np.ndarray | None
    parameter_default = None


def _li_tolerance_numpy(values: np.ndarray) -> float:
    if values.size < 2:
        return CELLPROFILER_LI_TOLERANCE
    if values.size > 1024:
        stride = (values.size + 1023) // 1024
        observed = np.unique(np.asarray(values.flat[::stride], dtype=np.float64))
        differences = np.diff(observed)
        # This pair also occurs in the full array, whose minimum positive gap
        # cannot be larger. A gap at most twice the floor proves the tolerance.
        if np.any((differences > 0) & (differences <= 2.0 * CELLPROFILER_LI_TOLERANCE)):
            return CELLPROFILER_LI_TOLERANCE
    unique_values = np.unique(np.asarray(values, dtype=np.float64).ravel())
    if unique_values.size < 2:
        return CELLPROFILER_LI_TOLERANCE
    positive_diffs = np.diff(unique_values)
    positive_diffs = positive_diffs[positive_diffs > 0]
    if positive_diffs.size == 0:
        return CELLPROFILER_LI_TOLERANCE
    return max(float(np.min(positive_diffs) / 2.0), CELLPROFILER_LI_TOLERANCE)


class ModeRobustBackgroundCenterStrategy(RobustBackgroundCenterStrategy):
    averaging_method = CellProfilerAveragingMethod.MODE

    @staticmethod
    def _center(values: np.ndarray) -> float:
        return float(threshold_primitives().binned_mode(values))


class MedianAbsoluteDeviationRobustBackgroundSpreadStrategy(
    RobustBackgroundSpreadStrategy
):
    variance_method = CellProfilerVarianceMethod.MEDIAN_ABSOLUTE_DEVIATION

    def spread(self, values: np.ndarray) -> float:
        return float(threshold_primitives().mad(values))


class ThresholdPrimitiveBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Small threshold helper primitives supplied by an explicit provider."""


    @abstractmethod
    def log_transform(self, values: np.ndarray) -> tuple[np.ndarray, object]:
        """Return CP-compatible log-transformed values and conversion state."""

    @abstractmethod
    def inverse_log_transform(
        self, values: float | np.ndarray, conversion: object
    ) -> float | np.ndarray:
        """Map CP-compatible log-threshold values back to image space."""

    @abstractmethod
    def binned_mode(self, values: np.ndarray) -> float:
        """Return CP-compatible binned mode."""

    @abstractmethod
    def mad(self, values: np.ndarray) -> float:
        """Return CP-compatible median absolute deviation."""

    @abstractmethod
    def otsu_threshold(self, values: np.ndarray) -> float:
        """Return CP-compatible Otsu threshold."""

    @abstractmethod
    def weighted_otsu_threshold(self, values: np.ndarray) -> float:
        """Return CellProfiler's two-class weighted-variance Otsu threshold."""

    @abstractmethod
    def li_threshold(self, values: np.ndarray) -> float:
        """Return Li's minimum cross-entropy threshold."""

    @abstractmethod
    def triangle_threshold(self, values: np.ndarray) -> float:
        """Return triangle-method threshold."""

    @abstractmethod
    def isodata_threshold(self, values: np.ndarray) -> float:
        """Return iterative intermeans threshold."""

    @abstractmethod
    def mean_threshold(self, values: np.ndarray) -> float:
        """Return arithmetic mean threshold."""

    @abstractmethod
    def yen_threshold(self, values: np.ndarray) -> float:
        """Return Yen threshold."""

    @abstractmethod
    def minimum_threshold(self, values: np.ndarray) -> float:
        """Return histogram minimum threshold."""

    @abstractmethod
    def multiotsu_thresholds(self, values: np.ndarray, *, nbins: int) -> np.ndarray:
        """Return two thresholds for CP-compatible three-class Otsu."""

    @abstractmethod
    def sauvola_threshold_image(
        self, image: np.ndarray, *, window_size: int
    ) -> np.ndarray:
        """Return per-pixel Sauvola thresholds."""

    @abstractmethod
    def minimum_cross_entropy_threshold(
        self,
        image: np.ndarray,
        mask: np.ndarray | None = None,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> float:
        """Return CP-compatible minimum cross-entropy threshold."""


class NumpyThresholdPrimitives(ThresholdPrimitiveBackendStrategy):
    """Threshold primitives for NumPy-memory images, shared by every NumPy provider.

    Declares no memory type, so it is not registered itself; each provider
    subclass adds its own provider mixin and default flag.
    """
    def prepare_backend(self) -> None:
        values = np.linspace(0.01, 1.0, 32, dtype=np.float64)
        image = values[:25].reshape((5, 5))
        quantized_image = np.rint(
            image.astype(np.float32) * np.float32(255)
        ) / np.float32(255)
        quantized_mask = np.ones(quantized_image.shape, dtype=np.bool_)
        quantized_mask[:, :1] = False
        transformed, conversion = self.log_transform(values.astype(np.float32))
        self.inverse_log_transform(transformed, conversion)
        self.binned_mode(values)
        self.mad(values)
        self.otsu_threshold(values)
        self.weighted_otsu_threshold(values.astype(np.float32))
        # Repeated intensities take the counted-rank weighted Otsu kernels.
        self.weighted_otsu_threshold(np.repeat(values, 2).astype(np.float32))
        # Two separated modes: the histogram minimum exists.
        self.minimum_threshold(np.repeat(np.array([0.0, 1.0]), 8))
        self.li_threshold(values)
        self.triangle_threshold(values)
        self.isodata_threshold(values)
        self.mean_threshold(values)
        self.yen_threshold(values)
        self.multiotsu_thresholds(values, nbins=16)
        self.sauvola_threshold_image(image, window_size=3)
        self.minimum_cross_entropy_threshold(image)
        self.minimum_cross_entropy_threshold(
            quantized_image, proven_unit_interval_scale=255
        )
        self.minimum_cross_entropy_threshold(
            quantized_image, mask=quantized_mask, proven_unit_interval_scale=255
        )

    def log_transform(self, values: np.ndarray) -> tuple[np.ndarray, object]:
        values_array = np.asarray(values, dtype=np.float32)
        transformed, noise_min, log_min, log_max = _log_transform_numba(
            np.ascontiguousarray(values_array.ravel())
        )
        return (
            transformed.reshape(values_array.shape),
            NumbaLogTransformConversion(
                noise_min=float(noise_min),
                log_min=float(log_min),
                log_max=float(log_max),
            ),
        )

    def inverse_log_transform(
        self, values: float | np.ndarray, conversion: object
    ) -> float | np.ndarray:
        if not isinstance(conversion, NumbaLogTransformConversion):
            raise TypeError(
                "Numba threshold primitive inverse_log_transform requires NumbaLogTransformConversion state."
            )
        values_array = np.asarray(values, dtype=np.float64)
        inverted = _inverse_log_transform_numba(
            np.ascontiguousarray(values_array.ravel()),
            conversion.log_min,
            conversion.log_max,
        ).reshape(values_array.shape)
        if np.isscalar(values):
            return float(inverted.reshape(-1)[0])
        return inverted.astype(np.float32, copy=False)

    def binned_mode(self, values: np.ndarray) -> float:
        return float(_binned_mode_numba(_finite_flat_float64(values)))

    def mad(self, values: np.ndarray) -> float:
        return float(_mad_numba(_finite_flat_float64(values)))

    def otsu_threshold(self, values: np.ndarray) -> float:
        return float(_otsu_threshold_numba(_finite_flat_float64(values), 256))

    def weighted_otsu_threshold(self, values: np.ndarray) -> float:
        values_array = np.asarray(values, dtype=np.float32)
        transformed, _noise_min, log_min, log_max = _log_transform_numba(
            np.ascontiguousarray(values_array.ravel())
        )
        threshold = _weighted_otsu_threshold_numba_compatible(transformed, 256)
        return float(
            _inverse_log_transform_numba(
                np.asarray([threshold], dtype=np.float64), log_min, log_max
            )[0]
        )

    def li_threshold(self, values: np.ndarray) -> float:
        values_array = np.asarray(values)
        if values_array.dtype == np.float32:
            finite_values32 = _finite_flat_float32(values_array)
            finite_values = np.ascontiguousarray(finite_values32, dtype=np.float64)
            return float(
                _li_threshold_numba(finite_values, _li_tolerance_numba(finite_values))
            )
        finite_values = _finite_flat_float64(values_array)
        return float(
            _li_threshold_numba(finite_values, _li_tolerance_numba(finite_values))
        )

    def triangle_threshold(self, values: np.ndarray) -> float:
        return float(_triangle_threshold_numba(_finite_flat_float64(values), 256))

    def isodata_threshold(self, values: np.ndarray) -> float:
        return float(_isodata_threshold_numba(_finite_flat_float64(values)))

    def mean_threshold(self, values: np.ndarray) -> float:
        return float(_mean_threshold_numba(_finite_flat_float64(values)))

    def yen_threshold(self, values: np.ndarray) -> float:
        return float(_yen_threshold_numba(_finite_flat_float64(values), 256))

    def minimum_threshold(self, values: np.ndarray) -> float:
        threshold = float(_minimum_threshold_numba(_finite_flat_float64(values), 256))
        if not np.isfinite(threshold):
            raise ValueError(
                "Histogram minimum threshold requires a bimodal histogram."
            )
        return threshold

    def multiotsu_thresholds(self, values: np.ndarray, *, nbins: int) -> np.ndarray:
        return _multiotsu_three_class_thresholds_numba(
            _finite_flat_float64(values), int(nbins)
        )

    def sauvola_threshold_image(
        self, image: np.ndarray, *, window_size: int
    ) -> np.ndarray:
        image_array = np.asarray(image, dtype=np.float64)
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"CellProfiler Sauvola thresholding currently supports 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        return _sauvola_threshold_image_numba(
            np.ascontiguousarray(image_array), int(window_size), 0.2, 1.0
        )

    def minimum_cross_entropy_threshold(
        self,
        image: np.ndarray,
        mask: np.ndarray | None = None,
        *,
        proven_unit_interval_scale: int | None = None,
    ) -> float:
        image_array = np.asarray(image)
        if mask is None:
            if image_array.dtype == np.float32:
                values32 = _finite_flat_float32(image_array)
                return _li_threshold_float32_numpy(values32)
            values = _finite_flat_float64(image_array)
        else:
            mask_array = np.asarray(mask, dtype=bool)
            if mask_array.shape != image_array.shape:
                raise ValueError(
                    f"Minimum cross-entropy mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
                )
            if image_array.dtype == np.float32:
                values32 = _finite_flat_float32(image_array[mask_array])
                return _li_threshold_float32_numpy(values32)
            values = _finite_flat_float64(image_array[mask_array])
        return float(_li_threshold_numba(values, _li_tolerance_numba(values)))


class NumbaNumpyThresholdPrimitiveBackendStrategy(NumbaNumpyDefaultBackend, NumpyThresholdPrimitives):
    """Numba-backed threshold primitives for NumPy-memory images."""


class CentrosomeNumpyThresholdPrimitiveBackendStrategy(CentrosomeNumpyBackend, NumpyThresholdPrimitives):
    """Centrosome provider backed by the same absorbed threshold primitives."""


def threshold_primitives(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ThresholdPrimitiveBackendStrategy:
    """Return the selected threshold primitive backend."""
    return ThresholdPrimitiveBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )


def threshold_multiotsu(values: np.ndarray, *, nbins: int) -> np.ndarray:
    """Compute CP-compatible multi-Otsu thresholds for the observed value range."""
    if values.size == 0:
        return np.zeros((2,), dtype=float)
    return threshold_primitives().multiotsu_thresholds(values, nbins=nbins)


def _li_threshold_float32_numpy(values: np.ndarray) -> float:
    """Return Li threshold with NumPy float32 reduction semantics.

    CP-compatible pipelines normalize images to float32 before thresholding.
    NumPy's float32 reduction order is observable here: a small threshold drift
    is enough to move object boundaries. Keep this semantic path explicit rather
    than hiding it as a backend fallback.
    """
    image = np.asarray(values, dtype=np.float32)
    if image.size == 0:
        return 0.0
    if np.all(image == image.flat[0]):
        return float(image.flat[0])
    image = image.copy()
    image_min = np.min(image)
    image -= image_min
    tolerance = _li_tolerance_numpy(image)
    threshold_next = np.mean(image)
    threshold_current = -2.0 * tolerance
    iterations = 0
    while abs(threshold_next - threshold_current) > tolerance and iterations < 1000:
        threshold_current = threshold_next
        foreground = image > threshold_current
        mean_foreground = np.mean(image[foreground])
        mean_background = np.mean(image[~foreground])
        if mean_background == 0.0:
            break
        threshold_next = (mean_background - mean_foreground) / (
            np.log(mean_background) - np.log(mean_foreground)
        )
        iterations += 1
    return float(threshold_next + image_min)


def _numpy_threshold_weighted_variance(
    image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
) -> float:
    image_array = np.asarray(image)
    mask_array = np.asarray(mask, dtype=bool)
    if not np.any(mask_array):
        return 0.0
    minval = float(np.max(image_array[mask_array]) / 256)
    if minval == 0:
        return 0.0
    fg = np.log2(np.maximum(image_array[binary_image & mask_array], minval))
    bg = np.log2(np.maximum(image_array[~binary_image & mask_array], minval))
    nfg = fg.size
    nbg = bg.size
    if nfg == 0:
        return float(np.var(bg))
    if nbg == 0:
        return float(np.var(fg))
    return float((np.var(fg) * nfg + np.var(bg) * nbg) / (nfg + nbg))


def _numpy_threshold_sum_of_entropies(
    image: np.ndarray, mask: np.ndarray, binary_image: np.ndarray
) -> float:
    image_array = np.asarray(image)
    mask_array = np.asarray(mask, dtype=bool).copy()
    binary_array = np.asarray(binary_image, dtype=bool)
    if (
        mask_array.shape == image_array.shape
        and bool(np.all(mask_array))
        and bool(np.all(np.isfinite(image_array)))
    ):
        return _numpy_threshold_sum_of_entropies_full_finite(
            image_array,
            binary_array,
        )
    mask_array[np.isnan(image_array)] = False
    if not np.any(mask_array):
        return 0.0
    minval = float(np.max(image_array[mask_array]) / 256)
    if minval == 0:
        return 0.0
    clamped_image = image_array.copy()
    clamped_image[clamped_image < minval] = minval
    smoothed_image = smooth_with_deterministic_noise(clamped_image, bits=8)
    im_min = np.min(smoothed_image)
    im_max = np.max(smoothed_image)
    upper = np.log2(im_max)
    lower = np.log2(im_min)
    if upper == lower:
        return float(math.log(np.sum(mask_array), 2))
    fg = smoothed_image[binary_image & mask_array]
    bg = smoothed_image[~binary_image & mask_array]
    if len(fg) == 0 or len(bg) == 0:
        return 0.0
    hfg = np.histogram(np.log2(fg), 256, range=(lower, upper), weights=None)[0]
    hbg = np.histogram(np.log2(bg), 256, range=(lower, upper), weights=None)[0]
    hfg = hfg[hfg > 0]
    hbg = hbg[hbg > 0]
    if hfg.size == 0:
        hfg = np.ones((1,), int)
    if hbg.size == 0:
        hbg = np.ones((1,), int)
    hfg = hfg.astype(float) / float(np.sum(hfg))
    hbg = hbg.astype(float) / float(np.sum(hbg))
    return float(np.sum(hfg * np.log2(hfg)) + np.sum(hbg * np.log2(hbg)))


def _numpy_threshold_sum_of_entropies_full_finite(
    image: np.ndarray, binary_image: np.ndarray
) -> float:
    """Return exact CellProfiler entropy for a full finite image domain."""
    minval = float(np.max(image) / 256)
    if minval == 0:
        return 0.0
    smoothed_image = smooth_with_deterministic_noise(
        np.maximum(image, minval),
        bits=8,
    )
    im_min = np.min(smoothed_image)
    im_max = np.max(smoothed_image)
    upper = np.log2(im_max)
    lower = np.log2(im_min)
    if upper == lower:
        return float(math.log(image.size, 2))
    fg = smoothed_image[binary_image]
    bg = smoothed_image[~binary_image]
    if len(fg) == 0 or len(bg) == 0:
        return 0.0
    hfg = np.histogram(np.log2(fg), 256, range=(lower, upper), weights=None)[0]
    hbg = np.histogram(np.log2(bg), 256, range=(lower, upper), weights=None)[0]
    hfg = hfg[hfg > 0]
    hbg = hbg[hbg > 0]
    if hfg.size == 0:
        hfg = np.ones((1,), int)
    if hbg.size == 0:
        hbg = np.ones((1,), int)
    hfg = hfg.astype(float) / float(np.sum(hfg))
    hbg = hbg.astype(float) / float(np.sum(hbg))
    return float(np.sum(hfg * np.log2(hfg)) + np.sum(hbg * np.log2(hbg)))


class LegacyCellProfilerThresholdVersionAuthority(ABC):
    """Nominal authority for CellProfiler threshold-setting schema versions."""

    setting_name: ClassVar[str] = "Threshold setting version"

    @classmethod
    def version_for(cls, module: ModuleBlock) -> int | None:
        value = CellProfilerModuleSettings.setting_value(module, cls.setting_name)
        if value is None:
            return None
        return MeasurementScalarLiteral(value).integer_value

    @classmethod
    def is_legacy_v10_or_older(cls, module: ModuleBlock) -> bool:
        version = cls.version_for(module)
        return version is not None and version <= 10
