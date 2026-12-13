from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
from arraybridge.types import MemoryType
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    CentrosomeNumpyBackend,
    NumbaNumpyDefaultBackend,
)
from openhcs.processing.backends.cellprofiler.thresholding_family.thresholding_threshold_numba_otsu import (
    CELLPROFILER_LI_TOLERANCE,
    _binned_mode_numba,
    _finite_flat,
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


@dataclass(frozen=True)
class NumbaLogTransformConversion:
    """State needed to invert the CP-style log normalization."""

    noise_min: float
    log_min: float
    log_max: float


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
        return float(_binned_mode_numba(_finite_flat(values)))

    def mad(self, values: np.ndarray) -> float:
        return float(_mad_numba(_finite_flat(values)))

    def otsu_threshold(self, values: np.ndarray) -> float:
        return float(_otsu_threshold_numba(_finite_flat(values), 256))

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
            finite_values = np.ascontiguousarray(
                _finite_flat(values_array, np.float32), dtype=np.float64
            )
        else:
            finite_values = _finite_flat(values_array)
        return float(
            _li_threshold_numba(finite_values, _li_tolerance_numba(finite_values))
        )

    def triangle_threshold(self, values: np.ndarray) -> float:
        return float(_triangle_threshold_numba(_finite_flat(values), 256))

    def isodata_threshold(self, values: np.ndarray) -> float:
        return float(_isodata_threshold_numba(_finite_flat(values)))

    def mean_threshold(self, values: np.ndarray) -> float:
        return float(_mean_threshold_numba(_finite_flat(values)))

    def yen_threshold(self, values: np.ndarray) -> float:
        return float(_yen_threshold_numba(_finite_flat(values), 256))

    def minimum_threshold(self, values: np.ndarray) -> float:
        threshold = float(_minimum_threshold_numba(_finite_flat(values), 256))
        if not np.isfinite(threshold):
            raise ValueError(
                "Histogram minimum threshold requires a bimodal histogram."
            )
        return threshold

    def multiotsu_thresholds(self, values: np.ndarray, *, nbins: int) -> np.ndarray:
        return _multiotsu_three_class_thresholds_numba(
            _finite_flat(values), int(nbins)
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
            selected = image_array
        else:
            mask_array = np.asarray(mask, dtype=bool)
            if mask_array.shape != image_array.shape:
                raise ValueError(
                    f"Minimum cross-entropy mask must match the image shape; got mask {mask_array.shape!r} for image {image_array.shape!r}."
                )
            selected = image_array[mask_array]
        if selected.dtype == np.float32:
            return _li_threshold_float32_numpy(_finite_flat(selected, np.float32))
        values = _finite_flat(selected)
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
