"""Image quality Haralick, radial power spectrum, and focus score backends."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass

import numpy as np
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.caches import ProcessLocalBoundedCache

from openhcs.constants.constants import MemoryType
from openhcs.processing.backends.cellprofiler.image_processing.image_quality_numba_kernels import (
    _focus_score_numba,
    _haralick_h3_numba,
    _has_multiple_unique_values_numba,
    _least_squares_log_log_slope_numba,
    _local_focus_score_numba,
    _radial_real_spectrum_bins_numba,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    CentrosomeNumpyBackend,
    NativeNumpyBackend,
    NumbaNumpyDefaultBackend,
)


@dataclass(frozen=True)
class _RadialSpectrumGeometry:
    radii: np.ndarray
    labels: np.ndarray

    @staticmethod
    def labels_for_shape(shape: tuple[int, int]) -> np.ndarray:
        return np.arange(2, int(np.floor(min(shape) / 8.0)), dtype=int)


@dataclass
class RadialSpectrumGeometryCache(
    ProcessLocalBoundedCache[tuple[int, int], _RadialSpectrumGeometry]
):
    """Process-local numerical geometry with shared bounded storage."""

    max_entries: int = 16


class ImageQualityBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Image-quality primitives keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def haralick_h3(self, image: np.ndarray, *, scale: int) -> float:
        """Return CP-style Haralick H3 correlation for one image plane."""

    @abstractmethod
    def radial_power_spectrum(
        self, image: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Return CP-style radial Fourier spectrum bins."""


class NumpyImageQualityBackendStrategy(NativeNumpyBackend, ImageQualityBackendStrategy):
    """Independent NumPy implementation of image-quality primitives."""
    def haralick_h3(self, image: np.ndarray, *, scale: int) -> float:
        image_array = np.asarray(image, dtype=np.float32)
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"Image-quality Haralick correlation currently supports 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        return _haralick_h3_numpy(image_array, int(scale))

    def radial_power_spectrum(
        self, image: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        image_array = np.asarray(image, dtype=np.float64)
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"Image-quality radial power spectrum currently supports 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        if np.ptp(image_array) > 0.0:
            mean_value = float(np.mean(image_array))
            mad_value = float(np.median(np.abs(image_array - mean_value)))
            with np.errstate(divide="ignore", invalid="ignore"):
                image_array = image_array / mad_value
        return self._radial_power_spectrum(image_array - np.mean(image_array))

    def _radial_power_spectrum(
        self, centered: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        return _radial_power_spectrum_numpy(centered)


class NumbaNumpyImageQualityBackendStrategy(NumbaNumpyDefaultBackend, NumpyImageQualityBackendStrategy):
    """Numba-accelerated NumPy image-quality backend."""
    def prepare_backend(self) -> None:
        image = np.arange(25, dtype=np.float32).reshape((5, 5))
        self.haralick_h3(image, scale=1)
        self.radial_power_spectrum(np.arange(1024).reshape((32, 32)))

    def _radial_power_spectrum(
        self, centered: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        from scipy.fft import rfft2

        labels = _RadialSpectrumGeometry.labels_for_shape(centered.shape)
        if labels.size == 0:
            return (
                np.array([2], dtype=int),
                np.array([0], dtype=int),
                np.array([0], dtype=int),
            )
        magnitude, power = _radial_real_spectrum_bins_numba(
            rfft2(centered), centered.shape[1], int(labels[-1])
        )
        return labels, magnitude[labels], power[labels]

    def haralick_h3(self, image: np.ndarray, *, scale: int) -> float:
        image_array = np.asarray(image, dtype=np.float32)
        if image_array.ndim != 2:
            raise NotImplementedError(
                f"Numba image-quality Haralick correlation currently supports 2-D NumPy planes, got shape {image_array.shape!r}."
            )
        return float(
            _haralick_h3_numba(
                np.ascontiguousarray(image_array, dtype=np.float32), int(scale)
            )
        )


class CentrosomeNumpyImageQualityBackendStrategy(CentrosomeNumpyBackend, NumpyImageQualityBackendStrategy):
    """Compatibility provider backed by absorbed image-quality primitives."""


def image_quality_backend(
    *, backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION
) -> ImageQualityBackendStrategy:
    """Return the selected image-quality backend."""
    return ImageQualityBackendStrategy.for_memory_type(
        MemoryType.NUMPY, backend_provider=backend_provider
    )


def image_quality_focus_score(pixel_data: np.ndarray) -> float:
    """Calculate CP normalized-variance focus score."""
    if pixel_data.size == 0:
        return 0.0
    return float(_focus_score_numba(np.ascontiguousarray(pixel_data, dtype=np.float64)))


def image_quality_local_focus_score(pixel_data: np.ndarray, scale: int) -> float:
    """Calculate CP local focus score using grid-based normalized variance."""
    if pixel_data.size == 0 or scale <= 0:
        return 0.0
    return float(
        _local_focus_score_numba(
            np.ascontiguousarray(pixel_data, dtype=np.float64), int(scale)
        )
    )


def image_quality_haralick_correlation(
    pixel_data: np.ndarray,
    scale: int,
    *,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> float:
    """Calculate CellProfiler's Haralick H3 image-quality correlation."""
    if pixel_data.size == 0:
        return 0.0
    return image_quality_backend(backend_provider=backend_provider).haralick_h3(
        pixel_data, scale=scale
    )


def image_quality_power_spectrum_slope(
    pixel_data: np.ndarray,
    *,
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> float:
    """Calculate CellProfiler's log-log radial power spectrum slope."""
    if pixel_data.size == 0 or not image_quality_has_multiple_unique_values(pixel_data):
        return 0.0
    radii, magnitude, power = image_quality_backend(
        backend_provider=backend_provider
    ).radial_power_spectrum(pixel_data)
    if np.sum(magnitude) <= 0:
        return 0.0
    valid = magnitude > 0
    radii = radii[valid].reshape((-1, 1))
    power = power[valid].reshape((-1, 1))
    if radii.shape[0] <= 1:
        return 0.0
    slope_value = _least_squares_log_log_slope_numba(
        np.ascontiguousarray(radii.ravel(), dtype=np.float64),
        np.ascontiguousarray(power.ravel(), dtype=np.float64),
    )
    return float(slope_value) if np.isfinite(slope_value) else 0.0


def image_quality_has_multiple_unique_values(pixel_data: np.ndarray) -> bool:
    """Return whether ``np.unique(pixel_data)`` would contain more than one value."""
    return bool(
        _has_multiple_unique_values_numba(
            np.ascontiguousarray(pixel_data, dtype=np.float32)
        )
    )


def _haralick_h3_numpy(image: np.ndarray, scale: int) -> float:
    if image.size == 0 or scale < 1 or image.shape[1] <= scale:
        return 0.0
    minimum = float(np.min(image))
    maximum = float(np.max(image))
    divisor = maximum - minimum if maximum > minimum else 1.0
    quantized = np.floor((image - minimum) / divisor * 8.0).astype(np.int16)
    quantized = np.clip(quantized, 0, 7)
    level_count = int(np.max(quantized)) + 1
    if level_count <= 0:
        return 0.0
    left = quantized[:, :-scale].ravel()
    right = quantized[:, scale:].ravel()
    pair_count = left.size
    if pair_count == 0:
        return 0.0
    flat_indexes = level_count * left + right
    matrix = (
        np.bincount(flat_indexes, minlength=level_count * level_count)
        .reshape(level_count, level_count)
        .astype(float)
    )
    return _haralick_h3_from_matrix(matrix / float(pair_count))


def _haralick_h3_from_matrix(matrix: np.ndarray) -> float:
    total = float(np.sum(matrix))
    if total <= 0.0:
        return 0.0
    matrix = matrix / total
    px = matrix.sum(axis=1)
    py = matrix.sum(axis=0)
    px_total = float(np.sum(px))
    py_total = float(np.sum(py))
    if px_total <= 0.0 or py_total <= 0.0:
        return 0.0
    px = px / px_total
    py = py / py_total
    levels = np.arange(matrix.shape[0], dtype=float) + 1.0
    mux = float(np.sum(levels * px))
    muy = float(np.sum(levels * py))
    sigmax = float(np.sqrt(np.sum((levels - mux) ** 2 * px)))
    sigmay = float(np.sqrt(np.sum((levels - muy) ** 2 * py)))
    if sigmax <= 0.0 or sigmay <= 0.0:
        return 0.0
    summed = float(np.sum(np.outer(levels, levels) * matrix))
    value = (summed - mux * muy) / (sigmax * sigmay)
    return value if np.isfinite(value) else 0.0


def _radial_power_spectrum_numpy(
    centered: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    from scipy.fftpack import fft2

    magnitude = np.abs(fft2(centered))
    power = magnitude**2
    geometry = _radial_spectrum_geometry(centered.shape)
    labels = geometry.labels
    if labels.size == 0:
        return (
            np.array([2], dtype=int),
            np.array([0], dtype=int),
            np.array([0], dtype=int),
        )
    radii_flat = geometry.radii.ravel()
    return (
        labels,
        np.bincount(
            radii_flat, weights=magnitude.ravel(), minlength=int(labels[-1]) + 1
        )[labels],
        np.bincount(radii_flat, weights=power.ravel(), minlength=int(labels[-1]) + 1)[
            labels
        ],
    )


def _radial_spectrum_geometry(shape: tuple[int, int]) -> _RadialSpectrumGeometry:
    key = (int(shape[0]), int(shape[1]))
    geometry = RadialSpectrumGeometryCache.process_cache().cached_value(key)
    if geometry is not None:
        return geometry
    height, width = key
    row2 = np.arange(height).reshape((height, 1)) ** 2
    col2 = np.arange(width) ** 2
    radii2 = row2 + col2
    radii2 = np.minimum(radii2, np.flipud(radii2))
    radii2 = np.minimum(radii2, np.fliplr(radii2))
    geometry = _RadialSpectrumGeometry(
        radii=np.floor(np.sqrt(radii2)).astype(int) + 1,
        labels=_RadialSpectrumGeometry.labels_for_shape(key),
    )
    RadialSpectrumGeometryCache.process_cache().store_value(key, geometry)
    return geometry
