from __future__ import annotations

import logging
import time
from abc import abstractmethod

import cv2
import numpy as np
from skimage import morphology
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES
from metaclass_registry import AutoRegisterMeta

from arraybridge.types import MemoryType
from openhcs.processing.backends.cellprofiler._granularity_native import reconstruct_f32 as _reconstruct_f32
from openhcs.processing.backends.cellprofiler.measurements.granularity_reconstruction_numba_kernels import (
    _granularity_reconstruction_radius_one_numba,
    _granularity_reconstruction_radius_one_numba_with_queue,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    CppBackendProvider,
    NativeNumpyBackend,
    NumbaNumpyBackend,
    NumpyDefaultBackend,
    OpenCVNumpyBackend,
)

logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


def log_profile(label: str, seconds: float, **fields: object) -> None:
    """Emit one granularity runtime profile event when enabled."""
    runtime_profiler.log(label, seconds, **fields)


class GranularityReconstructionBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Exact grayscale reconstruction backend used by MeasureGranularity."""


    @abstractmethod
    def reconstruct_radius_one(
        self,
        seed: np.ndarray,
        mask: np.ndarray,
    ) -> np.ndarray:
        """Return reconstruction-by-dilation for the fixed CP granularity footprint."""

    def reconstruct_series(
        self,
        pixels: np.ndarray,
        spectrum_length: int,
    ) -> tuple[np.ndarray, ...]:
        """Return the erosion/reconstruction images for one granularity spectrum."""
        ero = pixels.copy()
        footprint = morphology.disk(1, dtype=np.uint8)
        reconstructions = []
        erosion_seconds = 0.0
        reconstruction_seconds = 0.0
        for index in range(int(spectrum_length)):
            phase_started_at = time.perf_counter()
            ero = granularity_grey_erosion(ero, footprint)
            erosion_seconds += time.perf_counter() - phase_started_at
            phase_started_at = time.perf_counter()
            reconstruction = self.reconstruct_radius_one(ero, pixels)
            reconstruction_seconds += time.perf_counter() - phase_started_at
            log_profile(
                "granularity_reconstruction_iteration",
                time.perf_counter() - phase_started_at,
                function="measure_granularity_objects",
                iteration=index + 1,
                shape=tuple((int(value) for value in pixels.shape)),
            )
            reconstructions.append(reconstruction)
        log_profile(
            "granularity_reconstruction_erosion_total",
            erosion_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        log_profile(
            "granularity_reconstruction_dilation_total",
            reconstruction_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        return tuple(reconstructions)


class NativeGranularityReconstructionBackendStrategy(
    NativeNumpyBackend, GranularityReconstructionBackendStrategy
):
    """Reference skimage reconstruction backend for granularity."""
    def reconstruct_radius_one(
        self,
        seed: np.ndarray,
        mask: np.ndarray,
    ) -> np.ndarray:
        footprint = morphology.disk(1, dtype=bool)
        return morphology.reconstruction(seed, mask, footprint=footprint)


class NumbaGranularityReconstructionBackendStrategy(
    NumbaNumpyBackend,
    GranularityReconstructionBackendStrategy,
):
    """Single-thread exact radius-one FIFO reconstruction for granularity spectra."""

    def prepare_backend(self) -> None:
        for dtype in NUMBA_FLOAT_DTYPES:
            seed = np.zeros((8, 8), dtype=dtype)
            mask = np.zeros((8, 8), dtype=dtype)
            mask[2:6, 2:6] = 1.0
            seed[3:5, 3:5] = 1.0
            self.reconstruct_radius_one(seed, mask)

    def reconstruct_radius_one(
        self,
        seed: np.ndarray,
        mask: np.ndarray,
    ) -> np.ndarray:
        seed_array = np.asarray(seed)
        mask_array = np.asarray(mask)
        if seed_array.ndim != 2 or mask_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        if seed_array.shape != mask_array.shape:
            raise ValueError(
                "Granularity reconstruction seed and mask shapes must match, "
                f"got {seed_array.shape!r} and {mask_array.shape!r}."
            )
        return _granularity_reconstruction_radius_one_numba(
            np.ascontiguousarray(seed_array),
            np.ascontiguousarray(mask_array),
        )

    def reconstruct_series(
        self,
        pixels: np.ndarray,
        spectrum_length: int,
    ) -> tuple[np.ndarray, ...]:
        pixels_array = np.ascontiguousarray(np.asarray(pixels))
        if pixels_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        ero = pixels_array.copy()
        footprint = morphology.disk(1, dtype=np.uint8)
        queue_rows = np.empty(pixels_array.size, dtype=np.int64)
        queue_cols = np.empty(pixels_array.size, dtype=np.int64)
        queued = np.empty(pixels_array.shape, dtype=np.bool_)
        reconstructions = []
        erosion_seconds = 0.0
        reconstruction_seconds = 0.0
        for index in range(int(spectrum_length)):
            phase_started_at = time.perf_counter()
            ero = granularity_grey_erosion(ero, footprint)
            erosion_seconds += time.perf_counter() - phase_started_at
            phase_started_at = time.perf_counter()
            reconstruction = _granularity_reconstruction_radius_one_numba_with_queue(
                np.ascontiguousarray(ero),
                pixels_array,
                queue_rows,
                queue_cols,
                queued,
            )
            reconstruction_seconds += time.perf_counter() - phase_started_at
            log_profile(
                "granularity_reconstruction_iteration",
                time.perf_counter() - phase_started_at,
                function="measure_granularity_objects",
                iteration=index + 1,
                shape=tuple((int(value) for value in pixels_array.shape)),
            )
            reconstructions.append(reconstruction)
        log_profile(
            "granularity_reconstruction_erosion_total",
            erosion_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        log_profile(
            "granularity_reconstruction_dilation_total",
            reconstruction_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        return tuple(reconstructions)


class CppGranularityReconstructionBackendStrategy(
    NumpyDefaultBackend,
    GranularityReconstructionBackendStrategy,
):
    """Exact single-thread reconstruction backed by the C++ extension."""

    backend_provider = CppBackendProvider

    def reconstruct_radius_one(
        self,
        seed: np.ndarray,
        mask: np.ndarray,
    ) -> np.ndarray:
        seed_array = np.asarray(seed)
        mask_array = np.asarray(mask)
        if seed_array.ndim != 2 or mask_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        if seed_array.shape != mask_array.shape:
            raise ValueError(
                "Granularity reconstruction seed and mask shapes must match, "
                f"got {seed_array.shape!r} and {mask_array.shape!r}."
            )
        if seed_array.dtype != np.float32 or mask_array.dtype != np.float32:
            return (
                NumbaGranularityReconstructionBackendStrategy().reconstruct_radius_one(
                    seed_array, mask_array
                )
            )
        seed_array = np.ascontiguousarray(seed_array)
        mask_array = np.ascontiguousarray(mask_array)
        output = np.empty_like(seed_array)
        capacity = seed_array.size
        _reconstruct_f32(
            seed_array,
            mask_array,
            output,
            np.empty(capacity, dtype=np.uint32),
            np.empty(capacity, dtype=np.uint32),
            np.empty(capacity, dtype=np.uint8),
        )
        return output

    def reconstruct_series(
        self,
        pixels: np.ndarray,
        spectrum_length: int,
    ) -> tuple[np.ndarray, ...]:
        pixels_array = np.ascontiguousarray(np.asarray(pixels))
        if pixels_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        if pixels_array.dtype != np.float32:
            return NumbaGranularityReconstructionBackendStrategy().reconstruct_series(
                pixels_array, spectrum_length
            )
        ero = pixels_array.copy()
        footprint = morphology.disk(1, dtype=np.uint8)
        capacity = pixels_array.size
        queue_rows = np.empty(capacity, dtype=np.uint32)
        queue_cols = np.empty(capacity, dtype=np.uint32)
        queued = np.empty(capacity, dtype=np.uint8)
        reconstructions = []
        erosion_seconds = 0.0
        reconstruction_seconds = 0.0
        for index in range(int(spectrum_length)):
            phase_started_at = time.perf_counter()
            ero = granularity_grey_erosion(ero, footprint)
            erosion_seconds += time.perf_counter() - phase_started_at
            phase_started_at = time.perf_counter()
            reconstruction = np.empty_like(pixels_array)
            _reconstruct_f32(
                np.ascontiguousarray(ero),
                pixels_array,
                reconstruction,
                queue_rows,
                queue_cols,
                queued,
            )
            reconstruction_seconds += time.perf_counter() - phase_started_at
            log_profile(
                "granularity_reconstruction_iteration",
                time.perf_counter() - phase_started_at,
                function="measure_granularity_objects",
                iteration=index + 1,
                shape=tuple((int(value) for value in pixels_array.shape)),
            )
            reconstructions.append(reconstruction)
        log_profile(
            "granularity_reconstruction_erosion_total",
            erosion_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        log_profile(
            "granularity_reconstruction_dilation_total",
            reconstruction_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        return tuple(reconstructions)


class OpenCVGranularityReconstructionBackendStrategy(
    OpenCVNumpyBackend,
    GranularityReconstructionBackendStrategy,
):
    """Single-thread exact radius-one reconstruction via geodesic OpenCV dilation."""

    def reconstruct_radius_one(
        self,
        seed: np.ndarray,
        mask: np.ndarray,
    ) -> np.ndarray:
        seed_array = np.asarray(seed)
        mask_array = np.asarray(mask)
        if seed_array.ndim != 2 or mask_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        if seed_array.shape != mask_array.shape:
            raise ValueError(
                "Granularity reconstruction seed and mask shapes must match, "
                f"got {seed_array.shape!r} and {mask_array.shape!r}."
            )
        return _granularity_reconstruction_radius_one_opencv(
            np.ascontiguousarray(seed_array),
            np.ascontiguousarray(mask_array),
        )

    def reconstruct_series(
        self,
        pixels: np.ndarray,
        spectrum_length: int,
    ) -> tuple[np.ndarray, ...]:
        pixels_array = np.ascontiguousarray(np.asarray(pixels))
        if pixels_array.ndim != 2:
            raise ValueError("Granularity reconstruction requires 2-D arrays.")
        ero = pixels_array.copy()
        footprint = morphology.disk(1, dtype=np.uint8)
        reconstructions = []
        erosion_seconds = 0.0
        reconstruction_seconds = 0.0
        for index in range(int(spectrum_length)):
            phase_started_at = time.perf_counter()
            ero = granularity_grey_erosion(ero, footprint)
            erosion_seconds += time.perf_counter() - phase_started_at
            phase_started_at = time.perf_counter()
            reconstruction = _granularity_reconstruction_radius_one_opencv(
                np.ascontiguousarray(ero),
                pixels_array,
            )
            reconstruction_seconds += time.perf_counter() - phase_started_at
            log_profile(
                "granularity_reconstruction_iteration",
                time.perf_counter() - phase_started_at,
                function="measure_granularity_objects",
                iteration=index + 1,
                shape=tuple((int(value) for value in pixels_array.shape)),
            )
            reconstructions.append(reconstruction)
        log_profile(
            "granularity_reconstruction_erosion_total",
            erosion_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        log_profile(
            "granularity_reconstruction_dilation_total",
            reconstruction_seconds,
            function="measure_granularity_objects",
            reconstructions=len(reconstructions),
        )
        return tuple(reconstructions)


def granularity_reconstruction_backend(
    backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> GranularityReconstructionBackendStrategy:
    """Return the declared granularity reconstruction backend."""
    return GranularityReconstructionBackendStrategy.for_memory_type(
        MemoryType.NUMPY,
        backend_provider=backend_provider,
    )


def granularity_reconstruction_series(
    pixels: np.ndarray, spectrum_length: int
) -> tuple[np.ndarray, ...]:
    """Compute the erosion/reconstruction images shared across object sets."""
    return granularity_reconstruction_backend().reconstruct_series(
        pixels,
        spectrum_length,
    )


def _granularity_reconstruction_radius_one_opencv(
    seed: np.ndarray,
    mask: np.ndarray,
) -> np.ndarray:
    """Exact geodesic reconstruction by repeated radius-one dilation."""
    footprint = morphology.disk(1, dtype=np.uint8)
    current = np.ascontiguousarray(seed).copy()
    while True:
        next_image = cv2.dilate(
            current,
            footprint,
            borderType=cv2.BORDER_REPLICATE,
        )
        np.minimum(next_image, mask, out=next_image)
        if np.array_equal(next_image, current):
            return next_image
        current = next_image


def granularity_grey_erosion(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
    """Return CP/skimage-equivalent greyscale erosion for granularity footprints."""
    return cv2.erode(
        np.asarray(image),
        np.asarray(footprint, dtype=np.uint8),
        borderType=cv2.BORDER_REPLICATE,
    )
