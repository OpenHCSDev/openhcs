from __future__ import annotations

import logging
import time
from abc import abstractmethod

import cv2
import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.constants.constants import MemoryType
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.util.numba_runtime import NUMBA_FLOAT_DTYPES, njit
from openhcs.processing.backends.cellprofiler._granularity_native import reconstruct_f32 as _reconstruct_f32
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendStrategyMixin,
    CppBackendProvider,
    NativeNumpyBackend,
    NumbaNumpyBackend,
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
        from skimage import morphology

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
        from skimage import morphology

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
        from skimage import morphology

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
    GranularityReconstructionBackendStrategy
):
    """Exact single-thread reconstruction backed by the C++ extension."""

    memory_type = MemoryType.NUMPY
    backend_provider = CppBackendProvider
    is_default_backend = True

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
        from skimage import morphology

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
        from skimage import morphology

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


@njit(cache=True)
def _granularity_reconstruction_radius_one_numba(
    seed: np.ndarray,
    mask: np.ndarray,
) -> np.ndarray:
    """Exact 4-connected grayscale reconstruction-by-dilation."""
    queue_rows = np.empty(seed.size, dtype=np.int64)
    queue_cols = np.empty(seed.size, dtype=np.int64)
    queued = np.empty(seed.shape, dtype=np.bool_)
    return _granularity_reconstruction_radius_one_numba_with_queue(
        seed,
        mask,
        queue_rows,
        queue_cols,
        queued,
    )


def _granularity_reconstruction_radius_one_opencv(
    seed: np.ndarray,
    mask: np.ndarray,
) -> np.ndarray:
    """Exact geodesic reconstruction by repeated radius-one dilation."""
    from skimage import morphology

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


@njit(cache=True)
def _granularity_reconstruction_radius_one_numba_with_queue(
    seed: np.ndarray,
    mask: np.ndarray,
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
) -> np.ndarray:
    """Exact 4-connected grayscale reconstruction-by-dilation using caller scratch."""
    height, width = seed.shape
    output = seed.copy()
    queued.fill(False)

    head = 0
    tail = 0
    queue_count = 0
    queue_capacity = queue_rows.size

    for row in range(height):
        for column in range(width):
            value = output[row, column]
            if row > 0 and output[row - 1, column] > value:
                value = output[row - 1, column]
            if column > 0 and output[row, column - 1] > value:
                value = output[row, column - 1]
            mask_value = mask[row, column]
            if value > mask_value:
                value = mask_value
            output[row, column] = value

    for row in range(height - 1, -1, -1):
        for column in range(width - 1, -1, -1):
            value = output[row, column]
            if row + 1 < height and output[row + 1, column] > value:
                value = output[row + 1, column]
            if column + 1 < width and output[row, column + 1] > value:
                value = output[row, column + 1]
            mask_value = mask[row, column]
            if value > mask_value:
                value = mask_value
            output[row, column] = value

            if _granularity_reconstruction_can_raise_any_neighbor(
                output,
                mask,
                value,
                row,
                column,
            ):
                tail, queue_count = _granularity_reconstruction_enqueue(
                    queue_rows,
                    queue_cols,
                    queued,
                    row,
                    column,
                    tail,
                    queue_count,
                    queue_capacity,
                )

    while queue_count > 0:
        row = queue_rows[head]
        column = queue_cols[head]
        queued[row, column] = False
        head += 1
        if head == queue_capacity:
            head = 0
        queue_count -= 1

        value = output[row, column]
        if row > 0:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row - 1,
                column,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if row + 1 < height:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row + 1,
                column,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if column > 0:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row,
                column - 1,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
        if column + 1 < width:
            tail, queue_count = _granularity_reconstruction_update_neighbor(
                output,
                mask,
                row,
                column + 1,
                value,
                queue_rows,
                queue_cols,
                queued,
                tail,
                queue_count,
                queue_capacity,
            )
    return output


@njit(cache=True)
def _granularity_reconstruction_can_raise_any_neighbor(
    output: np.ndarray,
    mask: np.ndarray,
    value: float,
    row: int,
    column: int,
) -> bool:
    height, width = output.shape
    if (
        row > 0
        and output[row - 1, column] < value
        and output[row - 1, column] < mask[row - 1, column]
    ):
        return True
    if (
        row + 1 < height
        and output[row + 1, column] < value
        and output[row + 1, column] < mask[row + 1, column]
    ):
        return True
    if (
        column > 0
        and output[row, column - 1] < value
        and output[row, column - 1] < mask[row, column - 1]
    ):
        return True
    return (
        column + 1 < width
        and output[row, column + 1] < value
        and output[row, column + 1] < mask[row, column + 1]
    )


@njit(cache=True)
def _granularity_reconstruction_update_neighbor(
    output: np.ndarray,
    mask: np.ndarray,
    row: int,
    column: int,
    source_value: float,
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
    tail: int,
    queue_count: int,
    queue_capacity: int,
) -> tuple[int, int]:
    candidate = source_value
    mask_value = mask[row, column]
    if candidate > mask_value:
        candidate = mask_value
    if candidate <= output[row, column]:
        return tail, queue_count
    output[row, column] = candidate
    return _granularity_reconstruction_enqueue(
        queue_rows,
        queue_cols,
        queued,
        row,
        column,
        tail,
        queue_count,
        queue_capacity,
    )


@njit(cache=True)
def _granularity_reconstruction_enqueue(
    queue_rows: np.ndarray,
    queue_cols: np.ndarray,
    queued: np.ndarray,
    row: int,
    column: int,
    tail: int,
    queue_count: int,
    queue_capacity: int,
) -> tuple[int, int]:
    if queued[row, column]:
        return tail, queue_count
    queued[row, column] = True
    queue_rows[tail] = row
    queue_cols[tail] = column
    tail += 1
    if tail == queue_capacity:
        tail = 0
    queue_count += 1
    return tail, queue_count


def granularity_grey_erosion(image: np.ndarray, footprint: np.ndarray) -> np.ndarray:
    """Return CP/skimage-equivalent greyscale erosion for granularity footprints."""
    return cv2.erode(
        np.asarray(image),
        np.asarray(footprint, dtype=np.uint8),
        borderType=cv2.BORDER_REPLICATE,
    )
