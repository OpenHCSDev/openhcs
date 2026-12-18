from __future__ import annotations

import time

import numpy as np

from openhcs.processing.backends.cellprofiler.enhancement.illumination_execution import (
    RankMedianSmoothingBackendStrategy,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    NativeNumpyBackend,
    NumbaNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import (
    capture_array_fixture,
    capture_enabled,
)
import skimage.filters

from arraypipe.payload.numba_runtime import njit
from scipy import signal

@njit(cache=True)
def _rank_median_global_minimum_is_majority_everywhere_numba(
    image: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    minimum_value: np.uint16,
) -> bool:
    height, width = image.shape
    for y in range(height):
        total_count = 0
        minimum_count = 0
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            right = radius_x
            if right >= width:
                right = width - 1
            for xx in range(0, right + 1):
                total_count += 1
                if image[yy, xx] == minimum_value:
                    minimum_count += 1
        if minimum_count <= total_count // 2:
            return False
        for x in range(1, width):
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                remove_x = x - 1 - radius_x
                if remove_x >= 0 and remove_x < width:
                    total_count -= 1
                    if image[yy, remove_x] == minimum_value:
                        minimum_count -= 1
                add_x = x + radius_x
                if add_x >= 0 and add_x < width:
                    total_count += 1
                    if image[yy, add_x] == minimum_value:
                        minimum_count += 1
            if minimum_count <= total_count // 2:
                return False
    return True

@njit(cache=True)
def _rank_median_codes_2d_sliding_histogram_numba(
    code_image: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    value_count: int,
) -> np.ndarray:
    height, width = code_image.shape
    output = np.empty((height, width), dtype=np.int32)
    for y in range(height):
        tree = np.zeros(value_count + 1, dtype=np.int64)
        count = 0
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            right = radius_x
            if right >= width:
                right = width - 1
            for xx in range(0, right + 1):
                _fenwick_add_code(tree, int(code_image[yy, xx]), 1)
                count += 1
        if count == 0:
            output[y, 0] = 0
        else:
            output[y, 0] = _fenwick_select_code(tree, count // 2)
        for x in range(1, width):
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                remove_x = x - 1 - radius_x
                if remove_x >= 0 and remove_x < width:
                    _fenwick_add_code(tree, int(code_image[yy, remove_x]), -1)
                    count -= 1
                add_x = x + radius_x
                if add_x >= 0 and add_x < width:
                    _fenwick_add_code(tree, int(code_image[yy, add_x]), 1)
                    count += 1
            if count == 0:
                output[y, x] = 0
            else:
                output[y, x] = _fenwick_select_code(tree, count // 2)
    return output

@njit(cache=True)
def _rank_median_small_codes_2d_sliding_histogram_numba(
    code_image: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    value_count: int,
) -> np.ndarray:
    height, width = code_image.shape
    output = np.empty((height, width), dtype=np.int32)
    for y in range(height):
        histogram = np.zeros(value_count, dtype=np.int32)
        count = 0
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            right = radius_x
            if right >= width:
                right = width - 1
            for xx in range(0, right + 1):
                histogram[int(code_image[yy, xx])] += 1
                count += 1
        output[y, 0] = _rank_median_select_small_code(histogram, count)
        for x in range(1, width):
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                remove_x = x - 1 - radius_x
                if remove_x >= 0 and remove_x < width:
                    remove_code = int(code_image[yy, remove_x])
                    histogram[remove_code] -= 1
                    count -= 1
                add_x = x + radius_x
                if add_x >= 0 and add_x < width:
                    add_code = int(code_image[yy, add_x])
                    histogram[add_code] += 1
                    count += 1
            output[y, x] = _rank_median_select_small_code(histogram, count)
    return output

@njit(cache=True)
def _rank_median_small_codes_minimum_majority_hybrid_numba(
    code_image: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    value_count: int,
) -> np.ndarray:
    height, width = code_image.shape
    output = np.zeros((height, width), dtype=np.int32)
    for y in range(height):
        total_count = 0
        minimum_count = 0
        run_start = -1
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            right = radius_x
            if right >= width:
                right = width - 1
            for xx in range(0, right + 1):
                total_count += 1
                if code_image[yy, xx] == 0:
                    minimum_count += 1
        if minimum_count <= total_count // 2:
            run_start = 0
        for x in range(1, width):
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                remove_x = x - 1 - radius_x
                if remove_x >= 0 and remove_x < width:
                    total_count -= 1
                    if code_image[yy, remove_x] == 0:
                        minimum_count -= 1
                add_x = x + radius_x
                if add_x >= 0 and add_x < width:
                    total_count += 1
                    if code_image[yy, add_x] == 0:
                        minimum_count += 1
            needs_exact = minimum_count <= total_count // 2
            if needs_exact and run_start < 0:
                run_start = x
            elif not needs_exact and run_start >= 0:
                _rank_median_fill_small_code_run(
                    code_image,
                    output,
                    row_offsets_y,
                    row_radii_x,
                    value_count,
                    y,
                    run_start,
                    x - 1,
                )
                run_start = -1
        if run_start >= 0:
            _rank_median_fill_small_code_run(
                code_image,
                output,
                row_offsets_y,
                row_radii_x,
                value_count,
                y,
                run_start,
                width - 1,
            )
    return output

def _rank_median_fft_zero_mask_candidate(
    code_image: np.ndarray,
    footprint: np.ndarray,
) -> bool:
    """Return whether FFT zero-majority counting is likely to beat sliding counts."""
    return bool(code_image.size >= 262_144 and np.asarray(footprint).sum() >= 4096)

def _rank_median_zero_exact_mask_fft(
    code_image: np.ndarray,
    footprint: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
) -> np.ndarray:
    """Return pixels whose local rank median is not provably the minimum code."""

    zero_image = (np.asarray(code_image) == 0).astype(np.float32, copy=False)
    footprint_float = np.asarray(footprint, dtype=np.float32)
    zero_counts = np.rint(
        signal.fftconvolve(zero_image, footprint_float, mode="same")
    ).astype(np.int32, copy=False)
    total_counts = np.rint(
        signal.fftconvolve(
            np.ones(code_image.shape, dtype=np.float32),
            footprint_float,
            mode="same",
        )
    ).astype(np.int32, copy=False)
    exact_mask = zero_counts <= (total_counts // 2)
    uncertain_mask = np.abs(zero_counts - (total_counts // 2)) <= 2
    if np.any(uncertain_mask):
        _rank_median_correct_zero_exact_mask_numba(
            np.ascontiguousarray(code_image),
            exact_mask,
            np.ascontiguousarray(uncertain_mask),
            row_offsets_y,
            row_radii_x,
        )
    return np.ascontiguousarray(exact_mask)

@njit(cache=True)
def _rank_median_correct_zero_exact_mask_numba(
    code_image: np.ndarray,
    exact_mask: np.ndarray,
    uncertain_mask: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
) -> None:
    height, width = code_image.shape
    for y in range(height):
        for x in range(width):
            if not uncertain_mask[y, x]:
                continue
            total_count = 0
            minimum_count = 0
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                left = x - radius_x
                if left < 0:
                    left = 0
                right = x + radius_x
                if right >= width:
                    right = width - 1
                for xx in range(left, right + 1):
                    total_count += 1
                    if code_image[yy, xx] == 0:
                        minimum_count += 1
            exact_mask[y, x] = minimum_count <= total_count // 2

@njit(cache=True)
def _rank_median_small_codes_exact_mask_runs_numba(
    code_image: np.ndarray,
    exact_mask: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    value_count: int,
) -> np.ndarray:
    height, width = code_image.shape
    output = np.zeros((height, width), dtype=np.int32)
    for y in range(height):
        run_start = -1
        for x in range(width):
            needs_exact = exact_mask[y, x]
            if needs_exact and run_start < 0:
                run_start = x
            elif not needs_exact and run_start >= 0:
                _rank_median_fill_small_code_run(
                    code_image,
                    output,
                    row_offsets_y,
                    row_radii_x,
                    value_count,
                    y,
                    run_start,
                    x - 1,
                )
                run_start = -1
        if run_start >= 0:
            _rank_median_fill_small_code_run(
                code_image,
                output,
                row_offsets_y,
                row_radii_x,
                value_count,
                y,
                run_start,
                width - 1,
            )
    return output

@njit(cache=True)
def _rank_median_fill_small_code_run(
    code_image: np.ndarray,
    output: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
    value_count: int,
    y: int,
    start_x: int,
    end_x: int,
) -> None:
    height, width = code_image.shape
    histogram = np.zeros(value_count, dtype=np.int32)
    count = 0
    for row_index in range(row_offsets_y.shape[0]):
        yy = y + row_offsets_y[row_index]
        if yy < 0 or yy >= height:
            continue
        radius_x = row_radii_x[row_index]
        left = start_x - radius_x
        if left < 0:
            left = 0
        right = start_x + radius_x
        if right >= width:
            right = width - 1
        for xx in range(left, right + 1):
            histogram[int(code_image[yy, xx])] += 1
            count += 1
    output[y, start_x] = _rank_median_select_small_code(histogram, count)
    for x in range(start_x + 1, end_x + 1):
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            remove_x = x - 1 - radius_x
            if remove_x >= 0 and remove_x < width:
                histogram[int(code_image[yy, remove_x])] -= 1
                count -= 1
            add_x = x + radius_x
            if add_x >= 0 and add_x < width:
                histogram[int(code_image[yy, add_x])] += 1
                count += 1
        output[y, x] = _rank_median_select_small_code(histogram, count)

@njit(cache=True)
def _rank_median_select_small_code(histogram: np.ndarray, count: int) -> int:
    target = count // 2 + 1
    cumulative = 0
    for code in range(histogram.shape[0]):
        cumulative += histogram[code]
        if cumulative >= target:
            return code
    return max(0, histogram.shape[0] - 1)

@njit(cache=True)
def _fenwick_add_code(tree: np.ndarray, code: int, delta: int) -> None:
    index = code + 1
    while index < tree.shape[0]:
        tree[index] += delta
        index += index & -index

@njit(cache=True)
def _fenwick_select_code(tree: np.ndarray, kth: int) -> int:
    return _fenwick_select_index(tree, kth, _highest_fenwick_bit(tree))

@njit(cache=True)
def _highest_fenwick_bit(tree: np.ndarray) -> int:
    bit = 1
    while bit < tree.shape[0]:
        bit <<= 1
    return bit >> 1

@njit(cache=True)
def _fenwick_select_index(tree: np.ndarray, kth: int, initial_bit: int) -> int:
    index = 0
    bit = initial_bit
    target = kth + 1
    while bit != 0:
        next_index = index + bit
        if next_index < tree.shape[0] and tree[next_index] < target:
            index = next_index
            target -= tree[next_index]
        bit >>= 1
    return index

@njit(cache=True)
def _rank_median_uint16_2d_sliding_histogram_numba(
    image: np.ndarray,
    mask: np.ndarray,
    row_offsets_y: np.ndarray,
    row_radii_x: np.ndarray,
) -> np.ndarray:
    height, width = image.shape
    output = np.empty((height, width), dtype=np.uint16)
    histogram_size = 65536
    for y in range(height):
        tree = np.zeros(histogram_size + 1, dtype=np.int64)
        count = 0
        for row_index in range(row_offsets_y.shape[0]):
            yy = y + row_offsets_y[row_index]
            if yy < 0 or yy >= height:
                continue
            radius_x = row_radii_x[row_index]
            right = radius_x
            if right >= width:
                right = width - 1
            for xx in range(0, right + 1):
                value = image[yy, xx] if mask[yy, xx] else np.uint16(0)
                _fenwick_add_uint16(tree, value, 1)
                count += 1
        if count == 0:
            output[y, 0] = np.uint16(0)
        else:
            output[y, 0] = _fenwick_select_uint16(tree, count // 2)
        for x in range(1, width):
            for row_index in range(row_offsets_y.shape[0]):
                yy = y + row_offsets_y[row_index]
                if yy < 0 or yy >= height:
                    continue
                radius_x = row_radii_x[row_index]
                remove_x = x - 1 - radius_x
                if remove_x >= 0 and remove_x < width:
                    value = image[yy, remove_x] if mask[yy, remove_x] else np.uint16(0)
                    _fenwick_add_uint16(tree, value, -1)
                    count -= 1
                add_x = x + radius_x
                if add_x >= 0 and add_x < width:
                    value = image[yy, add_x] if mask[yy, add_x] else np.uint16(0)
                    _fenwick_add_uint16(tree, value, 1)
                    count += 1
            if count == 0:
                output[y, x] = np.uint16(0)
            else:
                output[y, x] = _fenwick_select_uint16(tree, count // 2)
    return output

@njit(cache=True)
def _fenwick_add_uint16(tree: np.ndarray, value: np.uint16, delta: int) -> None:
    index = int(value) + 1
    while index < tree.shape[0]:
        tree[index] += delta
        index += index & -index

@njit(cache=True)
def _fenwick_select_uint16(tree: np.ndarray, kth: int) -> np.uint16:
    return np.uint16(_fenwick_select_index(tree, kth, 32768))



class NumbaNumpyRankMedianSmoothingBackendStrategy(
    NumbaNumpyBackend,
    RankMedianSmoothingBackendStrategy,
):
    """NumPy-memory rank median matching skimage rank median border semantics."""

    def prepare_backend(self) -> None:
        """Compile rank-median numba kernels during compiler preparation."""
        footprint = np.ones((3, 3), dtype=np.bool_)
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        scaled = np.arange(16, dtype=np.uint16).reshape((4, 4))
        code_image = np.arange(16, dtype=np.int32).reshape((4, 4))
        mask = np.ones(scaled.shape, dtype=np.bool_)
        _rank_median_global_minimum_is_majority_everywhere_numba(
            scaled, row_offsets_y, row_radii_x, np.uint16(0)
        )
        _rank_median_codes_2d_sliding_histogram_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        _rank_median_uint16_2d_sliding_histogram_numba(
            scaled, mask, row_offsets_y, row_radii_x
        )

    def _validate_plane_image(self, image: np.ndarray) -> None:
        if image.ndim != 2:
            raise NotImplementedError(
                f"Rank-median illumination smoothing currently supports 2-D NumPy planes, got shape {image.shape!r}."
            )

    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        minimum_value = np.min(effective_scaled)

        def log_phase(started: float, event_name: str, **fields: object) -> None:
            runtime_profiler.log(
                event_name, time.perf_counter() - started, radius=radius, **fields
            )

        started_at = time.perf_counter()
        if np.all(effective_scaled == minimum_value):
            log_phase(started_at, "rank_median_constant_minimum")
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        log_phase(started_at, "rank_median_constant_minimum")
        started_at = time.perf_counter()
        if _rank_median_global_minimum_is_majority_everywhere_numba(
            np.ascontiguousarray(effective_scaled),
            row_offsets_y,
            row_radii_x,
            minimum_value,
        ):
            log_phase(started_at, "rank_median_minimum_majority", result=True)
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        log_phase(started_at, "rank_median_minimum_majority", result=False)
        started_at = time.perf_counter()
        values, inverse = np.unique(effective_scaled, return_inverse=True)
        log_phase(started_at, "rank_median_unique_codes", value_count=int(values.size))
        started_at = time.perf_counter()
        code_image = inverse.reshape(effective_scaled.shape).astype(np.int32, copy=False)
        result_codes = _rank_median_codes_2d_sliding_histogram_numba(
            np.ascontiguousarray(code_image),
            row_offsets_y,
            row_radii_x,
            int(values.size),
        )
        log_phase(started_at, "rank_median_numba_codes", value_count=int(values.size))
        result = values[result_codes]
        return result.astype(np.float32) / 65535.0


class NativeNumpyRankMedianSmoothingBackendStrategy(NativeNumpyBackend, RankMedianSmoothingBackendStrategy):
    """Compact-domain skimage rank-median backend for NumPy planes."""

    is_default_backend = True

    def prepare_backend(self) -> None:
        """Compile exact compact-domain rank-median kernels during preparation."""
        code_image = np.arange(16, dtype=np.uint8).reshape((4, 4))
        footprint = np.ones((3, 3), dtype=np.bool_)
        row_offsets_y, row_radii_x = self.disk_rows(footprint)
        _rank_median_small_codes_2d_sliding_histogram_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        _rank_median_small_codes_minimum_majority_hybrid_numba(
            code_image, row_offsets_y, row_radii_x, int(code_image.size)
        )
        exact_mask = _rank_median_zero_exact_mask_fft(
            code_image, footprint, row_offsets_y, row_radii_x
        )
        _rank_median_small_codes_exact_mask_runs_numba(
            code_image, exact_mask, row_offsets_y, row_radii_x, int(code_image.size)
        )

    def _smooth_effective_scaled(
        self,
        effective_scaled: np.ndarray,
        footprint: np.ndarray,
        *,
        radius: int,
    ) -> np.ndarray:
        del radius
        return self._smooth_compact_rank_median(effective_scaled, footprint)

    @staticmethod
    def _smooth_compact_rank_median(
        scaled: np.ndarray, footprint: np.ndarray
    ) -> np.ndarray:
        effective_scaled = np.asarray(scaled, dtype=np.uint16)
        if capture_enabled():
            capture_array_fixture(
                "rank_median_compact_domain",
                scaled=effective_scaled,
                footprint=np.asarray(footprint, dtype=np.bool_),
            )
        values, inverse, counts = np.unique(
            effective_scaled, return_inverse=True, return_counts=True
        )
        profile_started_at = time.perf_counter()
        if values.size == 1:
            runtime_profiler.log(
                "rank_median_compact_domain",
                time.perf_counter() - profile_started_at,
                value_count=int(values.size),
                branch="constant",
                minimum_count=int(counts[0]),
                pixel_count=int(effective_scaled.size),
            )
            return (
                np.full(effective_scaled.shape, values[0], dtype=np.float32) / 65535.0
            )
        code_dtype = (
            np.uint8 if values.size <= np.iinfo(np.uint8).max + 1 else np.uint16
        )
        code_image = inverse.reshape(effective_scaled.shape).astype(code_dtype)
        if code_dtype == np.uint8:
            row_offsets_y, row_radii_x = RankMedianSmoothingBackendStrategy.disk_rows(
                footprint
            )
            contiguous_codes = np.ascontiguousarray(code_image)
            if counts[0] > effective_scaled.size // 2:
                use_fft_zero_mask = _rank_median_fft_zero_mask_candidate(
                    contiguous_codes, footprint
                )
                if use_fft_zero_mask:
                    exact_mask = _rank_median_zero_exact_mask_fft(
                        contiguous_codes,
                        np.asarray(footprint, dtype=np.bool_),
                        row_offsets_y,
                        row_radii_x,
                    )
                    result_codes = _rank_median_small_codes_exact_mask_runs_numba(
                        contiguous_codes,
                        exact_mask,
                        row_offsets_y,
                        row_radii_x,
                        int(values.size),
                    )
                else:
                    result_codes = (
                        _rank_median_small_codes_minimum_majority_hybrid_numba(
                            contiguous_codes,
                            row_offsets_y,
                            row_radii_x,
                            int(values.size),
                        )
                    )
                runtime_profiler.log(
                    "rank_median_compact_domain",
                    time.perf_counter() - profile_started_at,
                    value_count=int(values.size),
                    branch=(
                        "minimum_majority_fft_runs"
                        if use_fft_zero_mask
                        else "minimum_majority_hybrid"
                    ),
                    minimum_count=int(counts[0]),
                    pixel_count=int(effective_scaled.size),
                )
            else:
                result_codes = _rank_median_small_codes_2d_sliding_histogram_numba(
                    contiguous_codes,
                    row_offsets_y,
                    row_radii_x,
                    int(values.size),
                )
                runtime_profiler.log(
                    "rank_median_compact_domain",
                    time.perf_counter() - profile_started_at,
                    value_count=int(values.size),
                    branch="small_sliding_histogram",
                    minimum_count=int(counts[0]),
                    pixel_count=int(effective_scaled.size),
                )
            return values[result_codes].astype(np.float32) / 65535.0

        result_codes = skimage.filters.median(code_image, footprint, behavior="rank")
        runtime_profiler.log(
            "rank_median_compact_domain",
            time.perf_counter() - profile_started_at,
            value_count=int(values.size),
            branch="skimage_rank",
            minimum_count=int(counts[0]),
            pixel_count=int(effective_scaled.size),
        )
        return values[result_codes].astype(np.float32) / 65535.0
