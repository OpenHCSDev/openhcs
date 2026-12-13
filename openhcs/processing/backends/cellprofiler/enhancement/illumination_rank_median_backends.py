from __future__ import annotations

import time
from dataclasses import dataclass

import numpy as np

from openhcs.processing.backends.cellprofiler.enhancement.illumination_execution import (
    RankMedianSmoothingBackendStrategy,
    runtime_profiler,
)
from openhcs.processing.backends.cellprofiler.enhancement.illumination_rank_median_numba import (
    _rank_median_codes_2d_sliding_histogram_numba,
    _rank_median_fft_zero_mask_candidate,
    _rank_median_global_minimum_is_majority_everywhere_numba,
    _rank_median_small_codes_2d_sliding_histogram_numba,
    _rank_median_small_codes_exact_mask_runs_numba,
    _rank_median_small_codes_minimum_majority_hybrid_numba,
    _rank_median_uint16_2d_sliding_histogram_numba,
    _rank_median_zero_exact_mask_fft,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    NativeNumpyBackend,
    NumbaNumpyBackend,
)
from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import (
    capture_array_fixture,
    capture_enabled,
)


@dataclass(frozen=True, slots=True)
class RankMedianProfilerPhase:
    """Single authority for rank-median profiler event construction."""

    radius: int
    started_at: float

    @classmethod
    def start(cls, radius: int) -> RankMedianProfilerPhase:
        return cls(radius=radius, started_at=time.perf_counter())

    def log(self, event_name: str, **fields: object) -> None:
        runtime_profiler.log(
            event_name,
            time.perf_counter() - self.started_at,
            radius=self.radius,
            **fields,
        )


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
        phase = RankMedianProfilerPhase.start(radius)
        if np.all(effective_scaled == minimum_value):
            phase.log("rank_median_constant_minimum")
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        phase.log("rank_median_constant_minimum")
        phase = RankMedianProfilerPhase.start(radius)
        if _rank_median_global_minimum_is_majority_everywhere_numba(
            np.ascontiguousarray(effective_scaled),
            row_offsets_y,
            row_radii_x,
            minimum_value,
        ):
            phase.log("rank_median_minimum_majority", result=True)
            return np.full(effective_scaled.shape, minimum_value, dtype=np.float32) / 65535.0
        phase.log("rank_median_minimum_majority", result=False)
        phase = RankMedianProfilerPhase.start(radius)
        values, inverse = np.unique(effective_scaled, return_inverse=True)
        phase.log("rank_median_unique_codes", value_count=int(values.size))
        phase = RankMedianProfilerPhase.start(radius)
        code_image = inverse.reshape(effective_scaled.shape).astype(np.int32, copy=False)
        result_codes = _rank_median_codes_2d_sliding_histogram_numba(
            np.ascontiguousarray(code_image),
            row_offsets_y,
            row_radii_x,
            int(values.size),
        )
        phase.log("rank_median_numba_codes", value_count=int(values.size))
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
        import skimage.filters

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
