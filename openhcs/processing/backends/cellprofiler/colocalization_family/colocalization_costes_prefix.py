"""Low-level Numba Costes prefix/Pearson kernels."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from openhcs.processing.backends.cellprofiler.colocalization_family.colocalization_costes_prefix_numba_pearson import (
    _integer_unit_interval_codes_for_scale_numba,
)


@dataclass(frozen=True, slots=True)
class UnitIntervalDenseRankSemantics:
    """Shared dense-code/rank semantics for quantized CellProfiler intensities."""

    values: np.ndarray

    def ranks(
        self,
        *,
        preferred_scale: int | None = None,
        proven_unit_interval_scale: int | None = None,
    ) -> np.ndarray:
        if proven_unit_interval_scale is not None:
            return self.ranks_for_proven_unit_interval(int(proven_unit_interval_scale))
        quantized_ranks = self.ranks_for_integer_unit_interval(
            preferred_scale=preferred_scale,
        )
        if quantized_ranks is not None:
            return quantized_ranks
        return np.ascontiguousarray(
            np.unique(self.values, return_inverse=True)[1],
            dtype=np.int64,
        )

    def ranks_for_proven_unit_interval(self, scale: int) -> np.ndarray:
        """Return dense ranks when metadata proves values are exact code / scale."""
        codes = np.rint(np.asarray(self.values) * int(scale)).astype(
            np.int64, copy=False
        )
        present = np.bincount(codes.ravel(), minlength=int(scale) + 1) > 0
        lookup = np.cumsum(present, dtype=np.int64) - 1
        return np.ascontiguousarray(lookup[codes], dtype=np.int64)

    def ranks_for_integer_unit_interval(
        self,
        *,
        preferred_scale: int | None = None,
    ) -> np.ndarray | None:
        code_result = self.integer_codes(preferred_scale=preferred_scale)
        if code_result is None:
            return None
        codes, scale = code_result
        return self.dense_codes_and_values(codes, scale)[0]

    def integer_codes(
        self,
        *,
        preferred_scale: int | None = None,
    ) -> tuple[np.ndarray, int] | None:
        values_array = np.asarray(self.values)
        if values_array.size == 0 or not (
            np.issubdtype(values_array.dtype, np.integer)
            or np.issubdtype(values_array.dtype, np.floating)
        ):
            return None
        minimum = np.min(values_array)
        maximum = np.max(values_array)
        if not np.isfinite(minimum) or not np.isfinite(maximum):
            return None
        if minimum < 0.0 or maximum > 1.0:
            return None
        scales = (
            (preferred_scale, 65535, 255)
            if preferred_scale is not None
            else (65535, 255)
        )
        for scale in dict.fromkeys(int(candidate) for candidate in scales if candidate):
            valid, codes = _integer_unit_interval_codes_for_scale_numba(
                np.ascontiguousarray(values_array.ravel(), dtype=np.float64),
                scale,
            )
            if valid:
                return codes, scale
        return None

    @staticmethod
    def dense_codes_and_values(
        codes: np.ndarray,
        scale: int,
    ) -> tuple[np.ndarray, np.ndarray]:
        present = np.bincount(codes.ravel()) > 0
        lookup = np.cumsum(present, dtype=np.int64) - 1
        dense = np.ascontiguousarray(lookup[codes], dtype=np.int64)
        values = np.flatnonzero(present).astype(np.float32, copy=False)
        return dense, (values / np.float32(scale)).astype(np.float64, copy=False)
