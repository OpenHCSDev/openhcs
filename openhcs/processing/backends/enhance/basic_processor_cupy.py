"""BaSiC (Background and Shading Correction) Implementation using CuPy."""
from __future__ import annotations

import logging

from arraypipe.memory import cupy as cupy_func
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.enhance.basic_low_rank_cupy import (
    _cpu_fallback_flatfield_correction,
    _cupy_oom_errors,
    _free_cupy_memory_pools,
    _gpu_flatfield_correction,
    _validate_cupy_array,
)
from openhcs.processing.backends.enhance.flatfield import FlatfieldCorrectionMode

cp = optional_import_placeholder("cupy")
logger = logging.getLogger(__name__)


@cupy_func
def basic_flatfield_correction_cupy(
    image: cp.ndarray,
    *,
    max_iters: int = 50,
    lambda_sparse: float = 0.01,
    lambda_lowrank: float = 0.1,
    rank: int = 3,
    tol: float = 1e-4,
    correction_mode: FlatfieldCorrectionMode = FlatfieldCorrectionMode.DIVIDE,
    normalize_output: bool = True,
    verbose: bool = False,
    max_memory_gb: float = 1.0,
) -> cp.ndarray:
    """Perform BaSiC-style illumination correction on a 3D image stack using CuPy.

    Memory-optimized version that automatically uses chunked SVD and CPU
    fallback for large images to prevent CUDA out-of-memory errors.
    """
    _validate_cupy_array(image)
    if image.ndim != 3:
        raise ValueError(f"Input must be a 3D array, got {image.ndim}D")

    z, y, x = image.shape
    image_size_gb = image.nbytes / (1024**3)
    estimated_peak_memory = image_size_gb * 4

    try:
        return _gpu_flatfield_correction(
            image,
            max_iters,
            lambda_sparse,
            lambda_lowrank,
            rank,
            tol,
            correction_mode,
            normalize_output,
            verbose,
            max_memory_gb,
            image_size_gb,
            estimated_peak_memory,
            z,
            y,
            x,
        )
    except _cupy_oom_errors() as oom_error:
        logger.warning("GPU OOM during BaSiC correction (%dx%dx%d): %s", z, y, x, oom_error)
        _free_cupy_memory_pools(collect_gc=True, log_free=True)
        return _cpu_fallback_flatfield_correction(
            image,
            max_iters,
            lambda_sparse,
            lambda_lowrank,
            rank,
            tol,
            correction_mode,
            normalize_output,
            verbose,
        )
