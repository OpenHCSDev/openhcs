"""BaSiC (Background and Shading Correction) Implementation using CuPy."""
from __future__ import annotations

from openhcs.processing.backends.processors.image_stack_operations import BackendArray

import logging

from arraypipe.memory import cupy as cupy_func
from arraypipe.util.import_utils import optional_import_placeholder

import gc
import numpy as np
from scipy import linalg
from openhcs.processing.backends.enhance.flatfield import (
    FlatfieldCorrectionMode,
    run_low_rank_flatfield_correction,
)
from arraypipe.memory import numpy as numpy_func


def _validate_numpy_array(array: np.ndarray | BackendArray, name: str = "input") -> None:
    """Validate that the input is a NumPy array."""
    if not isinstance(array, np.ndarray):
        raise TypeError(
            f"{name} must be a NumPy array, got {type(array)}. "
            "No automatic conversion is performed to maintain explicit contracts. "
            "For GPU arrays, use the CuPy implementation with DLPack support."
        )

def _numpy_low_rank_approximation(matrix: np.ndarray, rank: int = 3) -> np.ndarray:
    """Compute a low-rank approximation of a matrix using truncated SVD."""
    u_mat, singular_values, vh_mat = linalg.svd(matrix, full_matrices=False)
    singular_values[rank:] = 0
    return (u_mat * singular_values) @ vh_mat

@numpy_func
def basic_flatfield_correction_numpy(
    image: np.ndarray,
    *,
    max_iters: int = 50,
    lambda_sparse: float = 0.01,
    lambda_lowrank: float = 0.1,
    rank: int = 3,
    tol: float = 1e-4,
    correction_mode: FlatfieldCorrectionMode = FlatfieldCorrectionMode.DIVIDE,
    normalize_output: bool = True,
    verbose: bool = False,
) -> np.ndarray:
    """Correct a shared illumination field with low-rank and sparse decomposition.

    This BaSiC-style implementation uses the leading array axis as observations
    for a low-rank background/shading estimate; that axis is not assumed to be
    physical Z. Sparse residuals model foreground structures.

    Args:
        max_iters: Maximum alternating-minimization iterations.
        lambda_sparse: Regularization strength for the foreground residual.
        lambda_lowrank: Regularization strength for the illumination component.
        rank: Maximum rank of the illumination estimate.
        tol: Relative residual threshold used to stop iteration.
        correction_mode: ``"divide"`` for multiplicative shading or
            ``"subtract"`` for additive background.
        normalize_output: Recenter the corrected result using the mean inferred
            field before conversion to the input dtype.
        verbose: Log convergence progress.

    Returns:
        Corrected 3D NumPy array with the input shape and dtype.
    """
    _validate_numpy_array(image)
    return run_low_rank_flatfield_correction(
        image,
        xp=np,
        low_rank_fn=_numpy_low_rank_approximation,
        max_iters=max_iters,
        lambda_sparse=lambda_sparse,
        lambda_lowrank=lambda_lowrank,
        rank=rank,
        tol=tol,
        correction_mode=correction_mode,
        normalize_output=normalize_output,
        verbose=verbose,
    )

cp = optional_import_placeholder("cupy")

logger = logging.getLogger(__name__)

def _cupy_oom_errors() -> tuple[type[BaseException], ...]:
    """Return CuPy memory/solver exception types for OOM fallback handling."""
    return (
        cp.cuda.memory.OutOfMemoryError,
        cp.cuda.runtime.CUDARuntimeError,
        cp.cuda.cusolver.CUSOLVERError,
        cp.cuda.cublas.CUBLASError,
    )

def _free_cupy_memory_pools(*, collect_gc: bool = False, log_free: bool = False) -> None:
    """Release cached CuPy memory pools and synchronize device allocations."""
    try:
        cp.get_default_memory_pool().free_all_blocks()
        cp.get_default_pinned_memory_pool().free_all_blocks()
        cp.cuda.runtime.deviceSynchronize()
        if collect_gc:
            gc.collect()
        if log_free:
            free_after_cleanup, total = cp.cuda.runtime.memGetInfo()
            logger.info(
                "CPU fallback cleanup: %.2fGB free of %.2fGB total",
                free_after_cleanup / 1e9,
                total / 1e9,
            )
    except Exception as cleanup_error:
        logger.warning("GPU cleanup warning: %s", cleanup_error)

def _validate_cupy_array(array: np.ndarray | BackendArray, name: str = "input") -> None:
    """Validate that the input is a CuPy array supporting DLPack."""
    if not isinstance(array, cp.ndarray):
        raise TypeError(
            f"{name} must be a CuPy array, got {type(array)}. "
            "No automatic conversion is performed to maintain explicit contracts. "
            "Use DLPack for zero-copy GPU-to-GPU transfers."
        )
    if not hasattr(array, "__dlpack__"):
        raise ValueError(
            f"{name} does not support DLPack protocol. "
            "DLPack is required for GPU memory conversions."
        )

def _cupy_low_rank_approximation(
    matrix: cp.ndarray, rank: int = 3, max_memory_gb: float = 1.0
) -> cp.ndarray:
    """Compute a low-rank approximation of a CuPy matrix with chunked SVD fallback."""
    svd_memory_estimate = (matrix.nbytes / (1024**3)) * 3
    if svd_memory_estimate > max_memory_gb:
        logger.info(
            "Matrix too large (%.2fGB > %.2fGB), using chunked SVD",
            svd_memory_estimate,
            max_memory_gb,
        )
        return _chunked_low_rank_approximation(matrix, rank, max_memory_gb)

    try:
        u_mat, singular_values, vh_mat = cp.linalg.svd(matrix, full_matrices=False)
        singular_values[rank:] = 0
        return (u_mat * singular_values) @ vh_mat
    except _cupy_oom_errors():
        logger.warning("Standard GPU SVD failed, falling back to chunked processing")
        return _chunked_low_rank_approximation(matrix, rank, max_memory_gb)

def _chunked_low_rank_approximation(
    matrix: cp.ndarray, rank: int, max_memory_gb: float
) -> cp.ndarray:
    """Compute low-rank approximation using adaptive dynamic column chunking."""
    num_slices, num_pixels = matrix.shape
    try:
        free_memory, _total_memory = cp.cuda.runtime.memGetInfo()
        available_gb = free_memory / (1024**3)
    except Exception:
        available_gb = max_memory_gb * 0.5

    usable_memory_gb = min(available_gb * 0.1, max_memory_gb)
    max_elements_per_chunk = int(
        (usable_memory_gb * 1024**3) / (matrix.dtype.itemsize * 8)
    )
    initial_chunk_size = min(num_pixels, max_elements_per_chunk // num_slices)
    min_chunk_size = 100
    max_chunk_size = num_pixels // 4
    current_chunk_size = max(min_chunk_size, min(initial_chunk_size, max_chunk_size))

    success_count = 0
    low_rank_chunks = []
    current_pos = 0
    oom_errors = _cupy_oom_errors()

    while current_pos < num_pixels:
        end_pos = min(current_pos + current_chunk_size, num_pixels)
        chunk = matrix[:, current_pos:end_pos]
        try:
            u_mat, singular_values, vh_mat = cp.linalg.svd(chunk, full_matrices=False)
            s_truncated = singular_values.copy()
            s_truncated[rank:] = 0
            low_rank_chunks.append((u_mat * s_truncated) @ vh_mat)
            current_pos = end_pos
            success_count += 1
            if success_count >= 3:
                current_chunk_size = min(int(current_chunk_size * 1.5), max_chunk_size)
                success_count = 0
        except oom_errors:
            old_size = current_chunk_size
            current_chunk_size = max(int(current_chunk_size * 0.5), min_chunk_size)
            success_count = 0
            if current_chunk_size < old_size:
                continue
            try:
                chunk_cpu = chunk.get()
                u_cpu, s_cpu, vh_cpu = np.linalg.svd(chunk_cpu, full_matrices=False)
                s_cpu[rank:] = 0
                low_rank_chunks.append(cp.asarray((u_cpu * s_cpu) @ vh_cpu))
            except Exception as cpu_error:
                logger.error("Adaptive chunking CPU fallback failed: %s", cpu_error)
                low_rank_chunks.append(chunk.copy())
            current_pos = end_pos

    return cp.concatenate(low_rank_chunks, axis=1)

def _gpu_flatfield_correction(
    image: cp.ndarray,
    max_iters: int,
    lambda_sparse: float,
    lambda_lowrank: float,
    rank: int,
    tol: float,
    correction_mode: FlatfieldCorrectionMode,
    normalize_output: bool,
    verbose: bool,
    max_memory_gb: float,
    image_size_gb: float,
    estimated_peak_memory: float,
    z: int,
    y: int,
    x: int,
) -> cp.ndarray:
    """GPU-based flatfield correction implementation."""
    if estimated_peak_memory > max_memory_gb * 2:
        logger.warning(
            "Large image detected: %dx%dx%d (%.2fGB). Estimated peak memory: %.2fGB.",
            z,
            y,
            x,
            image_size_gb,
            estimated_peak_memory,
        )
    try:
        return run_low_rank_flatfield_correction(
            image,
            xp=cp,
            low_rank_fn=lambda matrix, target_rank: _cupy_low_rank_approximation(
                matrix, rank=target_rank, max_memory_gb=max_memory_gb
            ),
            max_iters=max_iters,
            lambda_sparse=lambda_sparse,
            lambda_lowrank=lambda_lowrank,
            rank=rank,
            tol=tol,
            correction_mode=correction_mode,
            normalize_output=normalize_output,
            verbose=verbose,
            max_stagnation=5,
        )
    except _cupy_oom_errors():
        gc.collect()
        raise

def _cpu_fallback_flatfield_correction(
    image: cp.ndarray,
    max_iters: int,
    lambda_sparse: float,
    lambda_lowrank: float,
    rank: int,
    tol: float,
    correction_mode: FlatfieldCorrectionMode,
    normalize_output: bool,
    verbose: bool,
) -> cp.ndarray:
    """CPU fallback for flatfield correction when GPU runs out of memory."""
    try:
        _free_cupy_memory_pools()
        z, y, _x = image.shape
        image_cpu_slices = []
        for i in range(z):
            try:
                image_cpu_slices.append(image[i].get())
                if i % 10 == 0:
                    cp.get_default_memory_pool().free_all_blocks()
            except cp.cuda.memory.OutOfMemoryError:
                chunk_size = max(1, y // 4)
                slice_chunks = []
                for start_y in range(0, y, chunk_size):
                    slice_chunks.append(image[i, start_y : min(start_y + chunk_size, y)].get())
                    cp.get_default_memory_pool().free_all_blocks()
                image_cpu_slices.append(np.concatenate(slice_chunks, axis=0))

        image_cpu = np.stack(image_cpu_slices, axis=0)
        corrected_cpu = basic_flatfield_correction_numpy(
            image_cpu,
            max_iters=max_iters,
            lambda_sparse=lambda_sparse,
            lambda_lowrank=lambda_lowrank,
            rank=rank,
            tol=tol,
            correction_mode=correction_mode,
            normalize_output=normalize_output,
            verbose=verbose,
        )
        _free_cupy_memory_pools(collect_gc=True)
        return cp.asarray(corrected_cpu)
    except Exception as cpu_error:
        logger.error("CPU fallback flatfield correction failed: %s", cpu_error)
        raise RuntimeError(
            f"Both GPU and CPU processing failed. GPU OOM, CPU error: {cpu_error}"
        ) from cpu_error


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
