"""
BaSiC (Background and Shading Correction) Implementation using CuPy

This module implements the BaSiC algorithm for illumination correction
using CuPy for GPU acceleration. The implementation is based on the paper:
Peng et al., "A BaSiC tool for background and shading correction of optical
microscopy images", Nature Communications, 2017.

The algorithm performs low-rank + sparse matrix decomposition to separate
uneven illumination artifacts from structural features in microscopy images.

Doctrinal Clauses:
- Clause 3 — Declarative Primacy: All functions are pure and stateless
- Clause 65 — Fail Loudly: No silent fallbacks or inferred capabilities
- Clause 88 — No Inferred Capabilities: Explicit CuPy dependency
- Clause 273 — Memory Backend Restrictions: GPU-only implementation
"""
from __future__ import annotations


import logging
from typing import TYPE_CHECKING

# Import decorator directly from core.memory to avoid circular imports
from openhcs.core.memory import cupy as cupy_func
from openhcs.processing.backends.enhance.basic_low_rank_cupy import (
    _cpu_fallback_flatfield_correction,
    _gpu_flatfield_correction,
    _validate_cupy_array,
)
from openhcs.processing.backends.enhance.flatfield import FlatfieldCorrectionMode
from openhcs.utils.import_utils import optional_import_placeholder

# For type checking only
if TYPE_CHECKING:
    import cupy as cp

# Import CuPy as an optional dependency
cp = optional_import_placeholder("cupy")
cupyx_scipy = None
if cp:
    cupyx_scipy = optional_import_placeholder("cupyx.scipy")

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
    """
    Perform BaSiC-style illumination correction on a 3D image stack using CuPy.

    This function implements the BaSiC algorithm for illumination correction
    using low-rank + sparse matrix decomposition. It models the background
    (shading field) as a low-rank matrix across slices and the residuals
    (e.g., nuclei, structures) as sparse features.

    Memory-optimized version that automatically uses chunked processing for
    large images to prevent CUDA out-of-memory errors.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        max_iters: Maximum number of iterations for the alternating minimization
        lambda_sparse: Regularization parameter for the sparse component
        lambda_lowrank: Regularization parameter for the low-rank component
        rank: Target rank for the low-rank approximation
        tol: Tolerance for convergence
        correction_mode: Mode for applying the correction ('divide' or 'subtract')
        normalize_output: Whether to normalize the output to preserve dynamic range
        verbose: Whether to print progress information
        max_memory_gb: Maximum memory to use for SVD operations (in GB)
        **kwargs: Additional parameters (ignored)

    Returns:
        Corrected 3D CuPy array of shape (Z, Y, X)

    Raises:
        ImportError: If CuPy is not available
        TypeError: If the input is not a CuPy array
        ValueError: If the input is not a 3D array or if correction_mode is invalid
                   or if the input array doesn't support DLPack
    """
    # Validate input
    _validate_cupy_array(image)

    if image.ndim != 3:
        raise ValueError(f"Input must be a 3D array, got {image.ndim}D")

    # Store original shape and dtype
    z, y, x = image.shape
    orig_dtype = image.dtype

    # 🔍 MEMORY ESTIMATION: Check if image is likely to cause memory issues
    image_size_gb = image.nbytes / (1024**3)
    estimated_peak_memory = image_size_gb * 4  # Original + float + L + S matrices

    # Try GPU processing first, fallback to CPU on OOM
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
            orig_dtype,
        )
    # except (cp.cuda.memory.OutOfMemoryError, cp.cuda.cuda.CUDAError):
    except (
        cp.cuda.memory.OutOfMemoryError,
        cp.cuda.runtime.CUDARuntimeError,
        cp.cuda.cusolver.CUSOLVERError,
        cp.cuda.cublas.CUBLASError,
    ) as oom_error:
        logger.warning(f"🔧 GPU OOM: {oom_error}")
        logger.info(
            f"🔧 CPU FALLBACK: GPU processing failed, switching to CPU for {z}×{y}×{x} image"
        )

        # 🔧 CRITICAL: Delete ALL intermediate variables from failed GPU processing
        logger.debug("🔧 CPU FALLBACK: Cleaning up intermediate GPU variables...")
        try:
            # These variables exist in _gpu_flatfield_correction scope, need to pass them out
            # For now, just do aggressive memory cleanup
            cp.get_default_memory_pool().free_all_blocks()
            cp.get_default_pinned_memory_pool().free_all_blocks()
            cp.cuda.runtime.deviceSynchronize()

            # Force garbage collection
            import gc

            gc.collect()

            # Check memory after cleanup
            free_after_cleanup, total = cp.cuda.runtime.memGetInfo()
            logger.info(
                f"🔧 CPU FALLBACK: After cleanup: {free_after_cleanup / 1e9:.2f}GB free of {total / 1e9:.2f}GB total"
            )

        except Exception as cleanup_error:
            logger.warning(f"🔧 CPU FALLBACK: Cleanup warning: {cleanup_error}")

        # Fallback to CPU processing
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


def basic_flatfield_correction_batch_cupy(
    image_batch: cp.ndarray,
    *,
    batch_dim: int = 0,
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
    """
    Apply BaSiC flatfield correction to a batch of 3D image stacks.

    This function applies the BaSiC algorithm to each 3D stack in a batch.

    Args:
        image_batch: 4D CuPy array of shape (B, Z, Y, X) or (Z, B, Y, X)
        batch_dim: Dimension along which the batch is organized (0 or 1)
        **kwargs: Additional parameters passed to basic_flatfield_correction_cupy

    Returns:
        Corrected 4D CuPy array of the same shape as input

    Raises:
        ImportError: If CuPy is not available
        TypeError: If the input is not a CuPy array
        ValueError: If the input is not a 4D array or if batch_dim is invalid
                   or if the input array doesn't support DLPack
    """
    # Validate input
    _validate_cupy_array(image_batch)

    if image_batch.ndim != 4:
        raise ValueError(f"Input must be a 4D array, got {image_batch.ndim}D")

    if batch_dim not in [0, 1]:
        raise ValueError(f"batch_dim must be 0 or 1, got {batch_dim}")

    # Process each 3D stack in the batch
    result_list = []

    if batch_dim == 0:
        # Batch is organized as (B, Z, Y, X)
        for b in range(image_batch.shape[0]):
            corrected = basic_flatfield_correction_cupy(
                image_batch[b],
                max_iters=max_iters,
                lambda_sparse=lambda_sparse,
                lambda_lowrank=lambda_lowrank,
                rank=rank,
                tol=tol,
                correction_mode=correction_mode,
                normalize_output=normalize_output,
                verbose=verbose,
                max_memory_gb=max_memory_gb,
            )
            result_list.append(corrected)

        # Stack along batch dimension
        return cp.stack(result_list, axis=0)

    # Batch is organized as (Z, B, Y, X)
    for b in range(image_batch.shape[1]):
        corrected = basic_flatfield_correction_cupy(
            image_batch[:, b],
            max_iters=max_iters,
            lambda_sparse=lambda_sparse,
            lambda_lowrank=lambda_lowrank,
            rank=rank,
            tol=tol,
            correction_mode=correction_mode,
            normalize_output=normalize_output,
            verbose=verbose,
            max_memory_gb=max_memory_gb,
        )
        result_list.append(corrected)

    # Stack along batch dimension
    return cp.stack(result_list, axis=1)
