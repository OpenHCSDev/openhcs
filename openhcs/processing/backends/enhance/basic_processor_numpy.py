"""BaSiC (Background and Shading Correction) Implementation using NumPy."""
from __future__ import annotations

from typing import Any

import numpy as np
from arraypipe.memory import numpy as numpy_func
from scipy import linalg

from openhcs.processing.backends.enhance.flatfield import (
    FlatfieldCorrectionMode,
    run_low_rank_flatfield_correction,
)


def _validate_numpy_array(array: Any, name: str = "input") -> None:
    """Validate that the input is a NumPy array."""
    if not isinstance(array, np.ndarray):
        raise TypeError(
            f"{name} must be a NumPy array, got {type(array)}. "
            "No automatic conversion is performed to maintain explicit contracts. "
            "For GPU arrays, use the CuPy implementation with DLPack support."
        )


def _low_rank_approximation(matrix: np.ndarray, rank: int = 3) -> np.ndarray:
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
        low_rank_fn=_low_rank_approximation,
        max_iters=max_iters,
        lambda_sparse=lambda_sparse,
        lambda_lowrank=lambda_lowrank,
        rank=rank,
        tol=tol,
        correction_mode=correction_mode,
        normalize_output=normalize_output,
        verbose=verbose,
    )
