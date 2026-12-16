"""OpenHCS Interface for Ashlar CPU Stitching Algorithm.

Array-based EdgeAligner implementation that works directly with numpy arrays
instead of file-based readers.
"""
from __future__ import annotations

import logging
from typing import List, Tuple

import numpy as np
from arraypipe.memory import numpy as numpy_func
from arraypipe.pipeline.function_contracts import artifact_inputs, artifact_outputs

from openhcs.processing.backends.pos_gen.ashlar_config import (
    AshlarPositionRequest,
    calculate_initial_positions,
    convert_ashlar_positions_to_openhcs,
    run_ashlar_position_request,
)
from openhcs.processing.backends.pos_gen.ashlar_edge_aligner import ArrayEdgeAligner
from openhcs.processing.backends.pos_gen.tile_position_artifacts import (
    TILE_POSITIONS_OUTPUT,
)

logger = logging.getLogger(__name__)


def _align_cpu(
    request: AshlarPositionRequest,
) -> Tuple[np.ndarray, List[Tuple[float, float]]]:
    initial_positions = calculate_initial_positions(
        request.image_stack,
        request.grid_dimensions,
        request.overlap_ratio,
    )
    tile_size = np.array(request.image_stack.shape[1:3])
    logger.info("Running complete Ashlar edge-based stitching algorithm")
    aligner = ArrayEdgeAligner(
        image_stack=request.image_stack,
        positions=initial_positions,
        tile_size=tile_size,
        alignment_config=request.alignment,
    )
    aligner.run()
    return request.image_stack, convert_ashlar_positions_to_openhcs(
        aligner.final_positions
    )


@artifact_inputs("grid_dimensions")
@artifact_outputs(TILE_POSITIONS_OUTPUT)
@numpy_func
def ashlar_compute_tile_positions_cpu(
    image_stack: np.ndarray,
    grid_dimensions: Tuple[int, int],
    overlap_ratio: float = 0.1,
    pixel_size: float = 1.0,
    max_shift: float = 30.0,
    stitch_alpha: float = 0.05,
    max_error: float = None,
    randomize: bool = False,
    verbose: bool = False,
    upsample_factor: int = 50,
    permutation_upsample: int = 1,
    permutation_samples: int = 1000,
    min_permutation_samples: int = 10,
    max_permutation_tries: int = 100,
    window_size_factor: float = 0.15,
) -> Tuple[np.ndarray, List[Tuple[float, float]]]:
    """Compute tile positions using the complete Ashlar CPU algorithm.

    Args:
        image_stack: 3D numpy array of shape ``(num_tiles, height, width)``.
        grid_dimensions: ``(grid_rows, grid_cols)`` matching ``len(image_stack)``.
        overlap_ratio: Expected fractional overlap between adjacent tiles (0.0-1.0).
        pixel_size: Physical size of one pixel in micrometers (µm/pixel).
        max_shift: Maximum allowed shift correction in micrometers.
        stitch_alpha: Statistical error threshold alpha (0.0-1.0).
        max_error: Explicit error threshold (``None`` auto-computes via permutations).
        randomize: Whether to randomize the permutation-test RNG seed.
        verbose: Enable detailed progress logging.
        upsample_factor: Sub-pixel phase cross-correlation upsampling factor.
        permutation_upsample: Upsampling factor for permutation testing.
        permutation_samples: Number of random permutation samples.
        min_permutation_samples: Minimum permutation samples for small datasets.
        max_permutation_tries: Maximum attempts to sample non-overlapping strips.
        window_size_factor: Fraction of tile size for maximum overlap window.

    Returns:
        ``(image_stack, positions)`` where ``positions`` are ``(x, y)`` tuples.
    """
    request = AshlarPositionRequest.from_parameters(
        image_stack=image_stack,
        grid_dimensions=grid_dimensions,
        overlap_ratio=overlap_ratio,
        pixel_size=pixel_size,
        max_shift=max_shift,
        stitch_alpha=stitch_alpha,
        max_error=max_error,
        randomize=randomize,
        verbose=verbose,
        upsample_factor=upsample_factor,
        permutation_upsample=permutation_upsample,
        permutation_samples=permutation_samples,
        min_permutation_samples=min_permutation_samples,
        max_permutation_tries=max_permutation_tries,
        window_size_factor=window_size_factor,
    )
    return run_ashlar_position_request(
        request,
        backend_label="Ashlar CPU",
        align_fn=_align_cpu,
    )
