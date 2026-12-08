"""
OpenHCS Interface for Ashlar GPU Stitching Algorithm

Array-based EdgeAligner implementation that works directly with CuPy arrays
instead of file-based readers. This is the complete Ashlar algorithm modified
to accept arrays directly and run on GPU.
"""
from __future__ import annotations


import logging
from typing import List, Tuple

import numpy as np
import pandas as pd

from openhcs.core.memory import cupy as cupy_func
from openhcs.core.pipeline.function_contracts import artifact_inputs, artifact_outputs
from openhcs.processing.backends.pos_gen.ashlar_config import (
    AshlarAlignmentConfig,
    AshlarPositionRequest,
)
from openhcs.processing.backends.pos_gen.ashlar_edge_aligner_gpu import (
    ArrayEdgeAlignerGPU,
)
from openhcs.processing.backends.pos_gen.tile_position_artifacts import (
    TILE_POSITIONS_OUTPUT,
)
from openhcs.utils.import_utils import optional_import_placeholder


logger = logging.getLogger(__name__)
cp = optional_import_placeholder("cupy")


def _is_cupy_array(value) -> bool:
    """Return whether value is a CuPy array for real and optional-import modules."""
    return bool(cp) and isinstance(cp.ndarray, type) and isinstance(value, cp.ndarray)


# Precompute Laplacian kernel for whitening (equivalent to skimage.restoration.uft.laplacian)
_laplace_kernel_gpu = None


def _get_laplace_kernel_gpu():
    """Allocate the Laplacian kernel after a CUDA device is available."""
    global _laplace_kernel_gpu
    if _laplace_kernel_gpu is None:
        _laplace_kernel_gpu = cp.array(
            [[0, -1, 0], [-1, 4, -1], [0, -1, 0]], dtype=cp.float32
        )
    return _laplace_kernel_gpu


def whiten_gpu(img, sigma):
    """
    Vectorized GPU whitening filter - EXACT match to Ashlar reference implementation.

    This implements the same whitening as ashlar.utils.whiten() but optimized for GPU:
    - sigma=0: Uses Laplacian convolution (high-pass filter)
    - sigma>0: Uses Gaussian-Laplacian (LoG filter)

    Args:
        img: CuPy array (2D image)
        sigma: Standard deviation for Gaussian kernel (0 = pure Laplacian)

    Returns:
        CuPy array: Whitened image
    """
    # Convert to float32 (matches reference)
    if not isinstance(img, cp.ndarray):
        img = cp.asarray(img)
    img = img.astype(cp.float32)

    if sigma == 0:
        # Pure Laplacian convolution (high-pass filter)
        # Equivalent to scipy.ndimage.convolve(img, _laplace_kernel)
        from cupyx.scipy import ndimage as cp_ndimage

        output = cp_ndimage.convolve(img, _get_laplace_kernel_gpu(), mode="reflect")
    else:
        # Gaussian-Laplacian (LoG filter)
        # Equivalent to scipy.ndimage.gaussian_laplace(img, sigma)
        from cupyx.scipy import ndimage as cp_ndimage

        output = cp_ndimage.gaussian_laplace(img, sigma)

    return output


def whiten_gpu_vectorized(img_stack, sigma):
    """
    Vectorized GPU whitening for multiple images simultaneously.

    This processes an entire stack of images in parallel on GPU for maximum efficiency.

    Args:
        img_stack: CuPy array of shape (N, H, W) - stack of N images
        sigma: Standard deviation for Gaussian kernel (0 = pure Laplacian)

    Returns:
        CuPy array: Stack of whitened images with same shape as input
    """
    if not isinstance(img_stack, cp.ndarray):
        img_stack = cp.asarray(img_stack)
    img_stack = img_stack.astype(cp.float32)

    if sigma == 0:
        # Vectorized Laplacian convolution for entire stack
        from cupyx.scipy import ndimage as cp_ndimage

        # Process each image in the stack
        output_stack = cp.empty_like(img_stack)
        for i in range(img_stack.shape[0]):
            output_stack[i] = cp_ndimage.convolve(
                img_stack[i], _laplace_kernel_gpu, mode="reflect"
            )
    else:
        # Vectorized Gaussian-Laplacian for entire stack
        from cupyx.scipy import ndimage as cp_ndimage

        output_stack = cp.empty_like(img_stack)
        for i in range(img_stack.shape[0]):
            output_stack[i] = cp_ndimage.gaussian_laplace(img_stack[i], sigma)

    return output_stack


def _calculate_initial_positions_gpu(
    image_stack, grid_dims: tuple, overlap_ratio: float
):
    """Calculate initial grid positions based on overlap ratio (GPU version)."""
    grid_rows, grid_cols = grid_dims

    # Handle both numpy and cupy arrays
    tile_height, tile_width = image_stack.shape[1:3]

    spacing_factor = 1.0 - overlap_ratio

    positions = []
    for tile_idx in range(len(image_stack)):
        r = tile_idx // grid_cols
        c = tile_idx % grid_cols

        y_pos = r * tile_height * spacing_factor
        x_pos = c * tile_width * spacing_factor
        positions.append([y_pos, x_pos])

    return cp.array(positions, dtype=cp.float64)


def _convert_ashlar_positions_to_openhcs_gpu(
    ashlar_positions,
) -> List[Tuple[float, float]]:
    """Convert Ashlar positions to OpenHCS format (GPU version)."""
    # Convert to CPU if needed
    if isinstance(ashlar_positions, cp.ndarray):
        ashlar_positions = cp.asnumpy(ashlar_positions)

    positions = []
    for tile_idx in range(len(ashlar_positions)):
        y, x = ashlar_positions[tile_idx]
        positions.append((float(x), float(y)))  # OpenHCS uses (x, y) format
    return positions


@artifact_inputs("grid_dimensions")
@artifact_outputs(TILE_POSITIONS_OUTPUT)
@cupy_func
def ashlar_compute_tile_positions_gpu(
    image_stack,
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
    """
    Compute tile positions using the Ashlar algorithm on GPU - matches CPU version.

    This function implements the Ashlar edge-based stitching algorithm using GPU acceleration.
    It performs position calculation with minimal preprocessing (windowing only, no whitening)
    to match the CPU version behavior.

    Args:
        image_stack: 3D numpy/cupy array of shape (num_tiles, height, width) containing preprocessed
                    grayscale images. Each slice [i] should be a single-channel 2D image ready
                    for correlation analysis. No further preprocessing will be applied.

        grid_dimensions: Tuple of (grid_rows, grid_cols) specifying the logical arrangement of
                        tiles. For example, (2, 3) means 2 rows and 3 columns of tiles, for a
                        total of 6 tiles. Must match the number of images in image_stack.

        overlap_ratio: Expected fractional overlap between adjacent tiles (0.0-1.0). Default 0.1
                      means 10% overlap. This is used to calculate initial grid positions and
                      should match the actual overlap in your microscopy data. Typical values:
                      - 0.05-0.15 for well-controlled microscopes
                      - 0.15-0.25 for less precise stages

        pixel_size: Physical size of one pixel in micrometers (µm/pixel). Default 1.0.
                   This is used to convert max_shift from micrometers to pixels. For example,
                   if your microscope has 0.5 µm/pixel resolution and max_shift=30.0 µm,
                   the actual pixel shift limit will be 30.0/0.5 = 60 pixels. Common values:
                   - 0.1-0.5 µm/pixel for high-magnification objectives (60x, 100x)
                   - 0.5-2.0 µm/pixel for medium magnification (20x, 40x)
                   - 2.0-10.0 µm/pixel for low magnification (4x, 10x)

        max_shift: Maximum allowed shift correction in micrometers. Default 30.0. This limits
                  how far tiles can be moved from their initial grid positions during alignment.
                  Should be set based on your microscope's stage accuracy:
                  - 5-15 μm for high-precision stages
                  - 15-50 μm for standard stages
                  - 50+ μm for low-precision or manual stages

        stitch_alpha: Alpha value for statistical error threshold computation (0.0-1.0). Default
                     0.01 means 1% false positive rate. Lower values are stricter and reject more
                     alignments, higher values are more permissive. This controls the trade-off
                     between alignment quality and success rate:
                     - 0.001-0.01: Very strict, high quality alignments only
                     - 0.01-0.05: Balanced (recommended for most data)
                     - 0.05-0.1: Permissive, accepts lower quality alignments

        max_error: Explicit error threshold for rejecting alignments (None = auto-compute).
                  When None (default), the threshold is computed automatically using permutation
                  testing. Set to a specific value to override automatic computation. Higher
                  values accept more alignments, lower values are stricter.

        randomize: Whether to use random seed for permutation testing (bool). Default False uses
                  a fixed seed for reproducible results. Set True for different random sampling
                  in each run. Generally should be False for consistent results.

        verbose: Enable detailed progress logging (bool). Default False. When True, prints
                progress information including permutation testing, edge alignment, and
                spanning tree construction. Useful for debugging and monitoring progress
                on large datasets.

        upsample_factor: Sub-pixel accuracy factor for phase cross correlation (int). Default 10.
                        Higher values provide better sub-pixel accuracy but increase computation time.
                        Range: 1-100+. Values of 10-50 are typical for high-accuracy stitching.
                        - 1: Pixel-level accuracy (fastest)
                        - 10: 0.1 pixel accuracy (balanced)
                        - 50: 0.02 pixel accuracy (high precision)

        permutation_upsample: Upsample factor for permutation testing (int). Default 1.
                             Lower than upsample_factor for speed during threshold computation.
                             Usually kept at 1 since permutation testing doesn't need sub-pixel accuracy.

        permutation_samples: Number of random samples for error threshold computation (int). Default 1000.
                           Higher values give more accurate thresholds but slower computation.
                           Automatically reduced for small datasets to avoid infinite loops.

        min_permutation_samples: Minimum permutation samples for small datasets (int). Default 10.
                               When there are few non-overlapping pairs, this sets the minimum
                               number of samples to ensure statistical validity.

        max_permutation_tries: Maximum attempts to find non-overlapping strips (int). Default 100.
                             Prevents infinite loops in pathological cases where valid strips
                             are hard to find. Rarely needs adjustment.

        window_size_factor: Fraction of tile size for maximum window size (float). Default 0.1.
                          Controls the largest overlap window tested during progressive sizing.
                          Larger values allow detection of bigger stage errors but may reduce
                          correlation quality. Range: 0.05-0.2 typical.

        filter_sigma: Whitening filter sigma for preprocessing (float). Default 0.
                     Controls the whitening filter applied before correlation:
                     - 0: Pure Laplacian filter (high-pass, matches original Ashlar)
                     - >0: Gaussian-Laplacian (LoG) filter with specified sigma
                     - Typical values: 0-2.0 for most microscopy data

        **kwargs: Additional parameters (ignored). Allows compatibility with other stitching
                 algorithms that may have different parameter sets.

    Returns:
        Tuple of (image_stack, positions) where:
        - image_stack: The original input image array (unchanged)
        - positions: List of (x, y) position tuples in OpenHCS format, one per tile.
                    Positions are in pixel coordinates with (0, 0) at the top-left.
                    The positions represent the optimal tile placement after Ashlar
                    alignment, accounting for stage errors and image correlation.

    Raises:
        Exception: If the Ashlar algorithm fails (e.g., insufficient overlap, correlation
                  errors), the function automatically falls back to grid-based positioning
                  using the specified overlap_ratio.

    Notes:
        - This implementation contains the complete Ashlar algorithm including whitening
          filter preprocessing, permutation testing, progressive window sizing, minimum
          spanning tree construction, and linear model fitting for disconnected components.
        - The correlation functions are identical to original Ashlar including proper
          whitening/filtering preprocessing as specified by filter_sigma parameter.
        - For best results, ensure your image_stack contains single-channel grayscale
          images. The whitening filter will be applied automatically during correlation.
    """
    request = AshlarPositionRequest(
        image_stack=image_stack,
        grid_dimensions=grid_dimensions,
        overlap_ratio=overlap_ratio,
        alignment=AshlarAlignmentConfig(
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
        ),
    )
    grid_rows, grid_cols = request.grid_dimensions

    if verbose:
        logger.info(
            f"Ashlar GPU: Processing {grid_rows}x{grid_cols} grid with {len(image_stack)} tiles"
        )

    try:
        # Convert to CuPy array if needed
        request_stack_is_gpu = _is_cupy_array(request.image_stack)
        if not request_stack_is_gpu:
            image_stack_gpu = cp.asarray(request.image_stack)
        else:
            image_stack_gpu = request.image_stack

        # Calculate initial grid positions
        initial_positions = _calculate_initial_positions_gpu(
            image_stack_gpu,
            request.grid_dimensions,
            request.overlap_ratio,
        )
        tile_size = cp.array(image_stack_gpu.shape[1:3])  # (height, width)

        # Create and run ArrayEdgeAlignerGPU with complete Ashlar algorithm
        logger.info("Running complete Ashlar edge-based stitching algorithm on GPU")
        aligner = ArrayEdgeAlignerGPU(
            image_stack=image_stack_gpu,
            positions=initial_positions,
            tile_size=tile_size,
            alignment_config=request.alignment,
        )

        # Run the complete algorithm
        aligner.run()

        # Convert to OpenHCS format
        positions = _convert_ashlar_positions_to_openhcs_gpu(aligner.final_positions)

        # Convert result back to original format (CPU if input was CPU)
        if not request_stack_is_gpu:
            result_image_stack = cp.asnumpy(image_stack_gpu)
        else:
            result_image_stack = image_stack_gpu

        logger.info("Ashlar GPU algorithm completed successfully")

    except Exception as e:
        logger.error(f"Ashlar GPU algorithm failed: {e}")
        # Fallback to grid positions if Ashlar fails
        logger.warning("Falling back to grid-based positioning")
        positions = []

        # Use original image_stack for fallback dimensions
        request_stack_is_gpu = _is_cupy_array(request.image_stack)
        tile_height, tile_width = request.image_stack.shape[1:3]

        spacing_factor = 1.0 - request.overlap_ratio

        for tile_idx in range(len(request.image_stack)):
            r = tile_idx // grid_cols
            c = tile_idx % grid_cols
            x_pos = c * tile_width * spacing_factor
            y_pos = r * tile_height * spacing_factor
            positions.append((float(x_pos), float(y_pos)))

        # Set result_image_stack for fallback case
        result_image_stack = request.image_stack

    logger.info(f"Ashlar GPU: Completed processing {len(positions)} tile positions")

    return result_image_stack, positions


def materialize_ashlar_gpu_positions(
    data: List[Tuple[float, float]], path: str, filemanager
) -> str:
    """Materialize Ashlar GPU tile positions as scientific CSV with grid metadata."""
    csv_path = path.replace(".pkl", "_ashlar_positions_gpu.csv")

    df = pd.DataFrame(data, columns=["x_position_um", "y_position_um"])
    df["tile_id"] = range(len(df))

    # Estimate grid dimensions from position layout
    unique_x = sorted(df["x_position_um"].unique())
    unique_y = sorted(df["y_position_um"].unique())

    grid_cols = len(unique_x)
    grid_rows = len(unique_y)

    # Add grid coordinates
    df["grid_row"] = df.index // grid_cols
    df["grid_col"] = df.index % grid_cols

    # Add spacing information
    if len(unique_x) > 1:
        x_spacing = unique_x[1] - unique_x[0]
        df["x_spacing_um"] = x_spacing
    else:
        df["x_spacing_um"] = 0

    if len(unique_y) > 1:
        y_spacing = unique_y[1] - unique_y[0]
        df["y_spacing_um"] = y_spacing
    else:
        df["y_spacing_um"] = 0

    # Add metadata
    df["algorithm"] = "ashlar_gpu"
    df["grid_dimensions"] = f"{grid_rows}x{grid_cols}"

    csv_content = df.to_csv(index=False)
    filemanager.save(csv_content, csv_path, "disk")
    return csv_path
