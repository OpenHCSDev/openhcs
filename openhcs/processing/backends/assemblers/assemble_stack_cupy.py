"""
CuPy implementation of image assembly functions.

This module provides GPU-accelerated functions for assembling microscopy images
using CuPy. It handles subpixel positioning and blending of image tiles.
"""
from __future__ import annotations


import logging
from typing import List, Tuple, Union

from openhcs.core.memory import cupy as cupy_func
from openhcs.core.pipeline.function_contracts import artifact_inputs
from openhcs.processing.backends.assemblers.assemble_stack_cupy_masks import (
    _create_batch_dynamic_masks_gpu,
    _create_batch_fixed_masks_gpu,
    _get_all_overlapping_pairs_gpu,
)
from openhcs.processing.backends.assemblers.blending import (
    TileBlendMethod,
    SubpixelTilePlacement,
    max_tile_overlaps,
)
from openhcs.core.callable.processing_contracts import (
    VolumetricToSliceContract,
)
from openhcs.utils.import_utils import optional_import_placeholder

# Import CuPy as an optional dependency
cp = optional_import_placeholder("cupy")

# Import CuPy functions if available
if cp:
    cupyx_scipy = optional_import_placeholder("cupyx.scipy.ndimage")
    if cupyx_scipy:
        gaussian_filter = cupyx_scipy.gaussian_filter
        affine_transform = cupyx_scipy.affine_transform
    else:
        gaussian_filter = None
        affine_transform = None
else:
    gaussian_filter = None
    affine_transform = None

logger = logging.getLogger(__name__)


@artifact_inputs("positions")  # The input name is "positions"
@cupy_func(contract=VolumetricToSliceContract)
def assemble_stack_cupy(
    image_tiles: cp.ndarray,  # type: ignore
    positions: Union[List[Tuple[float, float]], "cp.ndarray"],  # type: ignore
    blend_method: TileBlendMethod = TileBlendMethod.FIXED,
    fixed_margin_ratio: float = 0.1,
    overlap_blend_fraction: float = 1.0,
) -> cp.ndarray:  # type: ignore
    """
    GPU-accelerated assembly using WORKING logic from CPU version.

    Args:
        image_tiles: 3D CuPy array of tiles (N, H, W)
        positions: List of (x, y) tuples or 2D array [N, 2]
        blend_method: "none", "fixed", or "dynamic"
        fixed_margin_ratio: Ratio for fixed blending (e.g., 0.1 = 10%)
        overlap_blend_fraction: For dynamic mode, fraction of overlap to blend

    Returns:
        2D CuPy array (H_canvas, W_canvas) with the source tile axis contracted
    """
    # The compiler will ensure this function is only called when CuPy is available
    # No need to check for CuPy availability here
    # --- 1. Validate and standardize inputs ---
    if not isinstance(image_tiles, cp.ndarray) or image_tiles.ndim != 3:
        raise TypeError("image_tiles must be a 3D CuPy ndarray of shape (N, H, W).")
    if image_tiles.shape[0] == 0:
        logger.warning(
            "image_tiles array is empty (0 tiles). Returning an empty array."
        )
        return cp.empty((0, 0), dtype=image_tiles.dtype)

    # Convert positions to CuPy array for GPU-native operations
    if isinstance(positions, list):
        # Convert list of tuples to CuPy array
        if (
            not positions
            or not isinstance(positions[0], tuple)
            or len(positions[0]) != 2
        ):
            raise TypeError("positions must be a list of (x, y) tuples.")
        positions = cp.array(positions, dtype=cp.float64)
    else:
        # Handle array input (backward compatibility)
        if (
            not hasattr(positions, "ndim")
            or positions.ndim != 2
            or positions.shape[1] != 2
        ):
            raise TypeError(
                "positions must be an array of shape [N, 2] or list of (x, y) tuples."
            )
        positions = cp.asarray(positions, dtype=cp.float64)
    if not bool(cp.isfinite(positions).all()):
        raise ValueError("positions must contain finite XY pixel coordinates.")

    logger.debug(
        "Assembly: received %d positions for %d tiles",
        positions.shape[0],
        image_tiles.shape[0],
    )
    logger.debug(
        "Position range: X=[%.1f, %.1f], Y=[%.1f, %.1f]",
        float(cp.min(positions[:, 0])),
        float(cp.max(positions[:, 0])),
        float(cp.min(positions[:, 1])),
        float(cp.max(positions[:, 1])),
    )
    logger.debug("First 3 positions: %s", positions[:3].tolist())

    logger.debug("Image tiles shape: %s", image_tiles.shape)
    logger.debug("Image tiles dtype: %s", image_tiles.dtype)
    if logger.isEnabledFor(logging.DEBUG):
        for i in range(min(3, image_tiles.shape[0])):
            tile_min = float(cp.min(image_tiles[i]))
            tile_max = float(cp.max(image_tiles[i]))
            tile_mean = float(cp.mean(image_tiles[i]))
            tile_nonzero = int(cp.count_nonzero(image_tiles[i]))
            logger.debug(
                "Tile %d: min=%.3f, max=%.3f, mean=%.3f, nonzero=%d",
                i,
                tile_min,
                tile_max,
                tile_mean,
                tile_nonzero,
            )

    total_nonzero = int(cp.count_nonzero(image_tiles))
    total_pixels = int(cp.prod(cp.array(image_tiles.shape)))
    logger.debug(
        "Total nonzero pixels: %d/%d (%.1f%%)",
        total_nonzero,
        total_pixels,
        100 * total_nonzero / total_pixels,
    )

    if image_tiles.shape[0] != positions.shape[0]:
        raise ValueError(
            f"Mismatch between number of image_tiles ({image_tiles.shape[0]}) and positions ({positions.shape[0]})."
        )

    num_tiles, tile_h, tile_w = image_tiles.shape
    first_tile_shape = (
        tile_h,
        tile_w,
    )  # Used for blend mask, assumes all tiles same H, W

    # Remember input dtype to preserve it in output
    input_dtype = image_tiles.dtype

    # Note: Convert tiles to float32 one at a time to save memory
    # (removed bulk conversion to avoid doubling memory usage)

    # --- 2. Compute canvas bounds ---
    # positions_xy are for top-left corners.
    # Add tile dimensions to get bottom-right corners for each tile.
    # positions_xy[:, 0] is X (width dimension), positions_xy[:, 1] is Y (height dimension)

    # Min/max X coordinates of tile top-left corners
    min_x_pos = cp.min(positions[:, 0])
    max_x_pos = cp.max(positions[:, 0])

    # Min/max Y coordinates of tile top-left corners
    min_y_pos = cp.min(positions[:, 1])
    max_y_pos = cp.max(positions[:, 1])

    # Canvas dimensions need to encompass all tiles
    # Canvas origin will be (min_x_pos_rounded_down, min_y_pos_rounded_down)
    # Max extent is max_pos + tile_dim
    canvas_min_x = cp.floor(min_x_pos).astype(
        cp.int32
    )  # cupy needs explicit int type for astype(int)
    canvas_min_y = cp.floor(min_y_pos).astype(
        cp.int32
    )  # cupy needs explicit int type for astype(int)

    canvas_max_x = cp.ceil(max_x_pos + tile_w).astype(
        cp.int32
    )  # cupy needs explicit int type for astype(int)
    canvas_max_y = cp.ceil(max_y_pos + tile_h).astype(
        cp.int32
    )  # cupy needs explicit int type for astype(int)

    canvas_width = canvas_max_x - canvas_min_x
    canvas_height = canvas_max_y - canvas_min_y

    logger.debug(
        "Canvas: %dx%d pixels, origin=(%.1f, %.1f)",
        int(canvas_width),
        int(canvas_height),
        float(canvas_min_x),
        float(canvas_min_y),
    )
    logger.debug("Tile size: %dx%d pixels", tile_w, tile_h)

    if canvas_width <= 0 or canvas_height <= 0:
        logger.warning(
            f"Calculated canvas dimensions are non-positive ({canvas_height}x{canvas_width}). Check positions and tile sizes."
        )
        return cp.array([], dtype=cp.uint16)

    composite_accum = cp.zeros(
        (int(canvas_height), int(canvas_width)), dtype=cp.float32
    )
    weight_accum = cp.zeros((int(canvas_height), int(canvas_width)), dtype=cp.float32)

    # --- 3. Generate blend masks using WORKING logic from CPU version ---
    blend_masks = blend_method.build_masks(
        build_none=lambda: [
            cp.ones(first_tile_shape, dtype=cp.float32) for _ in range(num_tiles)
        ],
        build_overlaps=lambda: max_tile_overlaps(
            num_tiles, _get_all_overlapping_pairs_gpu(positions, first_tile_shape)
        ),
        build_fixed=lambda tile_overlaps: list(
            _create_batch_fixed_masks_gpu(
                first_tile_shape, tile_overlaps, margin_ratio=fixed_margin_ratio
            )
        ),
        build_dynamic=lambda tile_overlaps: list(
            _create_batch_dynamic_masks_gpu(
                first_tile_shape,
                tile_overlaps,
                overlap_fraction=overlap_blend_fraction,
            )
        ),
    )

    # --- 3.5. Batch convert to float32 for better memory efficiency ---
    image_tiles_float = image_tiles.astype(cp.float32)

    # --- 3.6. VECTORIZED: Pre-calculate all position data ---
    positions_array = cp.asarray(positions, dtype=cp.float64)  # Shape: (N, 2)
    target_canvas_positions = positions_array - cp.array(
        [canvas_min_x, canvas_min_y], dtype=cp.float64
    )

    # --- 4. Place tiles with subpixel shifts (using pre-calculated values) ---
    for i in range(num_tiles):
        tile_float = image_tiles_float[i]

        placement = SubpixelTilePlacement(
            (
                float(target_canvas_positions[i, 0]),
                float(target_canvas_positions[i, 1]),
            ),
            first_tile_shape,
        )
        canvas_y_start_int, canvas_x_start_int = placement.origin_yx
        placed_h, placed_w = placement.output_shape_yx
        blended_tile, placed_mask = placement.weighted_samples(
            tile_float, blend_masks[i], affine_transform
        )

        # Define where this tile (and its mask) go on the canvas
        y_start_on_canvas = canvas_y_start_int
        y_end_on_canvas = y_start_on_canvas + placed_h
        x_start_on_canvas = canvas_x_start_int
        x_end_on_canvas = x_start_on_canvas + placed_w

        # Define what part of the tile to take (in case it goes off-canvas)
        tile_y_start_src = 0
        tile_y_end_src = placed_h
        tile_x_start_src = 0
        tile_x_end_src = placed_w

        # Adjust for tile parts that are off the canvas (negative start)
        if y_start_on_canvas < 0:
            tile_y_start_src = -y_start_on_canvas
            y_start_on_canvas = 0
        if x_start_on_canvas < 0:
            tile_x_start_src = -x_start_on_canvas
            x_start_on_canvas = 0

        # Adjust for tile parts that are off the canvas (positive end)
        if y_end_on_canvas > canvas_height:
            tile_y_end_src -= y_end_on_canvas - canvas_height
            y_end_on_canvas = canvas_height
        if x_end_on_canvas > canvas_width:
            tile_x_end_src -= x_end_on_canvas - canvas_width
            x_end_on_canvas = canvas_width

        # If the tile is entirely off-canvas after adjustments, skip
        if tile_y_start_src >= tile_y_end_src or tile_x_start_src >= tile_x_end_src:
            continue
        if y_start_on_canvas >= y_end_on_canvas or x_start_on_canvas >= x_end_on_canvas:
            continue

        # Add to accumulators
        composite_accum[
            y_start_on_canvas:y_end_on_canvas, x_start_on_canvas:x_end_on_canvas
        ] += blended_tile[
            tile_y_start_src:tile_y_end_src, tile_x_start_src:tile_x_end_src
        ]

        weight_accum[
            y_start_on_canvas:y_end_on_canvas, x_start_on_canvas:x_end_on_canvas
        ] += placed_mask[
            tile_y_start_src:tile_y_end_src, tile_x_start_src:tile_x_end_src
        ]

    # --- 5. Normalize + cast ---
    stitched_image_float = composite_accum / cp.where(weight_accum > 0, weight_accum, 1)

    # Convert back to input dtype, preserving the dtype
    if cp.issubdtype(input_dtype, cp.integer):
        dtype_info = cp.iinfo(input_dtype)
        stitched_output = cp.clip(
            cp.rint(stitched_image_float), dtype_info.min, dtype_info.max
        ).astype(input_dtype)
    else:
        # For float dtypes, just convert directly
        stitched_output = stitched_image_float.astype(input_dtype)

    # The volumetric-to-slice contract contracts the tile axis, just like CPU.
    return stitched_output
