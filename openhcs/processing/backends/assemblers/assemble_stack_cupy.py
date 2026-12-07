"""
CuPy implementation of image assembly functions.

This module provides GPU-accelerated functions for assembling microscopy images
using CuPy. It handles subpixel positioning and blending of image tiles.
"""
from __future__ import annotations


import logging
from dataclasses import dataclass
from typing import TYPE_CHECKING, List, Tuple, Union

from openhcs.core.memory import cupy as cupy_func
from openhcs.core.pipeline.function_contracts import artifact_inputs
from openhcs.processing.backends.assemblers.blending import (
    TileBlendMethod,
    SubpixelTilePlacement,
)
from openhcs.core.callable.processing_contracts import (
    VolumetricToSliceContract,
)
from openhcs.utils.import_utils import optional_import_placeholder

# For type checking only
if TYPE_CHECKING:
    import cupy as cp
    from cupyx.scipy.ndimage import gaussian_filter
    from cupyx.scipy.ndimage import affine_transform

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


def _get_all_overlapping_pairs_gpu(positions: cp.ndarray, tile_shape: tuple) -> list:  # type: ignore
    """
    GPU-accelerated detection of ALL overlapping tile pairs with edge directions.

    Args:
        positions: CuPy array of shape (N, 2) with (x, y) positions
        tile_shape: (height, width) of tiles

    Returns:
        List of (tile_i, tile_j, edge_direction, pixel_overlap) tuples
        edge_direction: 'left', 'right', 'top', 'bottom' relative to tile_i
    """
    height, width = tile_shape
    N = positions.shape[0]

    if N <= 1:
        return []

    # Vectorized computation of ALL pairwise overlaps (fully GPU-accelerated)
    # Broadcast positions for vectorized comparisons
    pos_i = positions[:, cp.newaxis, :]  # Shape: (N, 1, 2)
    pos_j = positions[cp.newaxis, :, :]  # Shape: (1, N, 2)

    # Extract coordinates
    xi, yi = pos_i[:, :, 0], pos_i[:, :, 1]  # Shape: (N, 1)
    xj, yj = pos_j[:, :, 0], pos_j[:, :, 1]  # Shape: (1, N)

    # Compute tile boundaries
    left_i, right_i = xi, xi + width
    top_i, bottom_i = yi, yi + height
    left_j, right_j = xj, xj + width
    top_j, bottom_j = yj, yj + height

    # Compute overlap amounts between ALL pairs (vectorized on GPU)
    x_overlap = cp.maximum(0, cp.minimum(right_i, right_j) - cp.maximum(left_i, left_j))
    y_overlap = cp.maximum(0, cp.minimum(bottom_i, bottom_j) - cp.maximum(top_i, top_j))

    # Valid overlaps (both x and y must overlap, and not self)
    valid_overlap = (
        (x_overlap > 0)
        & (y_overlap > 0)
        & (cp.arange(N)[:, None] != cp.arange(N)[None, :])
    )

    logger.debug("GPU direct adjacency: checking all %d×%d pairs for overlaps", N, N)

    # VECTORIZED: Keep everything on GPU, eliminate CPU transfers
    overlapping_pairs = cp.where(valid_overlap)
    pair_indices_i = overlapping_pairs[0]
    pair_indices_j = overlapping_pairs[1]

    if len(pair_indices_i) == 0:
        return []

    # Extract overlap values and positions for valid pairs (all on GPU)
    pair_x_overlaps = x_overlap[pair_indices_i, pair_indices_j]
    pair_y_overlaps = y_overlap[pair_indices_i, pair_indices_j]

    # Get positions for all pairs
    pos_i = positions[pair_indices_i]  # Shape: (num_pairs, 2)
    pos_j = positions[pair_indices_j]  # Shape: (num_pairs, 2)

    # Vectorized direction determination
    xi_vals, yi_vals = pos_i[:, 0], pos_i[:, 1]
    xj_vals, yj_vals = pos_j[:, 0], pos_j[:, 1]

    # Create boolean masks for each direction (vectorized)
    has_x_overlap = pair_x_overlaps > 0
    has_y_overlap = pair_y_overlaps > 0

    j_left_of_i = xj_vals < xi_vals
    j_right_of_i = xj_vals > xi_vals
    j_above_i = yj_vals < yi_vals
    j_below_i = yj_vals > yi_vals

    # Build edge pairs list (minimal CPU transfer at the end)
    edge_pairs = []

    # Convert to CPU only for final list construction (much smaller data)
    indices_i_cpu = cp.asnumpy(pair_indices_i)
    indices_j_cpu = cp.asnumpy(pair_indices_j)
    x_overlaps_cpu = cp.asnumpy(pair_x_overlaps)
    y_overlaps_cpu = cp.asnumpy(pair_y_overlaps)

    has_x_cpu = cp.asnumpy(has_x_overlap)
    has_y_cpu = cp.asnumpy(has_y_overlap)
    left_cpu = cp.asnumpy(j_left_of_i)
    right_cpu = cp.asnumpy(j_right_of_i)
    above_cpu = cp.asnumpy(j_above_i)
    below_cpu = cp.asnumpy(j_below_i)

    # Vectorized edge pair construction
    for idx in range(len(indices_i_cpu)):
        i, j = indices_i_cpu[idx], indices_j_cpu[idx]
        x_overlap_val = float(x_overlaps_cpu[idx])
        y_overlap_val = float(y_overlaps_cpu[idx])

        # Horizontal overlaps
        if has_x_cpu[idx]:
            if left_cpu[idx]:
                edge_pairs.append((i, j, "left", x_overlap_val))
            elif right_cpu[idx]:
                edge_pairs.append((i, j, "right", x_overlap_val))

        # Vertical overlaps
        if has_y_cpu[idx]:
            if above_cpu[idx]:
                edge_pairs.append((i, j, "top", y_overlap_val))
            elif below_cpu[idx]:
                edge_pairs.append((i, j, "bottom", y_overlap_val))

    logger.debug(
        "GPU: found %d total edge overlaps from %d overlapping pairs",
        len(edge_pairs),
        len(indices_i_cpu),
    )
    return edge_pairs


def _create_batch_fixed_masks_gpu(
    tile_shape: tuple, all_edge_overlaps: list, margin_ratio: float = 0.1
) -> cp.ndarray:
    """
    VECTORIZED: Create all fixed blend masks at once for 2-3x speedup.
    Uses batch operations instead of individual mask creation.
    """
    height, width = tile_shape
    num_tiles = len(all_edge_overlaps)

    # Pre-calculate margin pixels
    margin_pixels_y = int(height * margin_ratio)
    margin_pixels_x = int(width * margin_ratio)

    # Create batch of 1D weights - shape (N, height) and (N, width)
    y_weights = cp.ones((num_tiles, height), dtype=cp.float32)
    x_weights = cp.ones((num_tiles, width), dtype=cp.float32)

    # Pre-generate gradient arrays (reuse for all tiles)
    if margin_pixels_y > 0:
        top_gradient = cp.linspace(
            0, 1, margin_pixels_y, endpoint=False, dtype=cp.float32
        )
        bottom_gradient = cp.linspace(
            1, 0, margin_pixels_y, endpoint=False, dtype=cp.float32
        )

    if margin_pixels_x > 0:
        left_gradient = cp.linspace(
            0, 1, margin_pixels_x, endpoint=False, dtype=cp.float32
        )
        right_gradient = cp.linspace(
            1, 0, margin_pixels_x, endpoint=False, dtype=cp.float32
        )

    # Apply gradients to each tile (vectorized where possible)
    for i, edge_overlaps in enumerate(all_edge_overlaps):
        if "top" in edge_overlaps and margin_pixels_y > 0:
            y_weights[i, :margin_pixels_y] = top_gradient

        if "bottom" in edge_overlaps and margin_pixels_y > 0:
            y_weights[i, -margin_pixels_y:] = bottom_gradient

        if "left" in edge_overlaps and margin_pixels_x > 0:
            x_weights[i, :margin_pixels_x] = left_gradient

        if "right" in edge_overlaps and margin_pixels_x > 0:
            x_weights[i, -margin_pixels_x:] = right_gradient

    # Batch outer product using broadcasting: (N, H, 1) * (N, 1, W) = (N, H, W)
    masks = y_weights[:, :, cp.newaxis] * x_weights[:, cp.newaxis, :]

    return masks.astype(cp.float32)


@dataclass(frozen=True)
class _CreateDynamicBlendMaskEdgeOverlapsRecord:
    top: object = None
    bottom: object = None
    left: object = None
    right: object = None


def _create_batch_dynamic_masks_gpu(
    tile_shape: tuple, all_edge_overlaps: list, overlap_fraction: float = 1.0
) -> cp.ndarray:
    """
    VECTORIZED: Create all dynamic blend masks at once for 2-3x speedup.
    """
    height, width = tile_shape
    num_tiles = len(all_edge_overlaps)

    # Create batch of 1D weights
    y_weights = cp.ones((num_tiles, height), dtype=cp.float32)
    x_weights = cp.ones((num_tiles, width), dtype=cp.float32)

    # Apply gradients to each tile
    for i, edge_overlaps in enumerate(all_edge_overlaps):
        _decoded_edge_overlaps = _CreateDynamicBlendMaskEdgeOverlapsRecord(
            top=edge_overlaps.get('top'),
            bottom=edge_overlaps.get('bottom'),
            left=edge_overlaps.get('left'),
            right=edge_overlaps.get('right'),
        )
        if "top" in edge_overlaps:
            overlap_pixels = int(_decoded_edge_overlaps.top * overlap_fraction)
            if overlap_pixels > 0:
                y_weights[i, :overlap_pixels] = cp.linspace(
                    0, 1, overlap_pixels, endpoint=False
                )

        if "bottom" in edge_overlaps:
            overlap_pixels = int(_decoded_edge_overlaps.bottom * overlap_fraction)
            if overlap_pixels > 0:
                y_weights[i, -overlap_pixels:] = cp.linspace(
                    1, 0, overlap_pixels, endpoint=False
                )

        if "left" in edge_overlaps:
            overlap_pixels = int(_decoded_edge_overlaps.left * overlap_fraction)
            if overlap_pixels > 0:
                x_weights[i, :overlap_pixels] = cp.linspace(
                    0, 1, overlap_pixels, endpoint=False
                )

        if "right" in edge_overlaps:
            overlap_pixels = int(_decoded_edge_overlaps.right * overlap_fraction)
            if overlap_pixels > 0:
                x_weights[i, -overlap_pixels:] = cp.linspace(
                    1, 0, overlap_pixels, endpoint=False
                )

    # Batch outer product using broadcasting
    masks = y_weights[:, :, cp.newaxis] * x_weights[:, cp.newaxis, :]

    return masks.astype(cp.float32)


def _create_dynamic_blend_mask_gpu(
    tile_shape: tuple, edge_overlaps: dict, overlap_fraction: float = 1.0
) -> cp.ndarray:
    """
    GPU version of dynamic blend mask using WORKING logic from CPU version.
    CRITICAL: Uses endpoint=False and same logic as working CPU version.
    """
    height, width = tile_shape

    # Create 1D weights
    y_weight = cp.ones(height, dtype=cp.float32)
    x_weight = cp.ones(width, dtype=cp.float32)

    # Process each edge based on actual overlap (same as working CPU version)
    # CRITICAL: endpoint=False (this is what made the CPU version work!)
    _decoded_edge_overlaps = _CreateDynamicBlendMaskEdgeOverlapsRecord(
        top=edge_overlaps.get('top'),
        bottom=edge_overlaps.get('bottom'),
        left=edge_overlaps.get('left'),
        right=edge_overlaps.get('right'),
    )
    if "top" in edge_overlaps:
        overlap_pixels = int(_decoded_edge_overlaps.top * overlap_fraction)
        if overlap_pixels > 0:
            y_weight[:overlap_pixels] = cp.linspace(
                0, 1, overlap_pixels, endpoint=False
            )

    if "bottom" in edge_overlaps:
        overlap_pixels = int(_decoded_edge_overlaps.bottom * overlap_fraction)
        if overlap_pixels > 0:
            y_weight[-overlap_pixels:] = cp.linspace(
                1, 0, overlap_pixels, endpoint=False
            )

    if "left" in edge_overlaps:
        overlap_pixels = int(_decoded_edge_overlaps.left * overlap_fraction)
        if overlap_pixels > 0:
            x_weight[:overlap_pixels] = cp.linspace(
                0, 1, overlap_pixels, endpoint=False
            )

    if "right" in edge_overlaps:
        overlap_pixels = int(_decoded_edge_overlaps.right * overlap_fraction)
        if overlap_pixels > 0:
            x_weight[-overlap_pixels:] = cp.linspace(
                1, 0, overlap_pixels, endpoint=False
            )

    # Use outer product (same as working CPU version)
    mask = cp.outer(y_weight, x_weight)
    return mask.astype(cp.float32)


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
    if blend_method is TileBlendMethod.NONE:
        blend_masks = [
            cp.ones(first_tile_shape, dtype=cp.float32) for _ in range(num_tiles)
        ]

    else:
        # Find overlaps (same as working CPU version)
        edge_pairs = _get_all_overlapping_pairs_gpu(positions, first_tile_shape)
        tile_overlaps = [{} for _ in range(num_tiles)]

        # Build overlap info per tile
        for tile_i, tile_j, edge_direction, pixel_overlap in edge_pairs:
            if edge_direction not in tile_overlaps[tile_i]:
                tile_overlaps[tile_i][edge_direction] = pixel_overlap
            else:
                # Keep maximum overlap
                tile_overlaps[tile_i][edge_direction] = max(
                    tile_overlaps[tile_i][edge_direction], pixel_overlap
                )

        # VECTORIZED: Create all masks at once using batch operations
        if blend_method is TileBlendMethod.FIXED:
            # Create all fixed masks in one batch operation
            masks_batch = _create_batch_fixed_masks_gpu(
                first_tile_shape, tile_overlaps, margin_ratio=fixed_margin_ratio
            )
        else:
            # Create all dynamic masks in one batch operation
            masks_batch = _create_batch_dynamic_masks_gpu(
                first_tile_shape, tile_overlaps, overlap_fraction=overlap_blend_fraction
            )
        # Convert batch tensor to list for compatibility with existing code
        blend_masks = [masks_batch[i] for i in range(num_tiles)]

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
