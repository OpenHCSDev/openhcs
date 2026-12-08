"""GPU overlap detection and blend-mask helpers for CuPy stack assembly."""

from __future__ import annotations

import logging

from openhcs.processing.backends.assemblers.blending import decode_dynamic_blend_edge_overlaps
from openhcs.utils.import_utils import optional_import_placeholder

cp = optional_import_placeholder("cupy")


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
        decode_dynamic_blend_edge_overlaps(edge_overlaps).apply_to_weights(
            y_weights[i], x_weights[i], overlap_fraction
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
    decode_dynamic_blend_edge_overlaps(edge_overlaps).apply_to_weights(
        y_weight, x_weight, overlap_fraction
    )

    # Use outer product (same as working CPU version)
    mask = cp.outer(y_weight, x_weight)
    return mask.astype(cp.float32)
