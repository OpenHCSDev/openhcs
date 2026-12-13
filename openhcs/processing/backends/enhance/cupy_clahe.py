from __future__ import annotations

import logging

from arraypipe.memory import cupy as cupy_func

from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.enhance.cupy_clahe_3d_kernels import (
    _clahe_3d_chunked,
    _clahe_3d_vectorized,
    _clip_histogram_optimized,
)

# Import CuPy as an optional dependency
cp = optional_import_placeholder("cupy")
ndimage = None
if cp:
    cupyx_scipy = optional_import_placeholder("cupyx.scipy")
    if cupyx_scipy:
        ndimage = cupyx_scipy.ndimage

logger = logging.getLogger(__name__)


@cupy_func
def clahe_2d(
    image: cp.ndarray,
    clip_limit: float = 2.0,
    tile_grid_size: tuple = None,
    nbins: int = None,
    adaptive_bins: bool = True,
    adaptive_tiles: bool = True,
) -> cp.ndarray:
    """Apply vectorized CLAHE independently to every plane in a CuPy stack.

    Args:
        image: Three-dimensional CuPy stack in ``(Z, Y, X)`` order.
        clip_limit: Relative histogram clipping strength for each tile.
        tile_grid_size: Explicit ``(rows, columns)`` tile grid, or ``None`` to
            select it from the plane dimensions.
        nbins: Explicit histogram-bin count, or ``None`` to select it from the
            plane intensity range.
        adaptive_bins: Select the bin count from each plane when ``nbins`` is
            ``None``; otherwise use 256 bins.
        adaptive_tiles: Select the tile grid from each plane when
            ``tile_grid_size`` is ``None``; otherwise use an 8-by-8 grid.

    Returns:
        A contrast-enhanced CuPy stack with the input shape and dtype.
    """

    result = cp.zeros_like(image)

    for z in range(image.shape[0]):
        slice_2d = image[z]
        height, width = slice_2d.shape

        # Adaptive parameters
        if nbins is None:
            if adaptive_bins:
                data_range = float(cp.max(slice_2d) - cp.min(slice_2d))
                adaptive_nbins = min(512, max(64, int(cp.sqrt(data_range))))
            else:
                adaptive_nbins = 256
        else:
            adaptive_nbins = nbins

        if tile_grid_size is None:
            if adaptive_tiles:
                target_tile_size = 80
                adaptive_tile_rows = max(2, min(16, height // target_tile_size))
                adaptive_tile_cols = max(2, min(16, width // target_tile_size))
                adaptive_tile_grid = (adaptive_tile_rows, adaptive_tile_cols)
            else:
                adaptive_tile_grid = (8, 8)
        else:
            adaptive_tile_grid = tile_grid_size

        result[z] = _clahe_2d_vectorized(
            slice_2d, clip_limit, adaptive_tile_grid, adaptive_nbins
        )

    return result


def _clahe_2d_vectorized(
    image: cp.ndarray, clip_limit: float, tile_grid_size: tuple, nbins: int
) -> cp.ndarray:
    """
    Vectorized CLAHE implementation for 2D images.
    """
    if image.ndim != 2:
        raise ValueError("Input must be 2D array")

    height, width = image.shape
    tile_rows, tile_cols = tile_grid_size

    # Calculate tile dimensions
    tile_height = height // tile_rows
    tile_width = width // tile_cols

    # Ensure we have valid tiles
    if tile_height < 1 or tile_width < 1:
        raise ValueError(f"Image too small for {tile_rows}x{tile_cols} tiles")

    # Calculate crop dimensions
    crop_height = tile_height * tile_rows
    crop_width = tile_width * tile_cols
    image_crop = image[:crop_height, :crop_width]

    # Calculate actual clip limit
    actual_clip_limit = max(1, int(clip_limit * tile_height * tile_width / nbins))

    # Get value range
    min_val = float(cp.min(image_crop))
    max_val = float(cp.max(image_crop))

    if max_val <= min_val:
        return image.astype(image.dtype)  # Constant image

    # Compute tile CDFs
    tile_cdfs = _compute_tile_cdfs_2d(
        image_crop,
        tile_rows,
        tile_cols,
        tile_height,
        tile_width,
        nbins,
        actual_clip_limit,
        min_val,
        max_val,
    )

    # Apply vectorized interpolation
    result = _apply_vectorized_interpolation_2d(
        image_crop,
        tile_cdfs,
        tile_rows,
        tile_cols,
        tile_height,
        tile_width,
        nbins,
        min_val,
        max_val,
    )

    # Handle original image size
    if result.shape != image.shape:
        full_result = cp.zeros_like(image, dtype=result.dtype)
        full_result[:crop_height, :crop_width] = result

        # Fill remaining areas by replication
        if crop_height < height:
            full_result[crop_height:, :crop_width] = result[-1:, :]
        if crop_width < width:
            full_result[:crop_height, crop_width:] = result[:, -1:]
        if crop_height < height and crop_width < width:
            full_result[crop_height:, crop_width:] = result[-1, -1]
        result = full_result

    return result.astype(image.dtype)


def _compute_tile_cdfs_2d(
    image: cp.ndarray,
    tile_rows: int,
    tile_cols: int,
    tile_height: int,
    tile_width: int,
    nbins: int,
    clip_limit: int,
    min_val: float,
    max_val: float,
) -> cp.ndarray:
    """Compute CDFs for all tiles efficiently."""

    tile_cdfs = cp.zeros((tile_rows, tile_cols, nbins), dtype=cp.float32)

    # Precompute bin edges
    bin_edges = cp.linspace(min_val, max_val, nbins + 1, dtype=cp.float32)

    for row in range(tile_rows):
        for col in range(tile_cols):
            # Extract tile
            y_start = row * tile_height
            y_end = (row + 1) * tile_height
            x_start = col * tile_width
            x_end = (col + 1) * tile_width

            tile = image[y_start:y_end, x_start:x_end]

            # Compute histogram
            hist, _ = cp.histogram(tile, bins=bin_edges)

            # Clip and redistribute
            hist = _clip_histogram_optimized(hist, clip_limit)

            # Compute CDF and normalize properly
            cdf = cp.cumsum(hist, dtype=cp.float32)
            if cdf[-1] > 0:
                # Normalize to [0, 1] then scale to output range
                cdf = cdf / cdf[-1]
                # Map to intensity values (proper CLAHE transformation)
                tile_cdfs[row, col, :] = min_val + cdf * (max_val - min_val)
            else:
                tile_cdfs[row, col, :] = min_val

    return tile_cdfs


def _apply_vectorized_interpolation_2d(
    image: cp.ndarray,
    tile_cdfs: cp.ndarray,
    tile_rows: int,
    tile_cols: int,
    tile_height: int,
    tile_width: int,
    nbins: int,
    min_val: float,
    max_val: float,
) -> cp.ndarray:
    """Vectorized bilinear interpolation."""

    height, width = image.shape

    # Create coordinate grids
    y_coords, x_coords = cp.meshgrid(
        cp.arange(height, dtype=cp.float32),
        cp.arange(width, dtype=cp.float32),
        indexing="ij",
    )

    # Calculate tile centers
    tile_centers_y = (
        cp.arange(tile_rows, dtype=cp.float32) * tile_height + tile_height // 2
    )
    tile_centers_x = (
        cp.arange(tile_cols, dtype=cp.float32) * tile_width + tile_width // 2
    )

    # Find surrounding tiles for each pixel (vectorized)
    tile_y_low = cp.searchsorted(tile_centers_y, y_coords.flatten()) - 1
    tile_x_low = cp.searchsorted(tile_centers_x, x_coords.flatten()) - 1

    # Clamp to valid ranges
    tile_y_low = cp.clip(tile_y_low, 0, tile_rows - 2).reshape(height, width)
    tile_x_low = cp.clip(tile_x_low, 0, tile_cols - 2).reshape(height, width)

    tile_y_high = tile_y_low + 1
    tile_x_high = tile_x_low + 1

    # Convert pixel values to bin indices (vectorized)
    normalized_values = (image - min_val) / (max_val - min_val)
    bin_indices = cp.clip(
        (normalized_values * (nbins - 1)).astype(cp.int32), 0, nbins - 1
    )

    # Calculate interpolation weights (vectorized)
    center_y_low = tile_centers_y[tile_y_low]
    center_y_high = tile_centers_y[tile_y_high]
    center_x_low = tile_centers_x[tile_x_low]
    center_x_high = tile_centers_x[tile_x_high]

    # Avoid division by zero
    dy = center_y_high - center_y_low
    dx = center_x_high - center_x_low

    wy = cp.where(dy > 0, (y_coords - center_y_low) / dy, 0.0)
    wx = cp.where(dx > 0, (x_coords - center_x_low) / dx, 0.0)

    # Clamp weights
    wy = cp.clip(wy, 0.0, 1.0)
    wx = cp.clip(wx, 0.0, 1.0)

    # Get transformation values (this is the tricky part - need advanced indexing)
    val_tl = tile_cdfs[tile_y_low, tile_x_low, bin_indices]
    val_tr = tile_cdfs[tile_y_low, tile_x_high, bin_indices]
    val_bl = tile_cdfs[tile_y_high, tile_x_low, bin_indices]
    val_br = tile_cdfs[tile_y_high, tile_x_high, bin_indices]

    # Bilinear interpolation (vectorized)
    val_top = (1 - wx) * val_tl + wx * val_tr
    val_bottom = (1 - wx) * val_bl + wx * val_br
    result = (1 - wy) * val_top + wy * val_bottom

    return result


@cupy_func
def clahe_3d(
    stack: cp.ndarray,
    clip_limit: float = 2.0,
    tile_grid_size_3d: tuple = None,
    nbins: int = None,
    adaptive_bins: bool = True,
    adaptive_tiles: bool = True,
    memory_efficient: bool = True,
) -> cp.ndarray:
    """
    Optimized 3D CLAHE with vectorized trilinear interpolation.

    Args:
        stack: 3D CuPy array of shape (Z, Y, X)
        clip_limit: Threshold for contrast limiting
        tile_grid_size_3d: Number of tiles (z_tiles, y_tiles, x_tiles)
        nbins: Number of histogram bins
        adaptive_bins: Whether to adapt bins based on data range
        adaptive_tiles: Whether to adapt tile size based on volume dimensions
        memory_efficient: Use chunked processing for large volumes
    """

    depth, height, width = stack.shape

    # Adaptive parameters
    if nbins is None:
        if adaptive_bins:
            data_range = float(cp.max(stack) - cp.min(stack))
            adaptive_nbins = min(512, max(128, int(cp.cbrt(data_range * 64))))
        else:
            adaptive_nbins = 256
    else:
        adaptive_nbins = nbins

    if tile_grid_size_3d is None:
        if adaptive_tiles:
            target_tile_size = 48
            adaptive_z_tiles = max(1, min(depth // 4, depth // target_tile_size))
            adaptive_y_tiles = max(2, min(8, height // target_tile_size))
            adaptive_x_tiles = max(2, min(8, width // target_tile_size))
            adaptive_tile_grid_3d = (
                adaptive_z_tiles,
                adaptive_y_tiles,
                adaptive_x_tiles,
            )
        else:
            adaptive_tile_grid_3d = (max(1, depth // 8), 4, 4)
    else:
        adaptive_tile_grid_3d = tile_grid_size_3d

    # Check memory requirements and use chunked processing if needed
    total_voxels = depth * height * width
    if memory_efficient and total_voxels > 512**3:  # ~134M voxels threshold
        return _clahe_3d_chunked(
            stack, clip_limit, adaptive_tile_grid_3d, adaptive_nbins
        )
    else:
        return _clahe_3d_vectorized(
            stack, clip_limit, adaptive_tile_grid_3d, adaptive_nbins
        )
