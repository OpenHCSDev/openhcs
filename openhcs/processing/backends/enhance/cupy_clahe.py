"""Vectorized 2D and 3D CLAHE on CuPy arrays."""
from __future__ import annotations

import itertools
import logging
import math

from arraypipe.memory import cupy as cupy_func
from arraypipe.util.import_utils import optional_import_placeholder

cp = optional_import_placeholder("cupy")
logger = logging.getLogger(__name__)


def _clip_histogram_optimized(hist, clip_limit: int, *, xp=cp):
    """Clip a histogram at ``clip_limit`` and redistribute excess across bins."""
    if clip_limit <= 0:
        return hist

    hist_float = hist.astype(xp.float32)
    total_excess = xp.sum(xp.maximum(hist_float - clip_limit, 0))
    clipped_hist = xp.minimum(hist_float, clip_limit)

    if total_excess > 0:
        clipped_hist += total_excess / len(hist)
        for _ in range(3):
            total_overflow = xp.sum(xp.maximum(clipped_hist - clip_limit, 0))
            if total_overflow < 1e-6:
                break
            clipped_hist = xp.minimum(clipped_hist, clip_limit)
            non_saturated = clipped_hist < clip_limit
            if xp.any(non_saturated):
                available_space = xp.sum(xp.maximum(clip_limit - clipped_hist, 0))
                if available_space > 0:
                    redistrib_factor = min(1.0, float(total_overflow / available_space))
                    clipped_hist += xp.where(
                        non_saturated,
                        redistrib_factor * xp.maximum(clip_limit - clipped_hist, 0),
                        0,
                    )

    return clipped_hist.astype(hist.dtype)


def _compute_tile_cdfs_nd(
    array,
    tile_counts: tuple[int, ...],
    tile_sizes: tuple[int, ...],
    nbins: int,
    clip_limit: int,
    min_val: float,
    max_val: float,
    *,
    xp=cp,
):
    """Compute clipped, normalized CDF lookup tables for every N-D tile."""
    tile_cdfs = xp.zeros((*tile_counts, nbins), dtype=xp.float32)
    bin_edges = xp.linspace(min_val, max_val, nbins + 1, dtype=xp.float32)
    value_span = max_val - min_val

    for tile_idx in itertools.product(*(range(count) for count in tile_counts)):
        slices = tuple(
            slice(idx * size, (idx + 1) * size)
            for idx, size in zip(tile_idx, tile_sizes)
        )
        hist, _ = xp.histogram(array[slices].ravel(), bins=bin_edges)
        hist = _clip_histogram_optimized(hist, clip_limit, xp=xp)
        cdf = xp.cumsum(hist, dtype=xp.float32)
        if cdf[-1] > 0:
            tile_cdfs[(*tile_idx, slice(None))] = min_val + (cdf / cdf[-1]) * value_span
        else:
            tile_cdfs[(*tile_idx, slice(None))] = min_val

    return tile_cdfs


def _apply_vectorized_interpolation_nd(
    array,
    tile_cdfs,
    tile_counts: tuple[int, ...],
    tile_sizes: tuple[int, ...],
    nbins: int,
    min_val: float,
    max_val: float,
    *,
    xp=cp,
):
    """Vectorized multilinear (bilinear in 2D, trilinear in 3D) CDF interpolation."""
    shape = array.shape
    ndim = len(shape)
    coords = xp.meshgrid(
        *(xp.arange(dim, dtype=xp.float32) for dim in shape),
        indexing="ij",
    )

    axis_low = []
    axis_high = []
    axis_weights = []
    for count, size, coord in zip(tile_counts, tile_sizes, coords):
        if count == 1:
            zeros = xp.zeros(shape, dtype=xp.int32)
            axis_low.append(zeros)
            axis_high.append(zeros)
            axis_weights.append(xp.zeros(shape, dtype=xp.float32))
            continue
        centers = xp.arange(count, dtype=xp.float32) * size + size // 2
        low = xp.clip(xp.searchsorted(centers, coord.ravel()) - 1, 0, count - 2).reshape(
            shape
        )
        high = low + 1
        center_low = centers[low]
        delta = centers[high] - center_low
        weight = xp.clip(xp.where(delta > 0, (coord - center_low) / delta, 0.0), 0.0, 1.0)
        axis_low.append(low)
        axis_high.append(high)
        axis_weights.append(weight)

    normalized_values = (array - min_val) / (max_val - min_val)
    bin_indices = xp.clip(
        (normalized_values * (nbins - 1)).astype(xp.int32), 0, nbins - 1
    )

    corner_values = [
        tile_cdfs[
            (
                *(
                    axis_high[axis] if bit else axis_low[axis]
                    for axis, bit in enumerate(bits)
                ),
                bin_indices,
            )
        ]
        for bits in itertools.product((0, 1), repeat=ndim)
    ]

    for axis in range(ndim - 1, -1, -1):
        weight = axis_weights[axis]
        corner_values = [
            (1 - weight) * corner_values[i] + weight * corner_values[i + 1]
            for i in range(0, len(corner_values), 2)
        ]

    return corner_values[0]


def _fill_nd_boundaries(full_result, cropped_result, crop_shape: tuple[int, ...]) -> None:
    """Replicate edge values along each cropped trailing axis to fill full_result."""
    ndim = len(crop_shape)
    full_result[tuple(slice(0, dim) for dim in crop_shape)] = cropped_result
    for axis, (crop_dim, full_dim) in enumerate(zip(crop_shape, full_result.shape)):
        if crop_dim >= full_dim:
            continue
        dst_slices = tuple(
            slice(None)
            if idx < axis
            else (slice(crop_dim, None) if idx == axis else slice(0, crop_shape[idx]))
            for idx in range(ndim)
        )
        src_slices = tuple(
            slice(None)
            if idx < axis
            else (
                slice(crop_dim - 1, crop_dim)
                if idx == axis
                else slice(0, crop_shape[idx])
            )
            for idx in range(ndim)
        )
        full_result[dst_slices] = full_result[src_slices]


def _clahe_nd_vectorized(
    array,
    clip_limit: float,
    tile_grid_size: tuple[int, ...],
    nbins: int,
    *,
    min_tile_sizes: tuple[int, ...] | None = None,
    xp=cp,
):
    """Vectorized N-D CLAHE implementation shared by 2D and 3D paths."""
    ndim = len(tile_grid_size)
    if array.ndim != ndim:
        raise ValueError(f"Input must be a {ndim}D array")

    if min_tile_sizes is None:
        tile_sizes = tuple(
            dim // count for dim, count in zip(array.shape, tile_grid_size)
        )
        actual_tiles = tuple(tile_grid_size)
    else:
        tile_sizes = tuple(
            max(min_size, dim // count)
            for dim, count, min_size in zip(array.shape, tile_grid_size, min_tile_sizes)
        )
        actual_tiles = tuple(
            dim // size for dim, size in zip(array.shape, tile_sizes)
        )

    if any(size < 1 for size in tile_sizes) or any(count < 1 for count in actual_tiles):
        grid_desc = "x".join(str(c) for c in tile_grid_size)
        raise ValueError(f"Input too small for {grid_desc} tiles")

    crop_shape = tuple(size * count for size, count in zip(tile_sizes, actual_tiles))
    array_crop = array[tuple(slice(0, dim) for dim in crop_shape)]
    actual_clip_limit = max(1, int(clip_limit * math.prod(tile_sizes) / nbins))

    min_val = float(xp.min(array_crop))
    max_val = float(xp.max(array_crop))
    if max_val <= min_val:
        return array.astype(array.dtype)

    tile_cdfs = _compute_tile_cdfs_nd(
        array_crop,
        actual_tiles,
        tile_sizes,
        nbins,
        actual_clip_limit,
        min_val,
        max_val,
        xp=xp,
    )
    result = _apply_vectorized_interpolation_nd(
        array_crop,
        tile_cdfs,
        actual_tiles,
        tile_sizes,
        nbins,
        min_val,
        max_val,
        xp=xp,
    )

    if result.shape != array.shape:
        full_result = xp.zeros_like(array, dtype=result.dtype)
        _fill_nd_boundaries(full_result, result, crop_shape)
        result = full_result

    return result.astype(array.dtype)


def _clahe_3d_chunked(
    stack: cp.ndarray,
    clip_limit: float,
    tile_grid_size_3d: tuple,
    nbins: int,
    chunk_size: int = 128,
) -> cp.ndarray:
    """Memory-efficient Z-chunked 3D CLAHE for very large volumes."""
    depth = stack.shape[0]
    result = cp.zeros_like(stack)
    tile_z, tile_y, tile_x = tile_grid_size_3d
    tile_depth = max(1, depth // tile_z)
    overlap = tile_depth // 2

    for z_start in range(0, depth, chunk_size - overlap):
        z_end = min(z_start + chunk_size, depth)
        chunk_start = max(0, z_start - overlap)
        chunk_end = min(depth, z_end + overlap)
        chunk = stack[chunk_start:chunk_end, :, :]
        chunk_tile_z = max(1, min(tile_z, (chunk_end - chunk_start) // tile_depth))
        chunk_result = _clahe_nd_vectorized(
            chunk,
            clip_limit,
            (chunk_tile_z, tile_y, tile_x),
            nbins,
            min_tile_sizes=(1, 4, 4),
        )
        extract_start = z_start - chunk_start
        result[z_start:z_end, :, :] = chunk_result[
            extract_start : extract_start + (z_end - z_start), :, :
        ]

    return result


@cupy_func
def clahe_2d(
    image: cp.ndarray,
    clip_limit: float = 2.0,
    tile_grid_size: tuple = None,
    nbins: int = None,
    adaptive_bins: bool = True,
    adaptive_tiles: bool = True,
) -> cp.ndarray:
    """Apply vectorized CLAHE independently to every plane in a CuPy stack."""
    result = cp.zeros_like(image)
    for z in range(image.shape[0]):
        slice_2d = image[z]
        height, width = slice_2d.shape
        if nbins is not None:
            adaptive_nbins = nbins
        elif adaptive_bins:
            data_range = float(cp.max(slice_2d) - cp.min(slice_2d))
            adaptive_nbins = min(512, max(64, int(cp.sqrt(data_range))))
        else:
            adaptive_nbins = 256

        if tile_grid_size is not None:
            adaptive_tile_grid = tile_grid_size
        elif adaptive_tiles:
            adaptive_tile_grid = (
                max(2, min(16, height // 80)),
                max(2, min(16, width // 80)),
            )
        else:
            adaptive_tile_grid = (8, 8)

        result[z] = _clahe_nd_vectorized(
            slice_2d, clip_limit, adaptive_tile_grid, adaptive_nbins
        )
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
    """Optimized 3D CLAHE with vectorized trilinear interpolation."""
    depth, height, width = stack.shape
    if nbins is not None:
        adaptive_nbins = nbins
    elif adaptive_bins:
        data_range = float(cp.max(stack) - cp.min(stack))
        adaptive_nbins = min(512, max(128, int(cp.cbrt(data_range * 64))))
    else:
        adaptive_nbins = 256

    if tile_grid_size_3d is not None:
        adaptive_tile_grid_3d = tile_grid_size_3d
    elif adaptive_tiles:
        adaptive_tile_grid_3d = (
            max(1, min(depth // 4, depth // 48)),
            max(2, min(8, height // 48)),
            max(2, min(8, width // 48)),
        )
    else:
        adaptive_tile_grid_3d = (max(1, depth // 8), 4, 4)

    if memory_efficient and depth * height * width > 512**3:
        return _clahe_3d_chunked(
            stack, clip_limit, adaptive_tile_grid_3d, adaptive_nbins
        )
    return _clahe_nd_vectorized(
        stack,
        clip_limit,
        adaptive_tile_grid_3d,
        adaptive_nbins,
        min_tile_sizes=(1, 4, 4),
    )
