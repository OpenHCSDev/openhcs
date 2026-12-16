"""Image-stack operations written once against arraybridge ``ArrayLibrary``.

Each backend processor module registers these operations under its own
memory type and passes its ``ArrayLibrary`` leaf. A leaf supplies only the
primitives its array library does differently, so a result here equals what
the backend's own library calls produce. Operations whose algorithm genuinely
differs per backend stay in that backend's module.

Functions taking ``xp``-style calls through ``ops.array_module`` are used only
by the NumPy-compatible libraries (NumPy, CuPy).
"""
from __future__ import annotations


from abc import abstractmethod
from collections.abc import Callable, Sequence
from typing import Any

import numpy as np
from arraybridge.libraries import ArrayLibrary
from metaclass_registry import AutoRegisterMeta

from arraypipe.registry import MethodKeyedStrategy
from openhcs.processing.backends.processors.method_axes import (
    SpatialBinMethod,
    StackProjectionMethod,
)


def require_stack(ops: ArrayLibrary, array: Any, name: str = "input") -> None:
    """Require one native array of the leaf's framework with three axes."""

    if not ops.accepts(array):
        display_name = ops.display_name
        raise TypeError(
            f"{name} must be a {display_name} array, got {type(array)}. "
            "No automatic conversion is performed."
        )
    if len(array.shape) != 3:
        raise ValueError(f"{name} must be a 3D array, got {len(array.shape)}D")


# Integer dtypes whose composites and equalized stacks torch and TensorFlow
# clamp to the dtype's limits; other dtypes are cast directly.
CLAMPED_INTEGER_DTYPES = frozenset(
    {"uint8", "uint16", "uint32", "int8", "int16", "int32", "int64"}
)


# ----- weight masks -----


def weight_mask_extent(shape: Any) -> tuple[int, int]:
    """Validate a ``(height, width)`` weight-mask shape."""

    if not isinstance(shape, tuple) or len(shape) != 2:
        raise TypeError("shape must be a tuple of (height, width)")
    return shape


def linear_weight_mask(
    ops: ArrayLibrary,
    height: int,
    width: int,
    margin_ratio: float,
    *,
    ramp_endpoint: bool,
) -> Any:
    """Weights ramping linearly from 0 at the edges to 1 inside the margin.

    ``ramp_endpoint`` states whether each edge ramp reaches 1 on its last
    margin pixel (torch and TensorFlow) or stops one step short (NumPy, CuPy,
    JAX).
    """

    def axis_weights(length: int) -> Any:
        margin = int(ops.floor(length * margin_ratio))
        weights = ops.ones(length, np.float32)
        if margin > 0:
            rising = ops.linspace(0, 1, margin, endpoint=ramp_endpoint)
            falling = ops.linspace(1, 0, margin, endpoint=ramp_endpoint)
            weights = ops.assign(weights, slice(None, margin), rising)
            weights = ops.assign(weights, slice(-margin, None), falling)
        return weights

    return ops.outer(axis_weights(height), axis_weights(width))


# ----- masks and projections -----


def apply_mask(ops: ArrayLibrary, image: Any, mask: Any) -> Any:
    """Multiply a stack by a 2-D (per plane) or 3-D mask in float32."""

    require_stack(ops, image)
    if not ops.accepts(mask) or len(mask.shape) not in (2, 3):
        raise TypeError(f"mask must be a 2D or 3D native array, got {type(mask)}")
    expected = tuple(image.shape[1:]) if len(mask.shape) == 2 else tuple(image.shape)
    if tuple(mask.shape) != expected:
        raise ValueError(
            f"{len(mask.shape)}D mask shape {tuple(mask.shape)} doesn't match "
            f"image shape {expected}"
        )
    masked = ops.astype(image, np.float32) * ops.astype(mask, np.float32)
    return ops.astype(masked, image.dtype)


def max_projection(ops: ArrayLibrary, stack: Any) -> Any:
    """Maximum over the leading axis, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.max(stack, 0))


def mean_projection(ops: ArrayLibrary, stack: Any) -> Any:
    """Mean over the leading axis in the input dtype, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.astype(ops.mean(stack, 0), stack.dtype))


def min_projection(ops: ArrayLibrary, stack: Any) -> Any:
    """Minimum over the leading axis, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.min(stack, 0))


class StackProjection(
    MethodKeyedStrategy[StackProjectionMethod], metaclass=AutoRegisterMeta
):
    """One leading-axis projection, keyed by its method value."""

    @abstractmethod
    def project(self, ops: ArrayLibrary, stack: Any) -> Any:
        """Return the projection shaped ``(1, Y, X)``."""


class MaxStackProjection(StackProjection):
    method = StackProjectionMethod.MAX

    def project(self, ops: ArrayLibrary, stack: Any) -> Any:
        return max_projection(ops, stack)


class MeanStackProjection(StackProjection):
    method = StackProjectionMethod.MEAN

    def project(self, ops: ArrayLibrary, stack: Any) -> Any:
        return mean_projection(ops, stack)


class MinStackProjection(StackProjection):
    method = StackProjectionMethod.MIN

    def project(self, ops: ArrayLibrary, stack: Any) -> Any:
        return min_projection(ops, stack)


def create_projection(ops: ArrayLibrary, stack: Any, method: Any) -> Any:
    """Project a stack with the method's registered projection.

    ``method`` is any enum whose values name ``StackProjection`` members.
    """

    require_stack(ops, stack)
    return StackProjection.for_enum_member(method).project(ops, stack)


# ----- spatial binning (NumPy-compatible libraries) -----


class SpatialBin(MethodKeyedStrategy[SpatialBinMethod], metaclass=AutoRegisterMeta):
    """Reduction applied within each spatial bin."""

    @abstractmethod
    def reduce(self, ops: ArrayLibrary, array: Any, axis: tuple[int, ...]) -> Any:
        """Reduce the bin axes."""


class MeanSpatialBin(SpatialBin):
    method = SpatialBinMethod.MEAN

    def reduce(self, ops: ArrayLibrary, array: Any, axis: tuple[int, ...]) -> Any:
        return ops.mean(array, axis)


class SumSpatialBin(SpatialBin):
    method = SpatialBinMethod.SUM

    def reduce(self, ops: ArrayLibrary, array: Any, axis: tuple[int, ...]) -> Any:
        return ops.sum(array, axis)


class MaxSpatialBin(SpatialBin):
    method = SpatialBinMethod.MAX

    def reduce(self, ops: ArrayLibrary, array: Any, axis: tuple[int, ...]) -> Any:
        return ops.max(array, axis)


class MinSpatialBin(SpatialBin):
    method = SpatialBinMethod.MIN

    def reduce(self, ops: ArrayLibrary, array: Any, axis: tuple[int, ...]) -> Any:
        return ops.min(array, axis)


def _require_bin_size(bin_size: int) -> None:
    if bin_size <= 0:
        raise ValueError("bin_size must be positive")


def spatial_bin_2d(
    ops: ArrayLibrary, stack: Any, bin_size: int, method: SpatialBinMethod
) -> Any:
    """Bin each plane in ``bin_size`` x ``bin_size`` blocks."""

    require_stack(ops, stack)
    _require_bin_size(bin_size)
    planes, height, width = stack.shape
    new_height, new_width = height // bin_size, width // bin_size
    if new_height == 0 or new_width == 0:
        raise ValueError(
            f"bin_size {bin_size} is too large for image dimensions {height}x{width}"
        )
    cropped = stack[:, : new_height * bin_size, : new_width * bin_size]
    blocks = cropped.reshape(planes, new_height, bin_size, new_width, bin_size)
    binned = SpatialBin.for_enum_member(method).reduce(ops, blocks, (2, 4))
    return ops.astype(binned, stack.dtype)


def spatial_bin_3d(
    ops: ArrayLibrary, stack: Any, bin_size: int, method: SpatialBinMethod
) -> Any:
    """Bin the stack in ``bin_size``-sided cubes."""

    require_stack(ops, stack)
    _require_bin_size(bin_size)
    depth, height, width = stack.shape
    new_depth, new_height, new_width = (
        depth // bin_size,
        height // bin_size,
        width // bin_size,
    )
    if new_depth == 0 or new_height == 0 or new_width == 0:
        raise ValueError(
            f"bin_size {bin_size} is too large for stack dimensions "
            f"{depth}x{height}x{width}"
        )
    cropped = stack[
        : new_depth * bin_size, : new_height * bin_size, : new_width * bin_size
    ]
    blocks = cropped.reshape(
        new_depth, bin_size, new_height, bin_size, new_width, bin_size
    )
    binned = SpatialBin.for_enum_member(method).reduce(ops, blocks, (1, 3, 5))
    return ops.astype(binned, stack.dtype)


# ----- cropping, equalization, normalization (NumPy-compatible libraries) -----


def crop(
    ops: ArrayLibrary,
    image: Any,
    start_x: int,
    start_y: int,
    start_z: int,
    width: int,
    height: int,
    depth: int,
) -> Any:
    """Return the ``(depth, height, width)`` substack at the start coordinates."""

    require_stack(ops, image)
    if width <= 0 or height <= 0 or depth <= 0:
        raise ValueError(
            "Crop dimensions must be positive: "
            f"width={width}, height={height}, depth={depth}"
        )
    if start_x < 0 or start_y < 0 or start_z < 0:
        raise ValueError(
            "Start coordinates must be non-negative: "
            f"start_x={start_x}, start_y={start_y}, start_z={start_z}"
        )
    input_depth, input_height, input_width = image.shape
    end_x, end_y, end_z = start_x + width, start_y + height, start_z + depth
    if end_x > input_width or end_y > input_height or end_z > input_depth:
        raise ValueError(
            "Crop region extends beyond image bounds. "
            f"Image shape: {image.shape}, "
            f"Crop region: ({start_z}:{end_z}, {start_y}:{end_y}, {start_x}:{end_x})"
        )
    return image[start_z:end_z, start_y:end_y, start_x:end_x]


def stack_equalize_histogram(
    ops: ArrayLibrary, stack: Any, bins: int, range_min: float, range_max: float
) -> Any:
    """Equalize with one histogram over the whole stack."""

    require_stack(ops, stack)
    xp = ops.array_module
    input_dtype = stack.dtype
    is_integer = xp.issubdtype(input_dtype, xp.integer)
    hist, bin_edges = xp.histogram(
        stack.flatten(), bins=bins, range=(range_min, range_max)
    )
    cdf = hist.cumsum()
    if cdf[-1] > 0:
        if is_integer:
            cdf = xp.iinfo(input_dtype).max * cdf / cdf[-1]
        else:
            cdf = cdf / cdf[-1]
    equalized = xp.interp(stack.flatten(), bin_edges[:-1], cdf).reshape(stack.shape)
    if is_integer:
        limits = xp.iinfo(input_dtype)
        return xp.clip(equalized, limits.min, limits.max).astype(input_dtype)
    return equalized.astype(input_dtype)


def equalize_histogram_lut(
    ops: ArrayLibrary,
    stack: Any,
    bins: int,
    range_min: float,
    range_max: float,
    *,
    flatten: Callable[[Any], Any],
    histogram: Callable[[Any], Any],
    cumsum: Callable[[Any], Any],
    normalize_cdf: Callable[[Any, Any], Any],
    bin_indices: Callable[[Any, float, float, int], Any],
    gather: Callable[[Any, Any], Any],
    reshape: Callable[[Any, Any], Any],
    finalize: Callable[[Any, Any], Any],
) -> Any:
    """Equalize a 3D stack via a normalized global CDF lookup table."""

    require_stack(ops, stack)
    input_dtype = stack.dtype
    flat_stack = flatten(stack)
    cdf = normalize_cdf(cumsum(histogram(flat_stack)), input_dtype)
    indices = bin_indices(flat_stack, range_min, range_max, bins)
    return finalize(reshape(gather(cdf, indices), stack.shape), input_dtype)


def dtype_target_range(dtype: Any) -> tuple[float, float]:
    """The natural intensity range of ``dtype``: integer limits, or [0, 1]."""

    np_dtype = np.dtype(dtype)
    if np.issubdtype(np_dtype, np.integer):
        limits = np.iinfo(np_dtype)
        return limits.min, limits.max
    if np_dtype in (np.float16, np.float32, np.float64):
        return 0.0, 1.0
    return 0, 65535


def stretch_percentile_range(
    array: Any,
    p_low: Any,
    p_high: Any,
    target_min: float,
    target_max: float,
    *,
    ones_like: Callable[[Any], Any],
    clip: Callable[[Any, Any, Any], Any],
) -> Any:
    """Linearly stretch values clipped to ``[p_low, p_high]`` into ``[target_min, target_max]``."""
    if p_high == p_low:
        return ones_like(array) * target_min
    clipped = clip(array, p_low, p_high)
    return (clipped - p_low) * (target_max - target_min) / (p_high - p_low) + target_min


def percentile_normalize_planes(
    ops: ArrayLibrary,
    image: Any,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
    *,
    output_dtype: Any = None,
    clip_range: tuple[float, float] | None = None,
) -> Any:
    """Stretch each plane's percentile range to the target range."""

    require_stack(ops, image)
    xp = ops.array_module
    planes = []
    for z in range(image.shape[0]):
        p_low, p_high = xp.percentile(image[z], (low_percentile, high_percentile))
        planes.append(
            stretch_percentile_range(
                image[z],
                p_low,
                p_high,
                target_min,
                target_max,
                ones_like=xp.ones_like,
                clip=xp.clip,
            )
        )
    result = xp.stack(planes, axis=0)
    if clip_range is not None:
        result = xp.clip(result, clip_range[0], clip_range[1])
    return result.astype(image.dtype if output_dtype is None else output_dtype)


def percentile_normalize_stack(
    ops: ArrayLibrary,
    stack: Any,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
    *,
    output_dtype: Any = None,
) -> Any:
    """Stretch the whole stack's percentile range to the target range."""

    require_stack(ops, stack)
    xp = ops.array_module
    normalized = stretch_percentile_range(
        stack,
        xp.percentile(stack, low_percentile),
        xp.percentile(stack, high_percentile),
        target_min,
        target_max,
        ones_like=xp.ones_like,
        clip=xp.clip,
    )
    return normalized.astype(stack.dtype if output_dtype is None else output_dtype)


def tophat_planes(
    ops: ArrayLibrary,
    image: Any,
    selem_radius: int,
    downsample_factor: int,
    *,
    downsample: Callable[[Any, tuple[int, int]], Any],
    build_selem: Callable[[int], Any],
    white_tophat: Callable[[Any, Any], Any],
    upsample: Callable[[Any, tuple[int, int]], Any],
    subtract_background: Callable[[Any, Any], Any],
    stack_planes: Callable[[list[Any]], Any],
) -> Any:
    """Run downsampled per-plane white top-hat background subtraction."""

    require_stack(ops, image)
    selem_small = build_selem(selem_radius // downsample_factor)
    planes = []
    for z in range(image.shape[0]):
        plane = image[z]
        target_shape = (
            plane.shape[0] // downsample_factor,
            plane.shape[1] // downsample_factor,
        )
        image_small = downsample(plane, target_shape)
        tophat_small = white_tophat(image_small, selem_small)
        background_large = upsample(image_small - tophat_small, plane.shape)
        planes.append(subtract_background(plane, background_large))
    return stack_planes(planes)


def sharpen_planes(
    ops: ArrayLibrary,
    image: Any,
    radius: float,
    amount: float,
    *,
    blur_plane: Callable[[Any, float], Any],
    clip: Callable[[Any, float, float], Any],
    min_max: Callable[[Any], tuple[Any, Any]],
    stack_planes: Callable[[list[Any]], Any],
    cast_result: Callable[[Any, Any], Any],
    rescale_plane: Callable[[Any], Any] | None = None,
) -> Any:
    """Apply per-plane unsharp masking with normalized [0, 1] intermediate planes."""

    require_stack(ops, image)
    planes = []
    for z in range(image.shape[0]):
        plane_float = ops.astype(image[z], np.float32)
        _, peak = min_max(plane_float)
        slice_float = plane_float / peak
        blurred = blur_plane(slice_float, radius)
        sharpened = clip(slice_float + amount * (slice_float - blurred), 0.0, 1.0)
        if rescale_plane is not None:
            sharpened = rescale_plane(sharpened)
        else:
            min_val, max_val = min_max(sharpened)
            if max_val > min_val:
                sharpened = (sharpened - min_val) * 65535.0 / (max_val - min_val)
        planes.append(sharpened)
    return cast_result(stack_planes(planes), image.dtype)


# ----- composites -----


def equal_composite_weights(count: int) -> list[float]:
    """Return equal per-plane weights summing to one."""
    return [1.0 / count] * count


def normalize_composite_weights(weights: Sequence[float], count: int) -> list[float]:
    """Validate explicit per-plane weights and normalize them to sum to one."""

    if isinstance(weights, (list, tuple)):
        resolved_weights = list(weights)
        if len(resolved_weights) != count:
            raise ValueError(
                f"Number of weights ({len(resolved_weights)}) must match number of slices ({count})"
            )
    else:
        raise TypeError(
            f"weights must be a list of values or None, got {type(weights)}: {weights}"
        )
    total = sum(resolved_weights)
    if total == 0:
        raise ValueError("Sum of weights cannot be zero")
    return [weight / total for weight in resolved_weights]


def weighted_composite(
    ops: ArrayLibrary, stack: Any, normalized_weights: Sequence[float]
) -> Any:
    """Float32 weighted sum of the planes, shaped ``(1, Y, X)``, in the input dtype."""

    require_stack(ops, stack)
    count = stack.shape[0]
    plane_weights = ops.astype(
        ops.array_module.asarray(normalized_weights), np.float32
    ).reshape(count, 1, 1)
    weighted = ops.astype(stack, np.float32) * plane_weights
    return ops.astype(ops.prepend_axis(ops.sum(weighted, 0)), stack.dtype)
