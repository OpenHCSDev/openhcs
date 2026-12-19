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


from collections.abc import Callable, Sequence
from dataclasses import dataclass
from enum import Enum

import numpy as np
import numpy.typing as npt
from collections.abc import Iterator
from typing import Self, TypeVar
from arraybridge.libraries import ArrayLibrary, DType


class BackendArray:
    """Structural array contract satisfied by NumPy, CuPy, Torch, JAX, TF, and clEsperanto arrays."""

    @property
    def shape(self) -> tuple[int, ...]:
        raise NotImplementedError
    @property
    def ndim(self) -> int:
        raise NotImplementedError
    @property
    def dtype(self) -> np.dtype:
        raise NotImplementedError
    def __len__(self) -> int:
        raise NotImplementedError
    def __iter__(self) -> Iterator[Self]:
        raise NotImplementedError
    def __getitem__(self, key: object, /) -> Self:
        raise NotImplementedError
    def __setitem__(self, key: object, value: object, /) -> None:
        raise NotImplementedError
    def __add__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __radd__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __sub__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __rsub__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __mul__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __rmul__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __truediv__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __rtruediv__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __neg__(self) -> Self:
        raise NotImplementedError
    def __gt__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __ge__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __lt__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __le__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __and__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __or__(self, other: object, /) -> Self:
        raise NotImplementedError
    def __invert__(self) -> Self:
        raise NotImplementedError
    def __int__(self) -> int:
        raise NotImplementedError
    def __float__(self) -> float:
        raise NotImplementedError
    def astype(self, dtype: object, /, *, copy: bool = ...) -> Self:
        raise NotImplementedError
    def reshape(self, *shape: object) -> Self:
        raise NotImplementedError
    def flatten(self) -> Self:
        raise NotImplementedError
    def copy(self) -> Self:
        raise NotImplementedError
    def clip(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def repeat(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def round(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def max(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def min(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def mean(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def sum(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def all(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def any(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    def clamp(self, min: object = ..., max: object = ...) -> Self:
        raise NotImplementedError
    def float(self) -> Self:
        raise NotImplementedError
    def to(self, *args: object, **kwargs: object) -> Self:
        raise NotImplementedError
    @property
    def device(self) -> object:
        raise NotImplementedError
    def numel(self) -> int:
        raise NotImplementedError
    def unsqueeze(self, dim: int) -> Self:
        raise NotImplementedError
    def squeeze(self, *dims: int) -> Self:
        raise NotImplementedError


class XpNamespace:
    """NumPy/CuPy-compatible array module namespace."""

    ndarray: type
    integer: object
    uint8: DType
    uint16: DType
    int32: DType
    float32: DType
    float64: DType
    @property
    def ogrid(self) -> object:
        raise NotImplementedError
    def ones(self, shape: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def zeros(self, shape: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def zeros_like(self, a: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def ones_like(self, a: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def full(self, shape: object, fill_value: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def asarray(self, a: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def array(self, a: object, dtype: DType = ..., copy: bool = ...) -> BackendArray:
        raise NotImplementedError
    def stack(self, arrays: object, axis: int = ...) -> BackendArray:
        raise NotImplementedError
    def concatenate(self, arrays: object, axis: int = ...) -> BackendArray:
        raise NotImplementedError
    def clip(self, a: object, a_min: object, a_max: object) -> BackendArray:
        raise NotImplementedError
    def maximum(self, x1: object, x2: object) -> BackendArray:
        raise NotImplementedError
    def minimum(self, x1: object, x2: object) -> BackendArray:
        raise NotImplementedError
    def where(self, condition: object, x: object = ..., y: object = ...) -> BackendArray:
        raise NotImplementedError
    def linspace(self, start: float, stop: float, num: int, endpoint: bool = ..., dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def empty(self, shape: object, dtype: DType = ...) -> BackendArray:
        raise NotImplementedError
    def isfinite(self, x: object) -> BackendArray:
        raise NotImplementedError
    def issubdtype(self, arg1: object, arg2: object) -> bool:
        raise NotImplementedError
    def iinfo(self, dtype: object) -> np.iinfo[np.integer]:
        raise NotImplementedError
    def rint(self, x: object) -> BackendArray:
        raise NotImplementedError
    def sign(self, x: object) -> BackendArray:
        raise NotImplementedError
    def arange(self, *args: object, **kwargs: object) -> BackendArray:
        raise NotImplementedError
    def floor(self, x: object) -> BackendArray:
        raise NotImplementedError
    def ceil(self, x: object) -> BackendArray:
        raise NotImplementedError
    def round(self, x: object) -> BackendArray:
        raise NotImplementedError
    def abs(self, x: object) -> BackendArray:
        raise NotImplementedError
    def sqrt(self, x: object) -> BackendArray:
        raise NotImplementedError
    def sum(self, a: object, axis: object = ..., keepdims: bool = ...) -> BackendArray:
        raise NotImplementedError
    def mean(self, a: object, axis: object = ..., keepdims: bool = ...) -> BackendArray:
        raise NotImplementedError
    def max(self, a: object, axis: int | None = ...) -> BackendArray:
        raise NotImplementedError
    def min(self, a: object, axis: int | None = ...) -> BackendArray:
        raise NotImplementedError
    def percentile(self, a: object, q: object, axis: object = ...) -> BackendArray:
        raise NotImplementedError


ArrayT = TypeVar("ArrayT", np.ndarray, BackendArray)
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.callable.function_contracts import artifact_inputs

from openhcs.processing.backends.processors.method_axes import (
    SpatialBinMethod,
    StackProjectionMethod,
)


def require_stack(ops: ArrayLibrary, array: ArrayT, name: str = "input") -> None:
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


def weight_mask_extent(shape: Sequence[int]) -> tuple[int, int]:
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
) -> BackendArray:
    """Weights ramping linearly from 0 at the edges to 1 inside the margin.

    ``ramp_endpoint`` states whether each edge ramp reaches 1 on its last
    margin pixel (torch and TensorFlow) or stops one step short (NumPy, CuPy,
    JAX).
    """

    def axis_weights(length: int) -> BackendArray:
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


def apply_mask(ops: ArrayLibrary, image: ArrayT, mask: ArrayT) -> ArrayT:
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


def max_projection(ops: ArrayLibrary, stack: ArrayT) -> ArrayT:
    """Maximum over the leading axis, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.max(stack, 0))


def mean_projection(ops: ArrayLibrary, stack: ArrayT) -> ArrayT:
    """Mean over the leading axis in the input dtype, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.astype(ops.mean(stack, 0), stack.dtype))


def min_projection(ops: ArrayLibrary, stack: ArrayT) -> ArrayT:
    """Minimum over the leading axis, shaped ``(1, Y, X)``."""

    require_stack(ops, stack)
    return ops.prepend_axis(ops.min(stack, 0))


def create_projection(ops: ArrayLibrary, stack: ArrayT, method: Enum) -> ArrayT:
    """Project a stack with the method's projection.

    ``method`` is any enum whose values name ``StackProjectionMethod`` members.
    """

    require_stack(ops, stack)
    resolved = StackProjectionMethod(method.value)
    return ops.prepend_axis(resolved.reduce_axis0(ops, stack))


# ----- spatial binning (NumPy-compatible libraries) -----


def _require_bin_size(bin_size: int) -> None:
    if bin_size <= 0:
        raise ValueError("bin_size must be positive")


def spatial_bin_2d(ops: ArrayLibrary, stack: ArrayT, bin_size: int, method: SpatialBinMethod) -> ArrayT:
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
    binned = SpatialBinMethod(method.value).reduce(ops, blocks, (2, 4))
    return ops.astype(binned, stack.dtype)


def spatial_bin_3d(ops: ArrayLibrary, stack: ArrayT, bin_size: int, method: SpatialBinMethod) -> ArrayT:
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
    binned = SpatialBinMethod(method.value).reduce(ops, blocks, (1, 3, 5))
    return ops.astype(binned, stack.dtype)


# ----- cropping, equalization, normalization (NumPy-compatible libraries) -----


def crop(
    ops: ArrayLibrary,
    image: ArrayT,
    start_x: int,
    start_y: int,
    start_z: int,
    width: int,
    height: int,
    depth: int,
) -> ArrayT:
    """Return the ``(depth, height, width)`` substack at the start coordinates."""

    require_stack(ops, image)
    if min(width, height, depth) <= 0:
        raise ValueError(
            "Crop dimensions must be positive: "
            f"width={width}, height={height}, depth={depth}"
        )
    if min(start_x, start_y, start_z) < 0:
        raise ValueError(
            "Start coordinates must be non-negative: "
            f"start_x={start_x}, start_y={start_y}, start_z={start_z}"
        )
    input_depth, input_height, input_width = image.shape
    end_x, end_y, end_z = start_x + width, start_y + height, start_z + depth
    if any(
        end > bound
        for end, bound in (
            (end_x, input_width),
            (end_y, input_height),
            (end_z, input_depth),
        )
    ):
        raise ValueError(
            "Crop region extends beyond image bounds. "
            f"Image shape: {image.shape}, "
            f"Crop region: ({start_z}:{end_z}, {start_y}:{end_y}, {start_x}:{end_x})"
        )
    return image[start_z:end_z, start_y:end_y, start_x:end_x]


def stack_equalize_histogram(ops: ArrayLibrary, stack: ArrayT, bins: int, range_min: float, range_max: float) -> ArrayT:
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
    stack: ArrayT,
    bins: int,
    range_min: float,
    range_max: float,
    *,
    flatten: Callable[[ArrayT], ArrayT],
    histogram: Callable[[ArrayT], ArrayT],
    cumsum: Callable[[ArrayT], ArrayT],
    normalize_cdf: Callable[[ArrayT, DType], ArrayT],
    bin_indices: Callable[[ArrayT, float, float, int], ArrayT],
    gather: Callable[[ArrayT, ArrayT], ArrayT],
    reshape: Callable[[ArrayT, tuple[int, ...]], ArrayT],
    finalize: Callable[[ArrayT, DType], ArrayT],
) -> ArrayT:
    """Equalize a 3D stack via a normalized global CDF lookup table."""

    require_stack(ops, stack)
    input_dtype = stack.dtype
    flat_stack = flatten(stack)
    cdf = normalize_cdf(cumsum(histogram(flat_stack)), input_dtype)
    indices = bin_indices(flat_stack, range_min, range_max, bins)
    return finalize(reshape(gather(cdf, indices), stack.shape), input_dtype)


def dtype_target_range(dtype: npt.DTypeLike) -> tuple[float, float]:
    """The natural intensity range of ``dtype``: integer limits, or [0, 1]."""

    np_dtype = np.dtype(dtype)
    if np.issubdtype(np_dtype, np.integer):
        limits = np.iinfo(np.zeros((), dtype=np_dtype))
        return limits.min, limits.max
    if np_dtype in (np.float16, np.float32, np.float64):
        return 0.0, 1.0
    return 0, 65535


def stretch_percentile_range(
    array: ArrayT,
    p_low: ArrayT | float,
    p_high: ArrayT | float,
    target_min: float,
    target_max: float,
    *,
    ones_like: Callable[[ArrayT], ArrayT],
    clip: Callable[[ArrayT, ArrayT | float, ArrayT | float], ArrayT],
) -> ArrayT:
    """Linearly stretch values clipped to ``[p_low, p_high]`` into ``[target_min, target_max]``."""
    if p_high == p_low:
        return ones_like(array) * target_min
    clipped = clip(array, p_low, p_high)
    return (clipped - p_low) * (target_max - target_min) / (p_high - p_low) + target_min


def percentile_normalize_planes(
    ops: ArrayLibrary,
    image: ArrayT,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
    *,
    output_dtype: npt.DTypeLike | None = None,
    clip_range: tuple[float, float] | None = None,
) -> ArrayT:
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
    stack: ArrayT,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
    *,
    output_dtype: npt.DTypeLike | None = None,
) -> ArrayT:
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
    image: ArrayT,
    selem_radius: int,
    downsample_factor: int,
    *,
    downsample: Callable[[ArrayT, tuple[int, int]], ArrayT],
    build_selem: Callable[[int], ArrayT],
    white_tophat: Callable[[ArrayT, ArrayT], ArrayT],
    upsample: Callable[[ArrayT, tuple[int, int]], ArrayT],
    subtract_background: Callable[[ArrayT, ArrayT], ArrayT],
    stack_planes: Callable[[list[ArrayT]], ArrayT],
) -> ArrayT:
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
        background_large = upsample(image_small - tophat_small, (plane.shape[0], plane.shape[1]))
        planes.append(subtract_background(plane, background_large))
    return stack_planes(planes)


def sharpen_planes(
    ops: ArrayLibrary,
    image: ArrayT,
    radius: float,
    amount: float,
    *,
    blur_plane: Callable[[ArrayT, float], ArrayT],
    clip: Callable[[ArrayT, ArrayT | float, ArrayT | float], ArrayT],
    min_max: Callable[[ArrayT], tuple[ArrayT, ArrayT]],
    stack_planes: Callable[[list[ArrayT]], ArrayT],
    cast_result: Callable[[ArrayT, npt.DTypeLike], ArrayT],
    rescale_plane: Callable[[ArrayT], ArrayT] | None = None,
) -> ArrayT:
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


def weighted_composite(ops: ArrayLibrary, stack: ArrayT, normalized_weights: Sequence[float]) -> ArrayT:
    """Float32 weighted sum of the planes, shaped ``(1, Y, X)``, in the input dtype."""

    require_stack(ops, stack)
    count = stack.shape[0]
    plane_weights = ops.astype(
        ops.array_module.asarray(normalized_weights), np.float32
    ).reshape(count, 1, 1)
    weighted = ops.astype(stack, np.float32) * plane_weights
    return ops.astype(ops.prepend_axis(ops.sum(weighted, 0)), stack.dtype)


_MASK_ARTIFACT_INPUT = ArtifactSpec.input(
    "mask", ImageArtifactType, parameter_name="mask"
)


@dataclass(frozen=True, slots=True)
class StackProcessorOps:
    """Binds shared stack operations onto one backend processor module."""

    ops: ArrayLibrary
    module_name: str
    memory_decorator: Callable[..., Callable[..., BackendArray]]
    array_type: object

    def _publish(
        self,
        name: str,
        func: Callable[..., BackendArray],
        *,
        annotations: dict[str, object],
        decorate: bool = True,
        extra_decorators: tuple[Callable[..., Callable[..., BackendArray]], ...] = (),
    ) -> Callable[..., BackendArray]:
        func.__name__ = name
        func.__module__ = self.module_name
        func.__qualname__ = name
        func.__annotations__ = annotations
        wrapped: Callable[..., BackendArray] = func
        if decorate:
            wrapped = self.memory_decorator(wrapped)
        for decorator in extra_decorators:
            wrapped = decorator(wrapped)
        return wrapped

    def create_linear_weight_mask(
        self, *, ramp_endpoint: bool = False, decorate: bool = True
    ) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(height: int, width: int, margin_ratio: float = 0.1):
            """Create a 2D weight mask ramping linearly from 0 at edges to 1 in the center."""
            return linear_weight_mask(
                ops, height, width, margin_ratio, ramp_endpoint=ramp_endpoint
            )

        return self._publish(
            "create_linear_weight_mask",
            _op,
            annotations={
                "height": int,
                "width": int,
                "margin_ratio": float,
                "return": self.array_type,
            },
            decorate=decorate,
        )

    def create_weight_mask(
        self,
        linear_mask_fn: Callable[..., BackendArray],
        *,
        decorate: bool = True,
    ) -> Callable[..., BackendArray]:
        def _op(shape: tuple[int, int], margin_ratio: float = 0.1):
            """Create a 2D weight mask for blending images."""
            return linear_mask_fn(*weight_mask_extent(shape), margin_ratio)

        return self._publish(
            "create_weight_mask",
            _op,
            annotations={
                "shape": tuple[int, int],
                "margin_ratio": float,
                "return": self.array_type,
            },
            decorate=decorate,
        )

    def apply_mask(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(image, mask):
            """Apply a 2D or 3D mask to a 3D image stack."""
            return apply_mask(ops, image, mask)

        return self._publish(
            "apply_mask",
            _op,
            annotations={
                "image": self.array_type,
                "mask": self.array_type,
                "return": self.array_type,
            },
            extra_decorators=(artifact_inputs(_MASK_ARTIFACT_INPUT),),
        )

    def max_projection(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(stack):
            """Create a maximum intensity projection of shape (1, Y, X) from a Z-stack."""
            return max_projection(ops, stack)

        return self._publish(
            "max_projection",
            _op,
            annotations={"stack": self.array_type, "return": self.array_type},
        )

    def mean_projection(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(stack):
            """Create a mean intensity projection of shape (1, Y, X) from a Z-stack."""
            return mean_projection(ops, stack)

        return self._publish(
            "mean_projection",
            _op,
            annotations={"stack": self.array_type, "return": self.array_type},
        )

    def create_projection(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(stack, method: StackProjectionMethod = StackProjectionMethod.MAX):
            """Create a projection from a stack using the specified method."""
            return create_projection(ops, stack, method)

        return self._publish(
            "create_projection",
            _op,
            annotations={
                "stack": self.array_type,
                "method": StackProjectionMethod,
                "return": self.array_type,
            },
        )

    def spatial_bin_2d(
        self, *, method_type: object = SpatialBinMethod
    ) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(
            stack, bin_size: int = 2, method: SpatialBinMethod = SpatialBinMethod.MEAN
        ):
            """Apply 2D spatial binning to each slice in the stack."""
            return spatial_bin_2d(ops, stack, bin_size, method)

        return self._publish(
            "spatial_bin_2d",
            _op,
            annotations={
                "stack": self.array_type,
                "bin_size": int,
                "method": method_type,
                "return": self.array_type,
            },
        )

    def spatial_bin_3d(
        self, *, method_type: object = SpatialBinMethod
    ) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(
            stack, bin_size: int = 2, method: SpatialBinMethod = SpatialBinMethod.MEAN
        ):
            """Apply 3D spatial binning to the entire stack."""
            return spatial_bin_3d(ops, stack, bin_size, method)

        return self._publish(
            "spatial_bin_3d",
            _op,
            annotations={
                "stack": self.array_type,
                "bin_size": int,
                "method": method_type,
                "return": self.array_type,
            },
        )

    def stack_equalize_histogram(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(
            stack,
            bins: int = 65536,
            range_min: float = 0.0,
            range_max: float = 65535.0,
        ):
            """Apply global histogram equalization across an entire 3D stack."""
            return stack_equalize_histogram(ops, stack, bins, range_min, range_max)

        return self._publish(
            "stack_equalize_histogram",
            _op,
            annotations={
                "stack": self.array_type,
                "bins": int,
                "range_min": float,
                "range_max": float,
                "return": self.array_type,
            },
        )

    def crop(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(
            input_image,
            start_x: int = 0,
            start_y: int = 0,
            start_z: int = 0,
            width: int = 1,
            height: int = 1,
            depth: int = 1,
        ):
            """Crop a (depth, height, width) substack out of a 3D image stack."""
            return crop(
                ops, input_image, start_x, start_y, start_z, width, height, depth
            )

        return self._publish(
            "crop",
            _op,
            annotations={
                "input_image": self.array_type,
                "start_x": int,
                "start_y": int,
                "start_z": int,
                "width": int,
                "height": int,
                "depth": int,
                "return": self.array_type,
            },
        )

    def create_composite(self) -> Callable[..., BackendArray]:
        ops = self.ops

        def _op(stack, weights: list[float] | None = None):
            """Create a weighted composite image of shape (1, Y, X) from a 3D stack."""
            require_stack(ops, stack)
            normalized_weights = (
                equal_composite_weights(stack.shape[0])
                if weights is None
                else normalize_composite_weights(weights, stack.shape[0])
            )
            return weighted_composite(ops, stack, normalized_weights)

        return self._publish(
            "create_composite",
            _op,
            annotations={
                "stack": self.array_type,
                "weights": list[float] | None,
                "return": self.array_type,
            },
        )

    def percentile_normalize(
        self,
        *,
        output_dtype: npt.DTypeLike | None = None,
        clip_range: tuple[float, float] | None = None,
        impl: Callable[..., BackendArray] | None = None,
    ) -> Callable[..., BackendArray]:
        ops = self.ops
        runner = impl or (
            lambda image, low_p, high_p, lo, hi: percentile_normalize_planes(
                ops,
                image,
                low_p,
                high_p,
                lo,
                hi,
                output_dtype=output_dtype,
                clip_range=clip_range,
            )
        )

        def _op(
            image,
            low_percentile: float = 1.0,
            high_percentile: float = 99.0,
            target_min: float = 0.0,
            target_max: float = 65535.0,
        ):
            """Normalize each plane independently using percentile contrast stretching."""
            require_stack(ops, image)
            return runner(image, low_percentile, high_percentile, target_min, target_max)

        return self._publish(
            "percentile_normalize",
            _op,
            annotations={
                "image": self.array_type,
                "low_percentile": float,
                "high_percentile": float,
                "target_min": float,
                "target_max": float,
                "return": self.array_type,
            },
        )

    def stack_percentile_normalize(
        self,
        *,
        output_dtype: npt.DTypeLike | None = None,
        impl: Callable[..., BackendArray] | None = None,
    ) -> Callable[..., BackendArray]:
        ops = self.ops
        runner = impl or (
            lambda stack, low_p, high_p, lo, hi: percentile_normalize_stack(
                ops, stack, low_p, high_p, lo, hi, output_dtype=output_dtype
            )
        )

        def _op(
            stack,
            low_percentile: float = 1.0,
            high_percentile: float = 99.0,
            target_min: float = 0.0,
            target_max: float = 65535.0,
        ):
            """Normalize a 3D stack using global percentile contrast stretching."""
            require_stack(ops, stack)
            return runner(stack, low_percentile, high_percentile, target_min, target_max)

        return self._publish(
            "stack_percentile_normalize",
            _op,
            annotations={
                "stack": self.array_type,
                "low_percentile": float,
                "high_percentile": float,
                "target_min": float,
                "target_max": float,
                "return": self.array_type,
            },
        )
