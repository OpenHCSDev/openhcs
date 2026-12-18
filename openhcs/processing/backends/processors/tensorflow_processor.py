"""TensorFlow processor registrations.

Shared operations are written once in ``image_stack_operations``; this module
registers them for TensorFlow and holds the TensorFlow-specific algorithms.
"""
from __future__ import annotations

from arraybridge.libraries import DType
from openhcs.processing.backends.processors.image_stack_operations import BackendArray


from typing import List, Optional

from arraybridge import MemoryType
from arraypipe.memory import tensorflow as tensorflow_func
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.processors import image_stack_operations as operations

tf = optional_import_placeholder("tensorflow")

OPERATIONS = MemoryType.TENSORFLOW.library
_SHARED = operations.StackProcessorOps(OPERATIONS, __name__, tensorflow_func, tf.Tensor)

create_linear_weight_mask = _SHARED.create_linear_weight_mask(ramp_endpoint=True)


def _gaussian_blur(image: tf.Tensor, sigma: float) -> tf.Tensor:
    """
    Apply Gaussian blur to a 2D image.

    Args:
        image: 2D TensorFlow tensor of shape (H, W)
        sigma: Standard deviation of the Gaussian kernel

    Returns:
        Blurred 2D TensorFlow tensor of shape (H, W)
    """
    # Calculate kernel size based on sigma
    kernel_size = max(3, int(2 * 4 * sigma + 1))
    if kernel_size % 2 == 0:
        kernel_size += 1  # Ensure odd kernel size

    # Add batch and channel dimensions for tf.image.gaussian_blur
    img = tf.expand_dims(tf.expand_dims(image, 0), -1)

    # Apply Gaussian blur
    blurred = tf.image.gaussian_blur(img, [kernel_size, kernel_size], sigma, "REFLECT")

    # Remove batch and channel dimensions
    return tf.squeeze(blurred)


@tensorflow_func
def sharpen(
    image: tf.Tensor, radius: float = 1.0, amount: float = 1.0
) -> tf.Tensor:
    """
    Sharpen a 3D image using unsharp masking.

    This applies sharpening to each Z-slice independently.

    Args:
        image: 3D TensorFlow tensor of shape (Z, Y, X)
        radius: Radius of Gaussian blur
        amount: Sharpening strength

    Returns:
        Sharpened 3D TensorFlow tensor of shape (Z, Y, X)
    """
    def _cast_sharpened(result: BackendArray, dtype: DType) -> BackendArray:
        if dtype == tf.uint16:
            return tf.cast(tf.clip_by_value(result, 0, 65535), tf.uint16)
        return tf.cast(result, dtype)

    return operations.sharpen_planes(
        OPERATIONS,
        image,
        radius,
        amount,
        blur_plane=lambda plane, sigma: _gaussian_blur(plane, sigma=sigma),
        clip=tf.clip_by_value,
        min_max=lambda plane: (tf.reduce_min(plane), tf.reduce_max(plane)),
        stack_planes=lambda planes: tf.stack(planes, axis=0),
        cast_result=_cast_sharpened,
    )


def _sorted_percentiles(
    tensor: tf.Tensor, low_percentile: float, high_percentile: float
) -> tuple[tf.Tensor, tf.Tensor]:
    """Compute low/high percentile values via flat sorting."""
    flat = tf.reshape(tensor, [-1])
    sorted_vals = tf.sort(flat)
    size = tf.cast(tf.size(flat), tf.float32)
    low_idx = tf.cast(tf.math.floor(size * low_percentile / 100.0), tf.int32)
    high_idx = tf.cast(tf.math.floor(size * high_percentile / 100.0), tf.int32)
    return sorted_vals[low_idx], sorted_vals[high_idx]


def _tf_percentile_planes(
    image: BackendArray,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
) -> BackendArray:
    planes = [
        operations.stretch_percentile_range(
            image[z],
            *_sorted_percentiles(image[z], low_percentile, high_percentile),
            target_min,
            target_max,
            ones_like=lambda plane: tf.ones_like(plane, dtype=tf.float32),
            clip=lambda plane, lo, hi: tf.clip_by_value(tf.cast(plane, tf.float32), lo, hi),
        )
        for z in range(image.shape[0])
    ]
    return tf.cast(tf.clip_by_value(tf.stack(planes, axis=0), 0, 65535), tf.uint16)


def _tf_percentile_stack(
    stack: BackendArray,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
) -> BackendArray:
    try:
        import tensorflow_probability as tfp

        p_low = tf.cast(tfp.stats.percentile(stack, low_percentile), tf.float32)
        p_high = tf.cast(tfp.stats.percentile(stack, high_percentile), tf.float32)
    except ImportError:
        raw_low, raw_high = _sorted_percentiles(stack, low_percentile, high_percentile)
        p_low, p_high = tf.cast(raw_low, tf.float32), tf.cast(raw_high, tf.float32)

    return tf.cast(
        operations.stretch_percentile_range(
            stack,
            p_low,
            p_high,
            target_min,
            target_max,
            ones_like=lambda arr: tf.ones_like(arr, dtype=tf.float32),
            clip=lambda arr, lo, hi: tf.clip_by_value(tf.cast(arr, tf.float32), lo, hi),
        ),
        tf.uint16,
    )


percentile_normalize = _SHARED.percentile_normalize(impl=_tf_percentile_planes)
stack_percentile_normalize = _SHARED.stack_percentile_normalize(impl=_tf_percentile_stack)


@tensorflow_func
def create_composite(
    images: List["tf.Tensor"], weights: Optional[List[float]] = None
) -> tf.Tensor:
    """
    Create a composite image from multiple 3D arrays.

    Args:
        images: List of 3D TensorFlow tensors, each of shape (Z, Y, X)
        weights: List of weights for each image. If None, equal weights are used.

    Returns:
        Composite 3D TensorFlow tensor of shape (Z, Y, X)
    """
    if not isinstance(images, list):
        raise TypeError("images must be a list of TensorFlow tensors")
    if not images:
        raise ValueError("images list cannot be empty")
    for i, img in enumerate(images):
        operations.require_stack(OPERATIONS, img, f"images[{i}]")
        if img.shape != images[0].shape:
            raise ValueError(
                f"All images must have the same shape. "
                f"images[0] has shape {images[0].shape}, "
                f"images[{i}] has shape {img.shape}"
            )
    if weights is None:
        normalized_weights = operations.equal_composite_weights(len(images))
    else:
        if not isinstance(weights, list):
            raise TypeError("weights must be a list of values")
        padded = (weights + [0.0] * len(images))[: len(images)]
        normalized_weights = operations.normalize_composite_weights(padded, len(images))

    dtype = images[0].dtype
    composite = tf.zeros(images[0].shape, dtype=tf.float32)
    for image, weight in zip(images, normalized_weights):
        if weight > 0.0:
            composite += tf.cast(image, tf.float32) * weight

    if OPERATIONS.dtype_name(dtype) in operations.CLAMPED_INTEGER_DTYPES:
        return tf.cast(tf.clip_by_value(composite, 0, dtype.max), dtype)
    return tf.cast(composite, dtype)


apply_mask = _SHARED.apply_mask()
create_weight_mask = _SHARED.create_weight_mask(create_linear_weight_mask)
max_projection = _SHARED.max_projection()
mean_projection = _SHARED.mean_projection()


@tensorflow_func
def stack_equalize_histogram(
    stack: tf.Tensor,
    bins: int = 65536,
    range_min: float = 0.0,
    range_max: float = 65535.0,
) -> tf.Tensor:
    """
    Apply histogram equalization to an entire stack.

    This ensures consistent contrast enhancement across all Z-slices by
    computing a global histogram across the entire stack.

    Args:
        stack: 3D TensorFlow tensor of shape (Z, Y, X)
        bins: Number of bins for histogram computation
        range_min: Minimum value for histogram range
        range_max: Maximum value for histogram range

    Returns:
        Equalized 3D TensorFlow tensor of shape (Z, Y, X)
    """
    def _normalize_cdf(cdf: BackendArray, input_dtype: DType) -> BackendArray:
        if tf.reduce_max(cdf) <= 0:
            return cdf
        scale = (
            float(tf.dtypes.as_dtype(input_dtype).max)
            if OPERATIONS.dtype_name(input_dtype) in operations.CLAMPED_INTEGER_DTYPES
            else 1.0
        )
        return scale * cdf / tf.cast(cdf[-1], tf.float32)

    return operations.equalize_histogram_lut(
        OPERATIONS,
        stack,
        bins,
        range_min,
        range_max,
        flatten=lambda s: tf.reshape(tf.cast(s, tf.float32), [-1]),
        histogram=lambda flat: tf.histogram_fixed_width(
            flat, [range_min, range_max], nbins=bins
        ),
        cumsum=tf.cumsum,
        normalize_cdf=_normalize_cdf,
        bin_indices=lambda flat, lo, hi, n: tf.cast(
            tf.clip_by_value(tf.math.floor((flat - lo) / (hi - lo) * n), 0, n - 1),
            tf.int32,
        ),
        gather=tf.gather,
        reshape=tf.reshape,
        finalize=tf.cast,
    )


create_projection = _SHARED.create_projection()


@tensorflow_func
def tophat(
    image: tf.Tensor, selem_radius: int = 50, downsample_factor: int = 4
) -> tf.Tensor:
    """
    Apply white top-hat filter to a 3D image for background removal.

    This applies the filter to each Z-slice independently using TensorFlow's
    native operations.

    Args:
        image: 3D TensorFlow tensor of shape (Z, Y, X)
        selem_radius: Radius of the structuring element disk
        downsample_factor: Factor by which to downsample the image for processing

    Returns:
        Filtered 3D TensorFlow tensor of shape (Z, Y, X)
    """
    def _resize_2d(plane: BackendArray, size: tuple[int, int]) -> BackendArray:
        plane_4d = tf.expand_dims(tf.expand_dims(tf.cast(plane, tf.float32), 0), -1)
        return tf.squeeze(
            tf.image.resize(plane_4d, size, method=tf.image.ResizeMethod.BILINEAR),
            axis=[0, -1],
        )

    def _build_selem(radius: int) -> tuple[BackendArray, BackendArray, list[list[int]]]:
        small_radius = max(1, radius)
        grid_size = 2 * small_radius + 1
        axis_range = tf.range(-small_radius, small_radius + 1, dtype=tf.float32)
        y_grid, x_grid = tf.meshgrid(axis_range, axis_range)
        small_mask = tf.cast(
            tf.sqrt(tf.square(y_grid) + tf.square(x_grid)) <= small_radius,
            tf.float32,
        )
        mask_expanded = tf.reshape(small_mask, [grid_size, grid_size, 1, 1])
        paddings = [[0, 0], [small_radius, small_radius], [small_radius, small_radius], [0, 0]]
        return mask_expanded, 1.0 - mask_expanded, paddings

    def _white_tophat(image_small: BackendArray, selem: tuple[BackendArray, BackendArray, list[list[int]]]) -> BackendArray:
        mask_kernel, mask_complement, paddings = selem
        large_neg = tf.constant(-1e9, dtype=tf.float32)

        def _depthwise(tensor_4d: BackendArray, *, add_outside_penalty: bool) -> BackendArray:
            padded = tf.pad(tensor_4d, paddings, mode="SYMMETRIC")
            if add_outside_penalty:
                padded = padded + mask_complement * large_neg
            return tf.nn.depthwise_conv2d(
                padded, mask_kernel, strides=[1, 1, 1, 1], padding="VALID"
            )

        neg_small_4d = -tf.expand_dims(tf.expand_dims(image_small, 0), -1)
        eroded = -_depthwise(neg_small_4d, add_outside_penalty=True)
        opened = tf.squeeze(_depthwise(eroded, add_outside_penalty=False), axis=[0, -1])
        return image_small - opened

    return operations.tophat_planes(
        OPERATIONS,
        image,
        selem_radius,
        downsample_factor,
        downsample=_resize_2d,
        build_selem=_build_selem,
        white_tophat=_white_tophat,
        upsample=_resize_2d,
        subtract_background=lambda plane, bg: tf.cast(
            tf.maximum(tf.cast(plane, tf.float32) - bg, 0.0), plane.dtype
        ),
        stack_planes=lambda planes: tf.stack(planes, axis=0),
    )
