"""JAX processor registrations.

Shared operations are written once in ``image_stack_operations``; this module
registers them for JAX and holds the JAX-specific algorithms.
"""
from __future__ import annotations

from collections.abc import Callable
from arraybridge.libraries import DType
from openhcs.processing.backends.processors.image_stack_operations import BackendArray



from arraybridge import MemoryType
from arraypipe.memory import jax as jax_func
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.processors import image_stack_operations as operations

jax = optional_import_placeholder("jax")
jnp = optional_import_placeholder("jax.numpy")
lax = optional_import_placeholder("jax.lax")

OPERATIONS = MemoryType.JAX.library
_SHARED = operations.StackProcessorOps(OPERATIONS, __name__, jax_func, jnp.ndarray)

create_linear_weight_mask = _SHARED.create_linear_weight_mask(ramp_endpoint=False)


@jax_func
def _gaussian_kernel(sigma: float, kernel_size: int) -> jnp.ndarray:
    """
    Create a 2D Gaussian kernel.

    Args:
        sigma: Standard deviation of the Gaussian kernel
        kernel_size: Size of the kernel (must be odd)

    Returns:
        2D JAX array of shape (kernel_size, kernel_size)
    """
    # Ensure kernel_size is odd
    if kernel_size % 2 == 0:
        kernel_size += 1

    # Create 1D Gaussian kernel
    x = jnp.arange(-(kernel_size // 2), kernel_size // 2 + 1, dtype=jnp.float32)
    kernel_1d = jnp.exp(-0.5 * (x / sigma) ** 2)
    kernel_1d = kernel_1d / jnp.sum(kernel_1d)

    # Create 2D Gaussian kernel
    kernel_2d = jnp.outer(kernel_1d, kernel_1d)

    return kernel_2d


@jax_func
def _gaussian_blur(image: jnp.ndarray, sigma: float) -> jnp.ndarray:
    """
    Apply Gaussian blur to a 2D image.

    Args:
        image: 2D JAX array of shape (H, W)
        sigma: Standard deviation of the Gaussian kernel

    Returns:
        Blurred 2D JAX array of shape (H, W)
    """
    # Calculate kernel size based on sigma
    kernel_size = max(3, int(2 * 4 * sigma + 1))

    # Create Gaussian kernel
    kernel = _gaussian_kernel(sigma, kernel_size)

    # Pad the image for convolution
    pad_size = kernel_size // 2
    padded = jnp.pad(
        image, ((pad_size, pad_size), (pad_size, pad_size)), mode="reflect"
    )

    # Apply convolution
    # JAX doesn't have a direct 2D convolution function for arbitrary kernels
    # We'll use lax.conv_general_dilated with appropriate parameters

    # Reshape inputs for lax.conv_general_dilated
    kernel_reshaped = kernel.reshape(kernel_size, kernel_size, 1, 1)
    padded_reshaped = padded.reshape(1, padded.shape[0], padded.shape[1], 1)

    # Apply convolution
    result = lax.conv_general_dilated(
        padded_reshaped,
        kernel_reshaped,
        window_strides=(1, 1),
        padding="VALID",
        dimension_numbers=("NHWC", "HWIO", "NHWC"),
    )

    # Reshape back to 2D
    return result[0, :, :, 0]


@jax_func
def sharpen(
    image: jnp.ndarray, radius: float = 1.0, amount: float = 1.0
) -> jnp.ndarray:
    """
    Sharpen a 3D image using unsharp masking.

    This applies sharpening to each Z-slice independently.

    Args:
        image: 3D JAX array of shape (Z, Y, X)
        radius: Radius of Gaussian blur
        amount: Sharpening strength

    Returns:
        Sharpened 3D JAX array of shape (Z, Y, X)
    """
    def _cast_sharpened(result: BackendArray, dtype: DType) -> BackendArray:
        if jnp.issubdtype(dtype, jnp.integer):
            return jnp.clip(result, 0, 65535).astype(jnp.uint16)
        return result.astype(dtype)

    return operations.sharpen_planes(
        OPERATIONS,
        image,
        radius,
        amount,
        blur_plane=lambda plane, sigma: _gaussian_blur(plane, sigma=sigma),
        clip=jnp.clip,
        min_max=lambda plane: (jnp.min(plane), jnp.max(plane)),
        stack_planes=lambda planes: jnp.stack(planes, axis=0),
        cast_result=_cast_sharpened,
    )


percentile_normalize = _SHARED.percentile_normalize(
    output_dtype=jnp.uint16, clip_range=(0.0, 65535.0)
)
stack_percentile_normalize = _SHARED.stack_percentile_normalize(output_dtype=jnp.uint16)


create_composite = _SHARED.create_composite()
apply_mask = _SHARED.apply_mask()
create_weight_mask = _SHARED.create_weight_mask(create_linear_weight_mask)
max_projection = _SHARED.max_projection()
mean_projection = _SHARED.mean_projection()


@jax_func
def stack_equalize_histogram(
    stack: jnp.ndarray,
    bins: int = 65536,
    range_min: float = 0.0,
    range_max: float = 65535.0,
) -> jnp.ndarray:
    """
    Apply histogram equalization to an entire stack.

    This ensures consistent contrast enhancement across all Z-slices by
    computing a global histogram across the entire stack.

    Args:
        stack: 3D JAX array of shape (Z, Y, X)
        bins: Number of bins for histogram computation
        range_min: Minimum value for histogram range
        range_max: Maximum value for histogram range

    Returns:
        Equalized 3D JAX array of shape (Z, Y, X)
    """
    def _normalize_cdf(cdf: BackendArray, input_dtype: DType) -> BackendArray:
        cdf_max = jnp.max(cdf)
        scale = float(jnp.iinfo(input_dtype).max) if jnp.issubdtype(input_dtype, jnp.integer) else 1.0
        return jax.lax.cond(cdf_max > 0, lambda x: scale * x / cdf_max, lambda x: x, cdf)

    def _finalize(equalized: BackendArray, input_dtype: DType) -> BackendArray:
        if jnp.issubdtype(input_dtype, jnp.integer):
            info = jnp.iinfo(input_dtype)
            return jnp.clip(equalized, info.min, info.max).astype(input_dtype)
        return equalized.astype(input_dtype)

    return operations.equalize_histogram_lut(
        OPERATIONS,
        stack,
        bins,
        range_min,
        range_max,
        flatten=lambda s: s.flatten(),
        histogram=lambda flat: jnp.histogram(flat, bins=bins, range=(range_min, range_max))[0],
        cumsum=jnp.cumsum,
        normalize_cdf=_normalize_cdf,
        bin_indices=lambda flat, lo, hi, n: jnp.clip(
            jnp.floor((flat - lo) / ((hi - lo) / n)).astype(jnp.int32), 0, n - 1
        ),
        gather=jnp.take,
        reshape=lambda flat, shape: flat.reshape(shape),
        finalize=_finalize,
    )


create_projection = _SHARED.create_projection()


@jax_func
def tophat(
    image: jnp.ndarray, selem_radius: int = 50, downsample_factor: int = 4
) -> jnp.ndarray:
    """
    Apply white top-hat filter to a 3D image for background removal.

    This applies the filter to each Z-slice independently using JAX's
    native operations.

    Args:
        image: 3D JAX array of shape (Z, Y, X)
        selem_radius: Radius of the structuring element disk
        downsample_factor: Factor by which to downsample the image for processing

    Returns:
        Filtered 3D JAX array of shape (Z, Y, X)
    """
    def _build_selem(radius: int) -> BackendArray:
        small_radius = max(1, radius)
        axis = jnp.arange(-small_radius, small_radius + 1)
        grid_y, grid_x = jnp.meshgrid(axis, axis, indexing="ij")
        return ((grid_x**2 + grid_y**2) <= small_radius**2).astype(jnp.float32)

    def _white_tophat(image_small: BackendArray, small_selem: BackendArray) -> BackendArray:
        pad_size = small_selem.shape[0] // 2
        window = 2 * pad_size + 1
        new_h, new_w = image_small.shape

        def morph_filter(source: BackendArray, fill_value: BackendArray, reducer: Callable[..., BackendArray]) -> BackendArray:
            padded = jnp.pad(source, pad_size, mode="reflect")
            filtered = jnp.zeros_like(source)
            for y in range(new_h):
                for x in range(new_w):
                    neighborhood = padded[y : y + window, x : x + window]
                    filtered = filtered.at[y, x].set(
                        reducer(jnp.where(small_selem, neighborhood, fill_value))
                    )
            return filtered

        eroded = morph_filter(image_small, jnp.inf, jnp.min)
        opened = morph_filter(eroded, -jnp.inf, jnp.max)
        return image_small - opened

    def _upsample(background_small: BackendArray, target_shape: tuple[int, int]) -> BackendArray:
        background_large = jnp.repeat(
            jnp.repeat(background_small, downsample_factor, axis=0),
            downsample_factor,
            axis=1,
        )
        return background_large[: target_shape[0], : target_shape[1]]

    return operations.tophat_planes(
        OPERATIONS,
        image,
        selem_radius,
        downsample_factor,
        downsample=lambda plane, shape: jnp.mean(
            plane.astype(jnp.float32).reshape(
                shape[0], downsample_factor, shape[1], downsample_factor
            ),
            axis=(1, 3),
        ),
        build_selem=_build_selem,
        white_tophat=_white_tophat,
        upsample=_upsample,
        subtract_background=lambda plane, bg: jnp.maximum(
            plane.astype(jnp.float32) - bg, 0
        ).astype(plane.dtype),
        stack_planes=lambda planes: jnp.stack(planes, axis=0),
    )
