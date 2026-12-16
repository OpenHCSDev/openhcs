"""CuPy processor registrations.

Shared operations are written once in ``image_stack_operations``; this module
registers them for CuPy and holds the CuPy-specific algorithms (sharpening,
top-hat, Sobel kernels).
"""
from __future__ import annotations


from arraybridge import MemoryType
from arraypipe.memory import cupy as cupy_func
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.processors import image_stack_operations as operations

cp = optional_import_placeholder("cupy")
cupy_ndimage = optional_import_placeholder("cupyx.scipy.ndimage")

OPERATIONS = MemoryType.CUPY.library
_SHARED = operations.StackProcessorOps(OPERATIONS, __name__, cupy_func, cp.ndarray)

create_linear_weight_mask = _SHARED.create_linear_weight_mask(ramp_endpoint=False)


@cupy_func
def sharpen(
    image: cp.ndarray, radius: float = 1.0, amount: float = 1.0
) -> cp.ndarray:
    """
    Sharpen a 3D image using unsharp masking - GPU PARALLELIZED.

    This applies sharpening to each Z-slice independently using vectorized operations
    for maximum GPU utilization. Normalization and rescaling are fully parallelized.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        radius: Radius of Gaussian blur
        amount: Sharpening strength

    Returns:
        Sharpened 3D CuPy array of shape (Z, Y, X)
    """
    operations.require_stack(OPERATIONS, image)

    # Store original dtype
    dtype = image.dtype

    # Convert to float32 for processing
    image_float = image.astype(cp.float32)

    # Vectorized per-slice normalization - GPU PARALLELIZED
    # Get max value per slice: shape (Z, 1, 1) for broadcasting
    max_per_slice = cp.max(image_float, axis=(1, 2), keepdims=True)
    image_norm = image_float / max_per_slice

    # Apply 3D Gaussian blur with sigma_z=0 for slice-wise processing - GPU PARALLELIZED
    # This processes all slices simultaneously while keeping Z-slices independent
    blurred = cupy_ndimage.gaussian_filter(image_norm, sigma=(0, radius, radius))

    # Apply unsharp mask: original + amount * (original - blurred) - GPU PARALLELIZED
    sharpened = image_norm + amount * (image_norm - blurred)

    # Clip to valid range - GPU PARALLELIZED
    sharpened = cp.clip(sharpened, 0, 1.0)

    # Vectorized rescaling back to original range - GPU PARALLELIZED
    min_per_slice = cp.min(sharpened, axis=(1, 2), keepdims=True)
    max_per_slice = cp.max(sharpened, axis=(1, 2), keepdims=True)

    # Avoid division by zero using broadcasting
    range_per_slice = max_per_slice - min_per_slice
    # Only rescale slices where max > min
    valid_range = range_per_slice > 0
    sharpened_rescaled = cp.where(
        valid_range,
        (sharpened - min_per_slice) * 65535 / range_per_slice,
        sharpened * 65535,
    )

    # Convert back to original dtype
    return sharpened_rescaled.astype(dtype)


@cupy_func
def percentile_normalize(
    image: cp.ndarray,
    low_percentile: float = 1.0,
    high_percentile: float = 99.0,
    target_min: float = None,
    target_max: float = None,
    preserve_dtype: bool = True,
) -> cp.ndarray:
    """
    Normalize a 3D image using percentile-based contrast stretching.

    This applies normalization to each Z-slice independently using slice-by-slice
    processing for algorithmic reasons (each slice needs different percentile values).
    Each slice operation is GPU parallelized across Y,X dimensions.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        low_percentile: Lower percentile (0-100)
        high_percentile: Upper percentile (0-100)
        target_min: Target minimum value (auto-detected from dtype if None)
        target_max: Target maximum value (auto-detected from dtype if None)
        preserve_dtype: No effect; the output always has the input dtype.

    Returns:
        Normalized 3D CuPy array of shape (Z, Y, X) with the input dtype
    """
    del preserve_dtype  # the output always has the input dtype
    natural_min, natural_max = operations.dtype_target_range(image.dtype)
    return operations.percentile_normalize_planes(
        OPERATIONS,
        image,
        low_percentile,
        high_percentile,
        natural_min if target_min is None else target_min,
        natural_max if target_max is None else target_max,
    )


@cupy_func
def stack_percentile_normalize(
    stack: cp.ndarray,
    low_percentile: float = 1.0,
    high_percentile: float = 99.0,
    target_min: float = None,
    target_max: float = None,
    preserve_dtype: bool = True,
) -> cp.ndarray:
    """
    Normalize a stack using global percentile-based contrast stretching.

    This ensures consistent normalization across all Z-slices by computing
    global percentiles across the entire stack.

    Args:
        stack: 3D CuPy array of shape (Z, Y, X)
        low_percentile: Lower percentile (0-100)
        high_percentile: Upper percentile (0-100)
        target_min: Target minimum value (auto-detected from dtype if None)
        target_max: Target maximum value (auto-detected from dtype if None)
        preserve_dtype: No effect; the output always has the input dtype.

    Returns:
        Normalized 3D CuPy array of shape (Z, Y, X) with the input dtype
    """
    del preserve_dtype  # the output always has the input dtype
    natural_min, natural_max = operations.dtype_target_range(stack.dtype)
    return operations.percentile_normalize_stack(
        OPERATIONS,
        stack,
        low_percentile,
        high_percentile,
        natural_min if target_min is None else target_min,
        natural_max if target_max is None else target_max,
    )


create_composite = _SHARED.create_composite()
apply_mask = _SHARED.apply_mask()
create_weight_mask = _SHARED.create_weight_mask(create_linear_weight_mask)
max_projection = _SHARED.max_projection()
mean_projection = _SHARED.mean_projection()
spatial_bin_2d = _SHARED.spatial_bin_2d()
spatial_bin_3d = _SHARED.spatial_bin_3d()
stack_equalize_histogram = _SHARED.stack_equalize_histogram()
create_projection = _SHARED.create_projection()
crop = _SHARED.crop()


def _create_disk_cupy(radius: int) -> cp.ndarray:
    """Create a disk structuring element using CuPy - MATCH NUMPY EXACTLY"""
    y, x = cp.ogrid[-radius : radius + 1, -radius : radius + 1]
    mask = x * x + y * y <= radius * radius
    return mask.astype(cp.uint8)


def _resize_cupy_better_match(
    image: cp.ndarray,
    output_shape: tuple,
    anti_aliasing: bool = True,
    preserve_range: bool = True,
) -> cp.ndarray:
    """
    Resize image using CuPy to better match scikit-image's transform.resize behavior.

    Key differences from original:
    1. Better anti-aliasing sigma calculation
    2. Proper preserve_range handling without rescaling
    3. More accurate zoom parameters
    """
    # Calculate zoom factors
    zoom_factors = [output_shape[i] / image.shape[i] for i in range(len(output_shape))]

    # Convert to float32 for processing
    image_float = image.astype(cp.float32)

    # Apply anti-aliasing if downsampling
    if anti_aliasing and any(z < 1.0 for z in zoom_factors):
        # Use scikit-image's sigma calculation: sigma = (1/zoom - 1) / 2
        # But ensure minimum sigma and handle edge cases
        sigma = []
        for z in zoom_factors:
            if z < 1.0:
                s = (1.0 / z - 1.0) / 2.0
                sigma.append(max(s, 0.5))  # Minimum sigma for stability
            else:
                sigma.append(0.0)

        # Apply Gaussian smoothing before downsampling
        if any(s > 0 for s in sigma):
            image_float = cupy_ndimage.gaussian_filter(image_float, sigma)

    # Perform zoom with bilinear interpolation (order=1)
    resized = cupy_ndimage.zoom(image_float, zoom_factors, order=1)

    # Handle preserve_range properly - don't rescale, just maintain dtype range
    if preserve_range:
        # Clip to valid range for the original dtype
        if image.dtype == cp.uint16:
            resized = cp.clip(resized, 0, 65535)
        elif image.dtype == cp.uint8:
            resized = cp.clip(resized, 0, 255)
        # For other dtypes, keep as-is

    return resized


@cupy_func
def tophat(
    image: cp.ndarray,
    selem_radius: int = 50,
    downsample_factor: int = 4,
    downsample_anti_aliasing: bool = True,
    upsample_anti_aliasing: bool = False,
) -> cp.ndarray:
    """
    Apply white top-hat filter to a 3D image for background removal.

    This applies the filter to each Z-slice independently using slice-by-slice
    processing for algorithmic reasons (complex multi-step processing with
    slice-specific intermediate results). Each slice operation is GPU parallelized.

    Args:
        image: 3D CuPy array of shape (Z, Y, X)
        selem_radius: Radius of the structuring element disk
        downsample_factor: Factor by which to downsample the image for processing
        downsample_anti_aliasing: Whether to use anti-aliasing when downsampling
        upsample_anti_aliasing: Whether to use anti-aliasing when upsampling

    Returns:
        Filtered 3D CuPy array of shape (Z, Y, X)
    """
    return operations.tophat_planes(
        OPERATIONS,
        image,
        selem_radius,
        downsample_factor,
        downsample=lambda plane, shape: _resize_cupy_better_match(
            plane,
            shape,
            anti_aliasing=downsample_anti_aliasing,
            preserve_range=True,
        ),
        build_selem=_create_disk_cupy,
        white_tophat=lambda small, selem: cupy_ndimage.white_tophat(
            small, structure=selem
        ),
        upsample=lambda bg, shape: _resize_cupy_better_match(
            bg, shape, anti_aliasing=upsample_anti_aliasing, preserve_range=True
        ),
        subtract_background=lambda plane, bg: cp.maximum(plane - bg, 0).astype(plane.dtype),
        stack_planes=lambda planes: cp.stack(planes, axis=0),
    )
