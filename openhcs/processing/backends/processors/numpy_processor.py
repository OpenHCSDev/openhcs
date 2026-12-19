"""NumPy processor registrations.

Shared operations are written once in ``image_stack_operations``; this module
registers them for NumPy and holds the operations whose NumPy algorithm
(scikit-image, the numba composite kernel) differs from other backends.
"""
from __future__ import annotations


from enum import Enum
from typing import Annotated, List, Optional, Tuple

from arraybridge import MemoryType
import numpy as np
from arraypipe.array_callable.processing_contracts import (
    Pure2DContract,
    VolumetricToSliceContract,
)
from arraypipe.memory import numpy as numpy_func
from skimage import exposure, filters
from skimage import morphology as morph
from skimage import transform as trans
from skimage.restoration import denoise_nl_means

from openhcs.processing.backends.processors import image_stack_operations as operations
from openhcs.processing.backends.processors.method_axes import (
    OrthogonalProjectionPlane,
    SpatialBinMethod,
)
from openhcs.processing.backends.processors.weighted_projection import (
    _indexed_weighted_projection,
)

OPERATIONS = MemoryType.NUMPY.library
_SHARED = operations.StackProcessorOps(OPERATIONS, __name__, numpy_func, np.ndarray)


@numpy_func(contract=Pure2DContract)
def non_local_means_denoise_planes(
    image: np.ndarray,
    *,
    patch_size: int = 7,
    patch_distance: int = 11,
    h: float = 0.1,
    fast_mode: bool = True,
    sigma: float = 0.0,
    preserve_range: bool = False,
) -> np.ndarray:
    """Denoise independent grayscale planes with scikit-image non-local means.

    The declared PURE_2D contract slices the original runtime plane axis and
    restores its metadata and provenance. SITE, channel, and physical Z planes
    are filtered independently: no patches or neighbors cross that axis. Use
    the original ``skimage:restoration.denoise_nl_means`` for volumetric NLM.

    A bare ndarray must already be a 2-D plane. This operation never guesses an
    axis or squeezes a volume. Parameters retain scikit-image's definitions and
    defaults; it adds no normalization or calibration. Independent-plane NLM
    does not establish a memory bound for arbitrarily large planes.

    Args:
        patch_size: Side length of patches compared within each plane.
        patch_distance: Maximum search distance within each plane, in pixels.
        h: Cutoff controlling accepted patch intensity differences.
        fast_mode: Use scikit-image's fast NLM implementation.
        sigma: Known noise standard deviation in the input intensity units.
        preserve_range: Preserve input intensity range instead of scikit-image's
            dtype-dependent conversion to floating-point image range.

    Returns:
        Denoised plane, with the dtype and intensity semantics of scikit-image.
    """

    if image.ndim != 2:
        raise ValueError(
            "Plane NLM requires a 2-D grayscale plane or a runtime payload "
            f"with a declared plane axis; received shape {image.shape}."
        )
    return denoise_nl_means(
        image,
        patch_size=patch_size,
        patch_distance=patch_distance,
        h=h,
        fast_mode=fast_mode,
        sigma=sigma,
        preserve_range=preserve_range,
        channel_axis=None,
    )


PercentileLowerEndpointInput = Annotated[
    float,
    "Percentile used as the input-range lower endpoint (0 to 100).",
]
PercentileUpperEndpointInput = Annotated[
    float,
    "Percentile used as the input-range upper endpoint (0 to 100).",
]
NormalizationTargetMinimumInput = Annotated[
    float,
    "Output intensity assigned to the normalized range's lower endpoint.",
]
NormalizationTargetMaximumInput = Annotated[
    float,
    "Output intensity assigned to the normalized range's upper endpoint.",
]
SpatialBinMethodInput = Annotated[
    SpatialBinMethod,
    "Reduction operation applied to the pixels or voxels within each spatial bin.",
]


create_linear_weight_mask = _SHARED.create_linear_weight_mask(ramp_endpoint=False)


@numpy_func
def sharpen(image: np.ndarray, radius: float = 1.0, amount: float = 1.0) -> np.ndarray:
    """
    Sharpen a 3D image using unsharp masking.

    This applies sharpening to each Z-slice independently.

    Args:
        radius: Radius of Gaussian blur
        amount: Sharpening strength

    Returns:
        Sharpened 3D NumPy array of shape (Z, Y, X)
    """
    return operations.sharpen_planes(
        OPERATIONS,
        image,
        radius,
        amount,
        blur_plane=lambda plane, sigma: filters.gaussian(plane, sigma=sigma),
        clip=np.clip,
        min_max=lambda plane: (np.min(plane), np.max(plane)),
        stack_planes=lambda planes: np.stack(planes, axis=0),
        cast_result=lambda result, dtype: result.astype(dtype),
        rescale_plane=lambda plane: exposure.rescale_intensity(
            plane, in_range="image", out_range=(0, 65535)
        ),
    )


@numpy_func
def percentile_normalize(
    image: np.ndarray,
    low_percentile: PercentileLowerEndpointInput = 1.0,
    high_percentile: PercentileUpperEndpointInput = 99.0,
    target_min: NormalizationTargetMinimumInput = 0.0,
    target_max: NormalizationTargetMaximumInput = 65535.0,
) -> np.ndarray:
    """
    Normalize each plane independently using percentile-based contrast stretching.

    The first transported array axis is the declared plane axis, which may be
    Z, channel, time, or another ``variable_components`` axis. Each plane gets
    its own percentile endpoints.

    Use when:
        Per-plane contrast must be made comparable for visualization or a
        downstream segmentation operation.
    Avoid when:
        Absolute intensity or intensity differences between planes are the
        measurement of interest; independent scaling removes those differences.
    Validate:
        Inspect representative raw/normalized pairs for clipping, amplified
        noise, and loss of dim structures before using the result downstream.

    Returns:
        Normalized 3D NumPy array of shape (N, Y, X).
    """
    return operations.percentile_normalize_planes(
        OPERATIONS, image, low_percentile, high_percentile, target_min, target_max
    )


@numpy_func
def percentile_normalize_plane(
    image: np.ndarray,
    plane_index: int = 0,
    low_percentile: PercentileLowerEndpointInput = 1.0,
    high_percentile: PercentileUpperEndpointInput = 99.0,
    target_min: NormalizationTargetMinimumInput = 0.0,
    target_max: NormalizationTargetMaximumInput = 65535.0,
) -> np.ndarray:
    """Normalize one declared leading-axis plane and preserve every other plane.

    Use this when one process channel needs contrast normalization but another
    plane in the same transported stack supplies reference semantics such as a
    nuclear stain, calibration image, or mask. The returned array is a copy;
    every unselected plane remains byte-for-byte identical to the input.

    Validate:
        Compare the selected plane before and after normalization, and prove
        array equality for every unselected reference plane.

    Args:
        plane_index: Leading-axis plane to normalize; zero selects the first plane.
    """

    operations.require_stack(OPERATIONS, image)
    if not 0 <= plane_index < image.shape[0]:
        raise ValueError("plane_index is outside the input stack")

    normalized = np.asarray(image).copy()
    normalized[plane_index : plane_index + 1] = percentile_normalize(
        image[plane_index : plane_index + 1],
        low_percentile=low_percentile,
        high_percentile=high_percentile,
        target_min=target_min,
        target_max=target_max,
    )
    return normalized


@numpy_func
def stack_percentile_normalize(
    stack: np.ndarray,
    low_percentile: PercentileLowerEndpointInput = 1.0,
    high_percentile: PercentileUpperEndpointInput = 99.0,
    target_min: NormalizationTargetMinimumInput = 0.0,
    target_max: NormalizationTargetMaximumInput = 65535.0,
) -> np.ndarray:
    """
    Normalize a stack using global percentile-based contrast stretching.

    One percentile pair is computed over every plane on the declared leading
    array axis, so relative intensities between unclipped pixels are preserved
    within this input stack. That axis may represent Z, channel, time, or another
    ``variable_components`` selection.

    Use when:
        A shared robust display or segmentation scale is needed across the
        planes assembled for one invocation.
    Avoid when:
        Independently fitted stacks must retain absolute intensity differences
        across wells, sites, or experimental conditions. Global percentile
        scaling still clips endpoint values and changes quantitative intensity.
    Validate:
        Compare raw and normalized plane histograms, the fraction clipped at
        each endpoint, and representative dim and bright structures.

    Returns:
        Normalized 3D NumPy array of shape (N, Y, X).
    """
    return operations.percentile_normalize_stack(
        OPERATIONS, stack, low_percentile, high_percentile, target_min, target_max
    )


@numpy_func(contract=VolumetricToSliceContract)
def create_composite(
    stack: np.ndarray, weights: Optional[List[float]] = None
) -> np.ndarray:
    """
    Create a composite image from a 3D stack where each slice is a channel.

    Args:
        stack: 3D NumPy array of shape (N, Y, X) where N is number of channel slices
        weights: List of weights for each slice. If None, equal weights are used.

    Returns:
        Composite 2D NumPy array of shape (Y, X). OpenHCS contract execution
        restores the singleton runtime stack axis.
    """
    operations.require_stack(OPERATIONS, stack)
    n_slices = stack.shape[0]
    normalized_weights = (
        operations.equal_composite_weights(n_slices)
        if weights is None
        else operations.normalize_composite_weights(weights, n_slices)
    )

    # Convert weights to NumPy array for efficient computation
    # CRITICAL: Use float32 for weights to preserve fractional values, not stack.dtype
    weights_array = np.array(normalized_weights, dtype=np.float32)

    composite_slice = _indexed_weighted_projection(
        stack, np.arange(n_slices, dtype=np.int64), weights_array,
        axis=0, preserve_numpy_sum_order=True,
    )

    # Convert back to original dtype
    composite_slice = composite_slice.astype(stack.dtype)

    return composite_slice


apply_mask = _SHARED.apply_mask()
create_weight_mask = _SHARED.create_weight_mask(create_linear_weight_mask)
max_projection = _SHARED.max_projection()
mean_projection = _SHARED.mean_projection()


class NumpyStackProjectionMethod(Enum):
    """NumPy ``create_projection`` choices; values name ``StackProjection`` members.

    Kept as its own class because saved pipelines import it from this module.
    """

    MAX = "max_projection"
    MEAN = "mean_projection"
    MIN = "min_projection"


@numpy_func
def create_orthogonal_projections(
    stack: np.ndarray,
    projections: Tuple[OrthogonalProjectionPlane, ...] = (
        OrthogonalProjectionPlane.XY,
        OrthogonalProjectionPlane.XZ,
        OrthogonalProjectionPlane.YZ,
    ),
) -> dict:
    """
    Create orthogonal max projections from a Z-stack.

    Args:
        projections: Tuple of projection types to create. Options: "xy", "xz", "yz"

    Returns:
        Dict of 2D NumPy arrays, keyed by projection type:
        - "xy": (Y, X) - max along Z axis (top-down view)
        - "xz": (Z, X) - max along Y axis (side view)
        - "yz": (Z, Y) - max along X axis (side view)

    Invariants:
        - Pure function: same input → same output
        - No external dependencies beyond numpy
        - Returns data, never performs I/O
        - Testable in isolation
    """
    operations.require_stack(OPERATIONS, stack)

    return {
        plane.value: plane.max_project(stack)
        for plane in OrthogonalProjectionPlane
        if plane in projections
    }


@numpy_func
def gaussian_blur(stack: np.ndarray, sigma: float = 1.0) -> np.ndarray:
    """
    Apply Gaussian blur to reduce noise in image stack.

    Args:
        sigma: Standard deviation for Gaussian kernel (higher = more blur)

    Returns:
        Blurred 3D NumPy array of shape (Z, Y, X)
    """
    operations.require_stack(OPERATIONS, stack)

    # Apply Gaussian blur slice-by-slice
    blurred = np.zeros_like(stack, dtype=np.float64)
    for z in range(stack.shape[0]):
        blurred[z] = filters.gaussian(stack[z], sigma=sigma, preserve_range=True)

    return blurred.astype(stack.dtype)


spatial_bin_2d = _SHARED.spatial_bin_2d(method_type=SpatialBinMethodInput)
spatial_bin_3d = _SHARED.spatial_bin_3d(method_type=SpatialBinMethodInput)
stack_equalize_histogram = _SHARED.stack_equalize_histogram()


@numpy_func(contract=VolumetricToSliceContract)
def create_projection(
    stack: np.ndarray,
    method: NumpyStackProjectionMethod = NumpyStackProjectionMethod.MAX,
) -> np.ndarray:
    """
    Create a projection from a stack using the specified method.

    Args:
        method: Projection method served by ``image_stack_operations.StackProjection``.

    Returns:
        2D NumPy array of shape (Y, X)
    """
    return operations.create_projection(OPERATIONS, np.asarray(stack), method)[0]


crop = _SHARED.crop()


@numpy_func
def tophat(
    image: np.ndarray,
    selem_radius: int = 50,
    downsample_factor: int = 4,
    downsample_anti_aliasing: bool = True,
    upsample_order: int = 0,
) -> np.ndarray:
    """
    Apply white top-hat background subtraction to each image plane.

    Each plane on the declared leading array axis is processed independently.
    The structuring-element radius sets the foreground/background size boundary
    in full-resolution pixels; downsampling approximates that operation faster.

    Use when:
        Bright foreground structures are smaller than the chosen radius and
        sit on uneven, slowly varying background.
    Avoid when:
        Desired structures approach or exceed the radius, background contains
        sharp spatial changes, or corrected pixels will be treated as
        unaltered quantitative intensity measurements.
    Validate:
        Inspect raw/corrected overlays across plate positions for halos, erased
        broad structures, residual background, and changed object intensities.

    Args:
        selem_radius: Approximate foreground/background size boundary in
            full-resolution pixels.
        downsample_factor: Spatial reduction factor used while estimating the
            background; larger values are faster but less spatially precise.
        downsample_anti_aliasing: Apply anti-aliasing before the reduced-scale
            background estimate.
        upsample_order: Interpolation order for restoring the estimated
            background (0=nearest, 1=linear, and so on).

    Returns:
        Background-subtracted 3D NumPy array of shape (N, Y, X).
    """
    return operations.tophat_planes(
        OPERATIONS,
        image,
        selem_radius,
        downsample_factor,
        downsample=lambda plane, shape: trans.resize(
            plane,
            shape,
            anti_aliasing=downsample_anti_aliasing,
            preserve_range=True,
        ),
        build_selem=morph.disk,
        white_tophat=morph.white_tophat,
        upsample=lambda bg, shape: trans.resize(
            bg, shape, order=upsample_order, preserve_range=True
        ),
        subtract_background=lambda plane, bg: np.maximum(plane - bg, 0).astype(plane.dtype),
        stack_planes=lambda planes: np.stack(planes, axis=0),
    )
