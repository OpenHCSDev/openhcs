"""PyTorch processor registrations.

Shared operations are written once in ``image_stack_operations``; this module
registers them for PyTorch and holds the PyTorch-specific algorithms.
"""
from __future__ import annotations


import logging
from typing import List, Optional, Protocol, Self
from arraybridge.libraries import DType
from openhcs.processing.backends.processors.image_stack_operations import BackendArray


_TorchTensorLike = BackendArray

from arraybridge import MemoryType
from arraypipe.memory import torch as torch_func
from arraypipe.util.import_utils import optional_import_placeholder

from openhcs.processing.backends.processors import image_stack_operations as operations

logger = logging.getLogger(__name__)

torch = optional_import_placeholder("torch")

OPERATIONS = MemoryType.TORCH.library
_SHARED = operations.StackProcessorOps(OPERATIONS, __name__, torch_func, torch.Tensor)


def _integer_limits(dtype: torch.dtype) -> Optional["torch.iinfo"]:
    """``torch.iinfo`` for the clamped integer dtypes, else ``None``."""
    if OPERATIONS.dtype_name(dtype) not in operations.CLAMPED_INTEGER_DTYPES:
        return None
    return torch.iinfo(dtype)


create_linear_weight_mask = _SHARED.create_linear_weight_mask(
    ramp_endpoint=True, decorate=False
)


def _gaussian_blur(image: torch.Tensor, sigma: float) -> torch.Tensor:
    """
    Apply Gaussian blur to a 2D image.

    Args:
        image: 2D PyTorch tensor of shape (H, W)
        sigma: Standard deviation of the Gaussian kernel

    Returns:
        Blurred 2D PyTorch tensor of shape (H, W)
    """
    # Calculate kernel size based on sigma
    kernel_size = max(3, int(2 * 4 * sigma + 1))
    if kernel_size % 2 == 0:
        kernel_size += 1  # Ensure odd kernel size

    # Create 1D Gaussian kernel
    coords = torch.arange(kernel_size, dtype=torch.float32, device=image.device)
    coords -= (kernel_size - 1) / 2

    # Calculate Gaussian values
    gauss = torch.exp(-(coords**2) / (2 * sigma**2))
    kernel = gauss / gauss.sum()

    # Reshape for 2D convolution
    kernel_x = kernel.view(1, 1, kernel_size, 1)
    kernel_y = kernel.view(1, 1, 1, kernel_size)

    # Add batch and channel dimensions to image
    img = image.unsqueeze(0).unsqueeze(0)
    F = torch.nn.functional

    # Apply separable convolution
    blurred = F.conv2d(img, kernel_x, padding=(kernel_size // 2, 0))
    blurred = F.conv2d(blurred, kernel_y, padding=(0, kernel_size // 2))

    # Remove batch and channel dimensions
    return blurred.squeeze(0).squeeze(0)


@torch_func
def sharpen(
    image: torch.Tensor, radius: float = 1.0, amount: float = 1.0
) -> torch.Tensor:
    """
    Sharpen a 3D image using unsharp masking.

    This applies sharpening to each Z-slice independently.

    Args:
        image: 3D PyTorch tensor of shape (Z, Y, X)
        radius: Radius of Gaussian blur
        amount: Sharpening strength

    Returns:
        Sharpened 3D PyTorch tensor of shape (Z, Y, X)
    """
    def _cast_sharpened(result: _TorchTensorLike, dtype: DType) -> _TorchTensorLike:
        if dtype == torch.uint16:
            return torch.clamp(result, 0, 65535).to(torch.uint16)
        return result.to(dtype)

    return operations.sharpen_planes(
        OPERATIONS,
        image,
        radius,
        amount,
        blur_plane=lambda plane, sigma: _gaussian_blur(plane, sigma=sigma),
        clip=torch.clamp,
        min_max=lambda plane: (torch.min(plane), torch.max(plane)),
        stack_planes=lambda planes: torch.stack(planes, dim=0),
        cast_result=_cast_sharpened,
    )


_MAX_ELEMENTS_FOR_QUANTILE = 10_000_000


def _sampled_percentiles(
    tensor: _TorchTensorLike, low_percentile: float, high_percentile: float
) -> tuple[_TorchTensorLike, _TorchTensorLike]:
    """Compute low/high quantiles, sampling when the tensor exceeds PyTorch's quantile limit."""
    values = tensor.float()
    total_elements = values.numel()
    if total_elements > _MAX_ELEMENTS_FOR_QUANTILE:
        sample_size = min(_MAX_ELEMENTS_FOR_QUANTILE, total_elements // 10)
        indices = torch.randint(0, total_elements, (sample_size,), device=tensor.device)
        values = values.flatten()[indices]
    return (
        torch.quantile(values, low_percentile / 100.0),
        torch.quantile(values, high_percentile / 100.0),
    )


def _torch_percentile_planes(
    image: _TorchTensorLike,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
) -> _TorchTensorLike:
    planes = [
        operations.stretch_percentile_range(
            image[z],
            *_sampled_percentiles(image[z], low_percentile, high_percentile),
            target_min,
            target_max,
            ones_like=lambda plane: torch.ones_like(plane, dtype=torch.float32),
            clip=lambda plane, lo, hi: torch.clamp(plane.float(), lo, hi),
        )
        for z in range(image.shape[0])
    ]
    return torch.clamp(torch.stack(planes, dim=0), 0, 65535).to(torch.uint16)


def _torch_percentile_stack(
    stack: _TorchTensorLike,
    low_percentile: float,
    high_percentile: float,
    target_min: float,
    target_max: float,
) -> _TorchTensorLike:
    return operations.stretch_percentile_range(
        stack,
        *_sampled_percentiles(stack, low_percentile, high_percentile),
        target_min,
        target_max,
        ones_like=torch.ones_like,
        clip=torch.clamp,
    ).to(torch.uint16)


percentile_normalize = _SHARED.percentile_normalize(impl=_torch_percentile_planes)
stack_percentile_normalize = _SHARED.stack_percentile_normalize(impl=_torch_percentile_stack)


@torch_func
def create_composite(
    stack: torch.Tensor, weights: Optional[List[float]] = None
) -> torch.Tensor:
    """
    Create a composite image from a 3D stack of 2D images.

    Args:
        stack: 3D PyTorch tensor of shape (N, Y, X) where N is number of images
        weights: List of weights for each image. If None, equal weights are used.

    Returns:
        Composite 3D PyTorch tensor of shape (1, Y, X)
    """
    operations.require_stack(OPERATIONS, stack)
    n_images, height, width = stack.shape
    normalized_weights = (
        operations.equal_composite_weights(n_images)
        if weights is None
        else operations.normalize_composite_weights(weights, n_images)
    )
    positive_weights = [max(weight, 0.0) for weight in normalized_weights]
    total_weight = sum(positive_weights)
    if total_weight > 0.0:
        plane_weights = torch.tensor(
            [weight / total_weight for weight in positive_weights],
            dtype=torch.float32,
            device=stack.device,
        ).reshape(n_images, 1, 1)
        composite = (stack.float() * plane_weights).sum(dim=0)
    else:
        composite = torch.zeros((height, width), dtype=torch.float32, device=stack.device)

    dtype = stack.dtype
    limits = _integer_limits(dtype)
    if limits is not None:
        composite = torch.clamp(composite, 0, limits.max).to(dtype)
    else:
        composite = composite.to(dtype)
    return composite.reshape(1, height, width)


apply_mask = _SHARED.apply_mask()
create_weight_mask = _SHARED.create_weight_mask(create_linear_weight_mask)
max_projection = _SHARED.max_projection()
mean_projection = _SHARED.mean_projection()


@torch_func
def stack_equalize_histogram(
    stack: torch.Tensor,
    bins: int = 65536,
    range_min: float = 0.0,
    range_max: float = 65535.0,
) -> torch.Tensor:
    """
    Apply histogram equalization to an entire stack.

    This ensures consistent contrast enhancement across all Z-slices by
    computing a global histogram across the entire stack.

    Args:
        stack: 3D PyTorch tensor of shape (Z, Y, X)
        bins: Number of bins for histogram computation
        range_min: Minimum value for histogram range
        range_max: Maximum value for histogram range

    Returns:
        Equalized 3D PyTorch tensor of shape (Z, Y, X)
    """
    operations.require_stack(OPERATIONS, stack)

    def _histogram(flat_stack):
        max_elements = 50_000_000
        if flat_stack.numel() > max_elements:
            sample_indices = torch.randint(
                0, flat_stack.numel(), (max_elements,), device=stack.device
            )
            logger.debug(
                f"Used sampling ({max_elements:,} of {flat_stack.numel():,} elements) for histogram computation"
            )
            return torch.histc(
                flat_stack[sample_indices], bins=bins, min=range_min, max=range_max
            )
        return torch.histc(flat_stack, bins=bins, min=range_min, max=range_max)

    def _normalize_cdf(cdf, input_dtype):
        if cdf[-1] <= 0:
            return cdf
        limits = _integer_limits(input_dtype)
        scale = limits.max if limits is not None else 1.0
        return scale * cdf / cdf[-1]

    def _finalize(equalized, input_dtype):
        limits = _integer_limits(input_dtype)
        if limits is not None:
            return torch.clamp(equalized, limits.min, limits.max).to(input_dtype)
        return equalized.to(input_dtype)

    return operations.equalize_histogram_lut(
        OPERATIONS,
        stack,
        bins,
        range_min,
        range_max,
        flatten=lambda s: s.float().flatten(),
        histogram=_histogram,
        cumsum=lambda h: torch.cumsum(h, dim=0),
        normalize_cdf=_normalize_cdf,
        bin_indices=lambda flat, lo, hi, n: torch.clamp(
            ((flat - lo) / (hi - lo) * (n - 1)).long(), 0, n - 1
        ),
        gather=lambda cdf, idx: torch.gather(cdf, 0, idx),
        reshape=lambda flat, shape: flat.reshape(shape),
        finalize=_finalize,
    )


create_projection = _SHARED.create_projection()


@torch_func
def tophat(
    image: torch.Tensor, selem_radius: int = 50, downsample_factor: int = 4
) -> torch.Tensor:
    """
    Apply white top-hat filter to a 3D image for background removal.

    This applies the filter to each Z-slice independently using PyTorch's
    native operations.

    Args:
        image: 3D PyTorch tensor of shape (Z, Y, X)
        selem_radius: Radius of the structuring element disk
        downsample_factor: Factor by which to downsample the image for processing

    Returns:
        Filtered 3D PyTorch tensor of shape (Z, Y, X)
    """
    F = torch.nn.functional
    device = image.device

    def _resize_2d(plane: _TorchTensorLike, size: tuple[int, int]) -> _TorchTensorLike:
        return (
            F.interpolate(
                plane.float().unsqueeze(0).unsqueeze(0),
                size=size,
                mode="bilinear",
                align_corners=False,
            )
            .squeeze(0)
            .squeeze(0)
        )

    def _build_selem(radius: int) -> _TorchTensorLike:
        small_radius = max(1, radius)
        axis = torch.arange(2 * small_radius + 1, device=device) - small_radius
        grid_y, grid_x = torch.meshgrid(axis, axis, indexing="ij")
        return ((grid_x.pow(2) + grid_y.pow(2)) <= small_radius**2).float()

    def _white_tophat(image_small: _TorchTensorLike, small_selem: _TorchTensorLike) -> _TorchTensorLike:
        grid_size = small_selem.shape[0]
        pad_size = grid_size // 2
        selem_weights = small_selem.reshape(-1, 1, 1)
        patch_size = grid_size * grid_size
        new_h, new_w = image_small.shape

        def masked_patches(plane: _TorchTensorLike) -> _TorchTensorLike:
            padded = F.pad(
                plane.unsqueeze(0).unsqueeze(0),
                (pad_size, pad_size, pad_size, pad_size),
                mode="reflect",
            )
            return F.unfold(padded, kernel_size=grid_size, stride=1).reshape(
                1, patch_size, new_h, new_w
            ) * selem_weights

        eroded = torch.min(
            masked_patches(image_small) + (1 - selem_weights) * 1e9, dim=1
        )[0]
        opened = torch.max(masked_patches(eroded), dim=1)[0]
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
        subtract_background=lambda plane, bg: torch.clamp(
            plane.float() - bg, min=0.0
        ).to(plane.dtype),
        stack_planes=lambda planes: torch.stack(planes, dim=0),
    )
