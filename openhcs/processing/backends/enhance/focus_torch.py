from __future__ import annotations

from collections.abc import Callable
from enum import Enum
from typing import Optional

# Import torch modules as optional dependencies
from arraypipe.memory import torch as torch_decorator
from arraypipe.payload.lazy_gpu_imports import torch
from arraypipe.util.import_utils import optional_import_placeholder

F = optional_import_placeholder("torch.nn.functional") if torch else None


class FocusSharpnessMethod(Enum):
    """Sharpness metrics supported by focus stacking."""

    LAPLACIAN = "laplacian"
    GRADIENT = "gradient"

    @property
    def focus_sharpness_methods(self) -> Callable[['torch.Tensor'], 'torch.Tensor']:
        if self is FocusSharpnessMethod.LAPLACIAN:
            return _laplacian_sharpness
        elif self is FocusSharpnessMethod.GRADIENT:
            return _gradient_sharpness
        raise KeyError(self)


def _laplacian_sharpness(image_stack: torch.Tensor) -> torch.Tensor:
    return torch.abs(laplacian(image_stack.unsqueeze(1))).squeeze(1)


def _gradient_sharpness(image_stack: torch.Tensor) -> torch.Tensor:
    gx, gy = torch.gradient(image_stack, dim=(1, 2))
    return torch.sqrt(gx**2 + gy**2)




def laplacian(image: torch.Tensor) -> torch.Tensor:
    """Applies a 2D Laplacian filter."""
    # Input image is expected to be [N, C, H, W] or [C, H, W] or [H, W]
    # Kernel is [out_channels, in_channels/groups, kH, kW]
    kernel = torch.tensor(
        [[0, 1, 0], [1, -4, 1], [0, 1, 0]], dtype=image.dtype, device=image.device
    )
    kernel = kernel.reshape(1, 1, 3, 3)  # For a single channel input/output

    orig_ndim = image.ndim
    if orig_ndim == 2:
        batched = image.unsqueeze(0).unsqueeze(0)
    elif orig_ndim in (3, 4):
        batched = image
    else:
        raise ValueError(
            f"Unsupported laplacian input ndim: {orig_ndim} (expected 2, 3, or 4)."
        )

    # Apply convolution. Assuming input channel is 1.
    # If input has multiple channels, need to apply laplacian to each or convert to grayscale.
    # The calling context passes [Z, 1, H, W], so in_channels is 1.
    laplacian_img = F.conv2d(batched, kernel, padding=1)
    if orig_ndim == 2:
        return laplacian_img.squeeze(0).squeeze(0)
    if orig_ndim == 3 and batched.shape[1] == 1:
        return laplacian_img.squeeze(1)
    return laplacian_img


@torch_decorator
def focus_stack_max_sharpness(
    image_stack: torch.Tensor,
    method: FocusSharpnessMethod = FocusSharpnessMethod.LAPLACIAN,
    patch_size: Optional[int] = None,
    stride: Optional[int] = None,
    normalize_sharpness: bool = False,
) -> torch.Tensor:
    """
    GPU-accelerated focus stacking using PyTorch. Selects sharpest regions from a Z-stack.

    Args:
        image_stack: Input tensor of shape [Z, H, W]
        method: Sharpness metric ('laplacian' or 'gradient')
        patch_size: Size of analysis patches. Default: max(H,W)//8
        stride: Stride between patches. Default: patch_size//2
        normalize_sharpness: Normalize sharpness scores per patch

    Returns:
        Composite image of shape [1, H, W] with maximal sharpness regions
    """
    if image_stack.ndim != 3 or image_stack.device.type != "cuda":
        raise ValueError(
            f"Input must be 3D tensor [Z,H,W]. Got {image_stack.ndim}D"
        )
    Z, H, W = image_stack.shape
    device = image_stack.device
    dtype = image_stack.dtype

    # Set adaptive defaults based on image dimensions
    patch_size = patch_size or max(H, W) // 8
    stride = stride or patch_size // 2

    sharpness = method.focus_sharpness_methods(image_stack)

    if normalize_sharpness:
        sharpness = (sharpness - sharpness.mean(dim=0)) / (sharpness.std(dim=0) + 1e-6)

    # Generate sliding window patches
    patches = F.unfold(
        sharpness.unsqueeze(1), kernel_size=patch_size, stride=stride
    ).view(Z, -1, H // stride, W // stride)

    # Find sharpest z-index per patch
    _, max_indices = torch.max(patches, dim=0)

    # Create composite image using max sharpness indices
    composite = torch.zeros_like(image_stack[0])
    weights = torch.zeros_like(composite)

    for i in range(max_indices.shape[1]):
        for j in range(max_indices.shape[2]):
            z_idx = max_indices[0, i, j]
            h_start = i * stride
            w_start = j * stride

            composite_slice = composite[
                h_start : h_start + patch_size, w_start : w_start + patch_size
            ]
            weight_slice = weights[
                h_start : h_start + patch_size, w_start : w_start + patch_size
            ]

            composite_slice += image_stack[
                z_idx, h_start : h_start + patch_size, w_start : w_start + patch_size
            ]
            weight_slice += torch.ones_like(weight_slice)

    # Avoid division by zero in overlapping regions
    return (composite / torch.clamp_min(weights, 1)).unsqueeze(0)
