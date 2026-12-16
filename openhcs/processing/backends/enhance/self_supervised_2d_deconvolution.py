"""Self-supervised two-dimensional deconvolution inspired by Papkov et al.

Reference: "Self-Supervised Single-Image Deconvolution with Siamese Neural
Networks", https://arxiv.org/abs/2308.09426.
"""
from __future__ import annotations

import logging
from typing import Tuple

from arraypipe.memory import torch as torch_func
from arraypipe.util.lazy_gpu_imports import torch
from openhcs.processing.backends.enhance.deconvolution import (
    DeconvolutionBlurMode,
    F,
    nn,
    run_self_supervised_deconvolution,
)
from openhcs.processing.backends.torch_projections import TorchImageProjectionFields

logger = logging.getLogger(__name__)


def _deconvolved_loss_targets(
    f_x_orig: torch.Tensor,
    f_x_masked: torch.Tensor,
    _g_f_x_orig: torch.Tensor,
    _g_f_x_masked: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    return f_x_orig, f_x_masked


@torch_func
def self_supervised_2d_deconvolution(
    image: torch.Tensor,  # Expected (H, W) or (1, H, W)
    apply_deconvolution: bool = True,
    n_epochs: int = 10,  # Reduced for testing
    patch_size_hw: Tuple[int, int] = (128, 128),  # Paper: 128x128 for 2D
    mask_fraction: float = 0.005,  # Paper: 0.5%
    sigma_noise: float = 0.2,
    lambda_rec: float = 1.0,
    lambda_inv_d: float = 2.0,  # Paper: deconvolved invariance for 2D
    lambda_bound_d: float = 0.1,  # Paper: boundary loss for 2D
    min_val: float = 0.0,
    max_val: float = 1.0,
    learning_rate: float = 4e-4,  # Paper: Adam 4e-4
    blur_mode: DeconvolutionBlurMode = DeconvolutionBlurMode.GAUSSIAN,
    blur_sigma_spatial: float = 1.5,
    blur_kernel_size: int = 5,
) -> torch.Tensor:
    """
    Self-supervised 2D deconvolution optimized for 2D imaging data.

    Based on the paper's optimal 2D configuration:
    - 96 initial features (vs 48 for 3D)
    - 128x128 patches (vs 64x64x64 for 3D)
    - Batch size 16 (vs 4 for 3D)
    - Loss (4) with deconvolved invariance (vs reconvolved for 3D)

    Args:
        apply_deconvolution: Run training and inference when true; otherwise return the input unchanged.
        n_epochs: Number of self-supervised optimiser epochs.
        patch_size_hw: ``(height, width)`` of the random training patch.
        mask_fraction: Fraction of patch pixels replaced for masked reconstruction.
        sigma_noise: Standard deviation of replacement Gaussian noise before clipping to the working interval.
        lambda_rec: Multiplier for reconvolved reconstruction loss.
        lambda_inv_d: Multiplier for invariance between original and masked deconvolved pixels.
        lambda_bound_d: Multiplier for deconvolved values outside the working interval.
        min_val: Lower bound of the normalised training and inference interval.
        max_val: Upper bound of the normalised training and inference interval.
        learning_rate: Adam optimiser learning rate.
        blur_mode: Point-spread-function model used for reconvolution.
        blur_sigma_spatial: Standard deviation of each axis in the fixed Gaussian blur kernel.
        blur_kernel_size: Width of the square fixed or learned blur kernel.
    """
    if not isinstance(image, torch.Tensor):
        raise TypeError(f"Input image must be a PyTorch Tensor. Got {type(image)}")

    if not apply_deconvolution:
        return image

    if image.device.type != "cuda":
        raise RuntimeError(
            f"@torch_func requires CUDA tensor, got device: {image.device}"
        )

    image_projection = TorchImageProjectionFields.from_image(image)
    deconvolved_final = run_self_supervised_deconvolution(
        image_projection.image,
        ndim=2,
        conv_cls=nn.Conv2d,
        conv_fn=F.conv2d,
        features=(96, 192),
        patch_size=tuple(patch_size_hw),
        n_epochs=n_epochs,
        mask_fraction=mask_fraction,
        sigma_noise=sigma_noise,
        lambda_rec=lambda_rec,
        lambda_inv=lambda_inv_d,
        lambda_bound=lambda_bound_d,
        min_val=min_val,
        max_val=max_val,
        learning_rate=learning_rate,
        blur_mode=blur_mode,
        blur_sigma=(blur_sigma_spatial, blur_sigma_spatial),
        blur_kernel_size=blur_kernel_size,
        select_loss_targets=_deconvolved_loss_targets,
        log_prefix="2D Deconv",
        inv_label="Inv_d",
        bound_label="Bound_d",
        logger=logger,
    )
    return image_projection.restore(deconvolved_final)
