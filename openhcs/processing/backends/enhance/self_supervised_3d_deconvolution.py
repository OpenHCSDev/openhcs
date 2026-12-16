"""Self-supervised three-dimensional deconvolution inspired by Papkov et al.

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
from openhcs.processing.backends.torch_projections import TorchVolumeProjectionFields

logger = logging.getLogger(__name__)


def _reconvolved_loss_targets(
    _f_x_orig: torch.Tensor,
    _f_x_masked: torch.Tensor,
    g_f_x_orig: torch.Tensor,
    g_f_x_masked: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    return g_f_x_orig, g_f_x_masked


@torch_func
def self_supervised_3d_deconvolution(
    image_volume: torch.Tensor,  # Expected (1, Z, H, W) or (Z,H,W)
    apply_deconvolution: bool = True,
    n_epochs: int = 10,  # Reduced default for quick test (was 100)
    patch_size: Tuple[int, int, int] = (
        16,
        32,
        32,
    ),  # Reduced for small test images (paper: 64x64x64)
    mask_fraction: float = 0.005,  # Paper: 0.5%
    sigma_noise: float = 0.2,
    lambda_rec: float = 1.0,
    lambda_inv: float = 2.0,  # Paper: reconvolved invariance for 3D
    lambda_bound: float = 0.0,  # Paper: λbound = 0 for 3D
    min_val: float = 0.0,
    max_val: float = 1.0,
    learning_rate: float = 4e-4,
    blur_mode: DeconvolutionBlurMode = DeconvolutionBlurMode.GAUSSIAN,
    blur_sigma_spatial: float = 1.5,
    blur_sigma_depth: float = 1.5,
    blur_kernel_size: int = 5,  # For gaussian/learned conv blur
) -> torch.Tensor:
    """Train and apply a self-supervised deconvolution model to a CUDA volume.

    Args:
        apply_deconvolution: Run training and inference when true; otherwise return the input unchanged.
        n_epochs: Number of self-supervised optimiser epochs.
        patch_size: ``(depth, height, width)`` of the random training patch.
        mask_fraction: Fraction of patch voxels replaced for masked reconstruction.
        sigma_noise: Standard deviation of replacement Gaussian noise before clipping to the working interval.
        lambda_rec: Multiplier for reconvolved reconstruction loss.
        lambda_inv: Multiplier for invariance between original and masked reconvolved voxels.
        lambda_bound: Multiplier for reconvolved values outside the working interval.
        min_val: Lower bound of the normalised training and inference interval.
        max_val: Upper bound of the normalised training and inference interval.
        learning_rate: Adam optimiser learning rate.
        blur_mode: Point-spread-function model used for reconvolution.
        blur_sigma_spatial: Standard deviation of the lateral axes in the fixed Gaussian blur kernel.
        blur_sigma_depth: Standard deviation of the depth axis in the fixed Gaussian blur kernel.
        blur_kernel_size: Width of each dimension in the fixed or learned blur kernel.
    """
    if not isinstance(image_volume, torch.Tensor):
        raise TypeError(
            f"Input image_volume must be a PyTorch Tensor. Got {type(image_volume)}"
        )

    if not apply_deconvolution:
        return image_volume

    if image_volume.device.type != "cuda":
        raise RuntimeError(
            f"@torch_func requires CUDA tensor, got device: {image_volume.device}"
        )

    volume_projection = TorchVolumeProjectionFields.from_volume(image_volume)
    deconvolved_final = run_self_supervised_deconvolution(
        volume_projection.volume,
        ndim=3,
        conv_cls=nn.Conv3d,
        conv_fn=F.conv3d,
        features=(48, 96),
        patch_size=tuple(patch_size),
        n_epochs=n_epochs,
        mask_fraction=mask_fraction,
        sigma_noise=sigma_noise,
        lambda_rec=lambda_rec,
        lambda_inv=lambda_inv,
        lambda_bound=lambda_bound,
        min_val=min_val,
        max_val=max_val,
        learning_rate=learning_rate,
        blur_mode=blur_mode,
        blur_sigma=(blur_sigma_depth, blur_sigma_spatial, blur_sigma_spatial),
        blur_kernel_size=blur_kernel_size,
        select_loss_targets=_reconvolved_loss_targets,
        log_prefix="3D Deconv",
        inv_label="Inv",
        bound_label="Bound",
        logger=logger,
    )
    return volume_projection.restore(deconvolved_final)
