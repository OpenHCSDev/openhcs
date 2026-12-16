"""Shared nominal contracts and PyTorch runner for self-supervised deconvolution."""

from __future__ import annotations

import logging
from abc import ABC, abstractmethod
from collections.abc import Callable
from enum import Enum
from typing import Any, Generic, TypeVar

from arraypipe.util.import_utils import (
    create_placeholder_class,
    optional_import_or_none,
)
from arraypipe.util.lazy_gpu_imports import torch

TensorT = TypeVar("TensorT")
ParamT = TypeVar("ParamT")
BlurOperatorT = TypeVar("BlurOperatorT")

nn = optional_import_or_none("torch.nn") if torch else None
F = optional_import_or_none("torch.nn.functional") if torch else None
if torch:
    from torch.fft import irfftn, rfftn
else:
    irfftn = None
    rfftn = None

nnModule: Any = create_placeholder_class(
    "Module",
    base_class=nn.Module if nn else None,
    required_library="PyTorch",
)


class DeconvolutionBlurOperator(ABC, Generic[TensorT, ParamT]):
    """Stateful or fixed-kernel forward blur operator for deconvolution training."""

    def trainable_parameters(self) -> tuple[ParamT, ...]:
        """Return trainable parameters jointly optimized with the deconvolver."""

        return ()

    def train_mode(self) -> None:
        """Place any trainable blur module into training mode."""

    @abstractmethod
    def apply(self, tensor: TensorT) -> TensorT:
        """Convolve a deconvolved estimate with the forward PSF model."""


class DeconvolutionBlurMode(Enum):
    """Blur model optimized jointly with a deconvolution network."""

    LEARNED = "learned"
    FFT = "fft"
    GAUSSIAN = "gaussian"

    def create_operator(
        self,
        *,
        learned: Callable[[], BlurOperatorT],
        fft: Callable[[], BlurOperatorT],
        gaussian: Callable[[], BlurOperatorT],
    ) -> BlurOperatorT:
        """Construct the blur operator owned by this blur mode."""

        if self is DeconvolutionBlurMode.LEARNED:
            return learned()
        if self is DeconvolutionBlurMode.FFT:
            return fft()
        return gaussian()


class _SimpleDeconvCNN(nnModule):
    """Three-layer N-dimensional CNN shared by 2D and 3D self-supervised deconvolution."""

    def __init__(
        self,
        conv_cls: Any,
        *,
        in_channels: int = 1,
        out_channels: int = 1,
        features: tuple[int, int] = (96, 192),
    ) -> None:
        super().__init__()
        self.conv_block = nn.Sequential(
            conv_cls(in_channels, features[0], kernel_size=3, padding=1),
            nn.ReLU(inplace=True),
            conv_cls(features[0], features[1], kernel_size=3, padding=1),
            nn.ReLU(inplace=True),
            conv_cls(features[1], out_channels, kernel_size=3, padding=1),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.conv_block(x)


class _LearnedBlurModule(nnModule):
    """Single-channel learned blur kernel for 2D or 3D deconvolution."""

    def __init__(self, conv_cls: Any, ndim: int, kernel_size: int = 3) -> None:
        super().__init__()
        self.blur_conv = conv_cls(
            1, 1, kernel_size=kernel_size, padding=kernel_size // 2, bias=False
        )
        if kernel_size > 0:
            shape = (kernel_size,) * ndim
            weights = torch.ones(*shape)
            weights = weights / weights.sum()
            self.blur_conv.weight.data = weights.reshape(1, 1, *shape)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.blur_conv(x)


def _gaussian_kernel_nd_torch(
    shape: tuple[int, ...], sigma: tuple[float, ...], device: Any
) -> torch.Tensor:
    """Generate a normalized N-dimensional Gaussian kernel."""
    axes = []
    for axis_idx, (size, axis_sigma) in enumerate(zip(shape, sigma)):
        coords = (
            torch.arange(size, dtype=torch.float32, device=device) - (size - 1) / 2.0
        )
        axis_kernel = torch.exp(-(coords**2) / (2 * axis_sigma**2))
        view_shape = [1] * len(shape)
        view_shape[axis_idx] = size
        axes.append(axis_kernel.reshape(view_shape))
    kernel = axes[0]
    for axis_kernel in axes[1:]:
        kernel = kernel * axis_kernel
    return kernel / torch.sum(kernel)


def _blur_fft_nd_torch(
    tensor: torch.Tensor, kernel: torch.Tensor, device: Any
) -> torch.Tensor:
    """FFT-based N-dimensional blur convolution."""
    ndim = kernel.ndim
    spatial_shape = tensor.shape[-ndim:]
    pad: list[int] = []
    for dim_size, ker_size in zip(reversed(spatial_shape), reversed(kernel.shape)):
        pad.extend(((dim_size - ker_size) // 2, (dim_size - ker_size + 1) // 2))
    kernel_padded = F.pad(kernel, tuple(pad)).unsqueeze(0).unsqueeze(0)
    dims = tuple(range(-ndim, 0))
    blurred_fft = rfftn(tensor, dim=dims) * rfftn(kernel_padded.to(device), dim=dims)
    return irfftn(blurred_fft, s=spatial_shape, dim=dims)


def _extract_random_patches_nd_torch(
    tensor: torch.Tensor,
    patch_size: tuple[int, ...],
    num_patches: int,
    device: Any,
) -> torch.Tensor:
    """Extract random N-dimensional patches on the tensor's CUDA device."""
    patches = torch.empty((num_patches, 1, *patch_size), device=device)
    for i in range(num_patches):
        slices = []
        for dim_size, patch_dim in zip(tensor.shape, patch_size):
            start = torch.randint(0, dim_size - patch_dim + 1, (1,), device=device).item()
            slices.append(slice(start, start + patch_dim))
        patches[i, 0, ...] = tensor[tuple(slices)]
    return patches


class _LearnedBlurOperator(DeconvolutionBlurOperator[Any, Any]):
    def __init__(self, conv_cls: Any, ndim: int, kernel_size: int, device: Any) -> None:
        self._module = _LearnedBlurModule(conv_cls, ndim, kernel_size=kernel_size).to(
            device
        )

    def trainable_parameters(self) -> tuple[Any, ...]:
        return tuple(self._module.parameters())

    def train_mode(self) -> None:
        self._module.train()

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return self._module(tensor)


class _FftBlurOperator(DeconvolutionBlurOperator[Any, Any]):
    def __init__(
        self, kernel_shape: tuple[int, ...], sigma: tuple[float, ...], device: Any
    ) -> None:
        self._kernel = _gaussian_kernel_nd_torch(kernel_shape, sigma, device)
        self._device = device

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return _blur_fft_nd_torch(tensor, self._kernel, self._device)


class _GaussianBlurOperator(DeconvolutionBlurOperator[Any, Any]):
    def __init__(
        self,
        conv_fn: Callable[..., torch.Tensor],
        kernel_shape: tuple[int, ...],
        sigma: tuple[float, ...],
        kernel_size: int,
        device: Any,
    ) -> None:
        kernel = _gaussian_kernel_nd_torch(kernel_shape, sigma, device)
        self._conv_fn = conv_fn
        self._conv_kernel = kernel.unsqueeze(0).unsqueeze(0).to(device)
        self._pad_size = kernel_size // 2

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return self._conv_fn(tensor, self._conv_kernel, padding=self._pad_size)


def run_self_supervised_deconvolution(
    normalized_input: torch.Tensor,
    *,
    ndim: int,
    conv_cls: Any,
    conv_fn: Callable[..., torch.Tensor],
    features: tuple[int, int],
    patch_size: tuple[int, ...],
    n_epochs: int,
    mask_fraction: float,
    sigma_noise: float,
    lambda_rec: float,
    lambda_inv: float,
    lambda_bound: float,
    min_val: float,
    max_val: float,
    learning_rate: float,
    blur_mode: DeconvolutionBlurMode,
    blur_sigma: tuple[float, ...],
    blur_kernel_size: int,
    select_loss_targets: Callable[
        [torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor],
        tuple[torch.Tensor, torch.Tensor],
    ],
    log_prefix: str,
    inv_label: str,
    bound_label: str,
    logger: logging.Logger,
) -> torch.Tensor:
    """Train and apply N-dimensional self-supervised deconvolution on a projected tensor."""
    device = normalized_input.device
    img_min_orig, img_max_orig = torch.min(normalized_input), torch.max(normalized_input)
    if img_max_orig > img_min_orig:
        img_norm = (normalized_input - img_min_orig) / (img_max_orig - img_min_orig)
        img_norm = img_norm * (max_val - min_val) + min_val
    else:
        img_norm = torch.full_like(normalized_input, min_val)

    f_model = _SimpleDeconvCNN(conv_cls, features=features).to(device)
    kernel_shape = (blur_kernel_size,) * ndim
    blur_operator = blur_mode.create_operator(
        learned=lambda: _LearnedBlurOperator(conv_cls, ndim, blur_kernel_size, device),
        fft=lambda: _FftBlurOperator(kernel_shape, blur_sigma, device),
        gaussian=lambda: _GaussianBlurOperator(
            conv_fn, kernel_shape, blur_sigma, blur_kernel_size, device
        ),
    )
    optimizer = torch.optim.Adam(
        [*f_model.parameters(), *blur_operator.trainable_parameters()],
        lr=learning_rate,
    )

    spatial_input = img_norm.squeeze(0).squeeze(0)
    log_stride = n_epochs // 10 if n_epochs >= 10 else 1
    for epoch in range(n_epochs):
        f_model.train()
        blur_operator.train_mode()

        current_patch_orig = _extract_random_patches_nd_torch(
            spatial_input, patch_size, 1, device
        )
        mask = (torch.rand_like(current_patch_orig) < mask_fraction).bool()
        noise = (torch.randn_like(current_patch_orig) * sigma_noise).clamp(
            min_val, max_val
        )
        current_patch_masked = torch.where(mask, noise, current_patch_orig)

        f_x_orig = f_model(current_patch_orig).clamp(min_val, max_val)
        f_x_masked = f_model(current_patch_masked).clamp(min_val, max_val)

        g_f_x_orig = blur_operator.apply(f_x_orig)
        g_f_x_masked = blur_operator.apply(f_x_masked)

        loss_rec = F.mse_loss(g_f_x_masked, current_patch_orig)
        target_orig, target_masked = select_loss_targets(
            f_x_orig, f_x_masked, g_f_x_orig, g_f_x_masked
        )

        loss_inv = torch.tensor(0.0, device=device)
        if mask.sum() > 0:
            loss_inv = F.mse_loss(target_orig[mask], target_masked[mask])

        loss_bound = torch.tensor(0.0, device=device)
        if lambda_bound > 0:
            bound_masked = (
                torch.relu(target_masked - max_val) + torch.relu(min_val - target_masked)
            ).mean()
            bound_orig = (
                torch.relu(target_orig - max_val) + torch.relu(min_val - target_orig)
            ).mean()
            loss_bound = (bound_masked + bound_orig) / 2.0

        total_loss = (
            lambda_rec * loss_rec + lambda_inv * loss_inv + lambda_bound * loss_bound
        )

        optimizer.zero_grad()
        total_loss.backward()
        optimizer.step()

        if epoch % log_stride == 0:
            logger.info(
                f"{log_prefix} Epoch {epoch}/{n_epochs}, Loss: {total_loss.item():.4f} "
                f"(Rec: {loss_rec.item():.4f}, {inv_label}: {loss_inv.item():.4f}, "
                f"{bound_label}: {loss_bound.item():.4f})"
            )

    f_model.eval()
    with torch.no_grad():
        deconvolved_norm = f_model(img_norm).clamp(min_val, max_val)

    if img_max_orig > img_min_orig:
        deconvolved_final = (deconvolved_norm - min_val) / (max_val - min_val)
        return deconvolved_final * (img_max_orig - img_min_orig) + img_min_orig
    return torch.full_like(deconvolved_norm, img_min_orig)
