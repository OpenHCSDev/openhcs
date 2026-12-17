"""Shared nominal contracts and N-D PyTorch implementation for self-supervised deconvolution."""

from __future__ import annotations

from openhcs.processing.backends.processors.image_stack_operations import BackendArray

import logging
from abc import ABC, abstractmethod
from collections.abc import Callable
from enum import Enum
from typing import Generic, TypeVar

from arraypipe.util.import_utils import create_placeholder_class, optional_import_or_none
from arraypipe.util.lazy_gpu_imports import torch

from openhcs.processing.backends.torch_projections import OriginalNdimProjectionFields

nn = optional_import_or_none("torch.nn") if torch else None
F = optional_import_or_none("torch.nn.functional") if torch else None
if torch:
    from torch.fft import irfftn, rfftn
else:
    irfftn = None
    rfftn = None

logger = logging.getLogger(__name__)

TensorT = TypeVar("TensorT")
ParamT = TypeVar("ParamT")
BlurOperatorT = TypeVar("BlurOperatorT")

_PlaceholderModule = create_placeholder_class(
    "Module",
    base_class=nn.Module if nn else None,
    required_library="PyTorch",
)


class _TorchModuleMeta(type):
    def __new__(
        mcls,
        name: str,
        bases: tuple[type, ...],
        namespace: dict[str, object],
    ) -> type:
        if not bases:
            return super().__new__(mcls, name, bases, namespace)
        runtime_bases = tuple(
            _PlaceholderModule if base is nnModule else base for base in bases
        )
        return type(_PlaceholderModule)(name, runtime_bases, namespace)


class nnModule(metaclass=_TorchModuleMeta):
    def parameters(self) -> tuple[BackendArray, ...]:
        raise NotImplementedError

    def train(self, mode: bool = True) -> nnModule:
        raise NotImplementedError

    def eval(self) -> nnModule:
        raise NotImplementedError

    def to(self, device: object) -> nnModule:
        raise NotImplementedError

    def __call__(self, *args: BackendArray) -> BackendArray:
        raise NotImplementedError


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


class _SimpleDeconvolutionCNN(nnModule):
    """Three-layer N-D CNN used by self-supervised 2D and 3D deconvolution."""

    def __init__(
        self,
        conv_cls,
        *,
        in_channels: int = 1,
        out_channels: int = 1,
        features: tuple[int, int],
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
    """Trainable N-D convolutional blur kernel initialized to a uniform average."""

    def __init__(self, conv_cls, *, spatial_ndim: int, kernel_size: int = 3) -> None:
        super().__init__()
        self.blur_conv = conv_cls(
            1, 1, kernel_size=kernel_size, padding=kernel_size // 2, bias=False
        )
        if kernel_size > 0:
            kernel_shape = (kernel_size,) * spatial_ndim
            weights = torch.ones(*kernel_shape)
            weights = weights / weights.sum()
            self.blur_conv.weight.data = weights.reshape(1, 1, *kernel_shape)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.blur_conv(x)


def _gaussian_kernel_nd_torch(
    shape: tuple[int, ...],
    sigma: tuple[float, ...],
    device,
) -> torch.Tensor:
    """Generate a normalized separable N-D Gaussian kernel."""
    ndim = len(shape)
    kernel: torch.Tensor | None = None
    for axis, (size, axis_sigma) in enumerate(zip(shape, sigma)):
        coords = (
            torch.arange(size, dtype=torch.float32, device=device)
            - (size - 1) / 2.0
        )
        axis_kernel = torch.exp(-(coords**2) / (2 * axis_sigma**2))
        view_shape = [1] * ndim
        view_shape[axis] = size
        axis_view = axis_kernel.reshape(view_shape)
        kernel = axis_view if kernel is None else kernel * axis_view
    assert kernel is not None
    return kernel / torch.sum(kernel)


def _blur_fft_nd_torch(
    tensor: torch.Tensor,
    kernel: torch.Tensor,
    device,
) -> torch.Tensor:
    """FFT-based N-D blur convolution for ``(B, 1, *spatial)`` tensors."""
    spatial_shape = tensor.shape[2:]
    kernel_shape = kernel.shape
    pad_spec: list[int] = []
    for dim_size, ker_size in zip(reversed(spatial_shape), reversed(kernel_shape)):
        pad_spec.extend(((dim_size - ker_size) // 2, (dim_size - ker_size + 1) // 2))
    kernel_padded = F.pad(kernel, tuple(pad_spec)).unsqueeze(0).unsqueeze(0)
    dims = tuple(range(-len(spatial_shape), 0))
    tensor_fft = rfftn(tensor, dim=dims)
    kernel_fft = rfftn(kernel_padded.to(device), dim=dims)
    return irfftn(tensor_fft * kernel_fft, s=spatial_shape, dim=dims)


def _extract_random_patches_nd_torch(
    spatial_tensor: torch.Tensor,
    patch_size: tuple[int, ...],
    num_patches: int,
    device,
) -> torch.Tensor:
    """Extract random N-D patches natively on the tensor's device."""
    spatial_shape = spatial_tensor.shape
    patches = torch.empty((num_patches, 1, *patch_size), device=device)
    for i in range(num_patches):
        slices = tuple(
            slice(
                start := torch.randint(0, dim_size - p_size + 1, (1,), device=device).item(),
                start + p_size,
            )
            for dim_size, p_size in zip(spatial_shape, patch_size)
        )
        patches[i, 0, ...] = spatial_tensor[slices]
    return patches


class _LearnedBlurOperator(DeconvolutionBlurOperator[BackendArray, BackendArray]):
    def __init__(self, conv_cls, *, spatial_ndim: int, kernel_size: int, device) -> None:
        self._module = _LearnedBlurModule(
            conv_cls, spatial_ndim=spatial_ndim, kernel_size=kernel_size
        ).to(device)

    def trainable_parameters(self) -> tuple[nn.Parameter, ...]:
        return tuple(self._module.parameters())

    def train_mode(self) -> None:
        self._module.train()

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return self._module(tensor)


class _FftBlurOperator(DeconvolutionBlurOperator[BackendArray, BackendArray]):
    def __init__(
        self,
        *,
        kernel_shape: tuple[int, ...],
        sigmas: tuple[float, ...],
        device,
    ) -> None:
        self._device = device
        self._kernel = _gaussian_kernel_nd_torch(kernel_shape, sigmas, device)

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return _blur_fft_nd_torch(tensor, self._kernel, self._device)


class _GaussianBlurOperator(DeconvolutionBlurOperator[BackendArray, BackendArray]):
    def __init__(
        self,
        conv_fn,
        *,
        kernel_shape: tuple[int, ...],
        sigmas: tuple[float, ...],
        pad_size: int,
        device,
    ) -> None:
        kernel = _gaussian_kernel_nd_torch(kernel_shape, sigmas, device)
        self._conv_fn = conv_fn
        self._conv_kernel = kernel.unsqueeze(0).unsqueeze(0).to(device)
        self._pad_size = pad_size

    def apply(self, tensor: torch.Tensor) -> torch.Tensor:
        return self._conv_fn(tensor, self._conv_kernel, padding=self._pad_size)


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


def run_self_supervised_deconvolution(
    raw_tensor: torch.Tensor,
    *,
    project: Callable[[torch.Tensor], tuple[OriginalNdimProjectionFields, torch.Tensor]],
    conv_cls,
    conv_fn,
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
    blur_sigmas: tuple[float, ...],
    blur_kernel_size: int,
    invariance_on_deconvolved: bool,
    log_label: str,
) -> torch.Tensor:
    """Shared self-supervised N-D deconvolution training and inference pipeline."""
    device = raw_tensor.device
    if device.type != "cuda":
        raise RuntimeError(f"@torch_func requires CUDA tensor, got device: {device}")

    projection, projected_tensor = project(raw_tensor)
    spatial_ndim = len(patch_size)
    img_min_orig, img_max_orig = torch.min(projected_tensor), torch.max(projected_tensor)
    if img_max_orig > img_min_orig:
        img_norm = (projected_tensor - img_min_orig) / (img_max_orig - img_min_orig)
        img_norm = img_norm * (max_val - min_val) + min_val
    else:
        img_norm = torch.full_like(projected_tensor, min_val)

    f_model = _SimpleDeconvolutionCNN(conv_cls, features=features).to(device)
    kernel_shape = (blur_kernel_size,) * spatial_ndim
    blur_operator = blur_mode.create_operator(
        learned=lambda: _LearnedBlurOperator(
            conv_cls,
            spatial_ndim=spatial_ndim,
            kernel_size=blur_kernel_size,
            device=device,
        ),
        fft=lambda: _FftBlurOperator(
            kernel_shape=kernel_shape,
            sigmas=blur_sigmas,
            device=device,
        ),
        gaussian=lambda: _GaussianBlurOperator(
            conv_fn,
            kernel_shape=kernel_shape,
            sigmas=blur_sigmas,
            pad_size=blur_kernel_size // 2,
            device=device,
        ),
    )
    optimizer = torch.optim.Adam(
        [*f_model.parameters(), *blur_operator.trainable_parameters()],
        lr=learning_rate,
    )

    spatial_norm = img_norm.squeeze(0).squeeze(0)
    log_interval = n_epochs // 10 if n_epochs >= 10 else 1
    for epoch in range(n_epochs):
        f_model.train()
        blur_operator.train_mode()

        current_patch_orig = _extract_random_patches_nd_torch(
            spatial_norm, patch_size, 1, device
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

        target_orig, target_masked = (
            (f_x_orig, f_x_masked)
            if invariance_on_deconvolved
            else (g_f_x_orig, g_f_x_masked)
        )
        loss_inv = torch.tensor(0.0, device=device)
        if mask.sum() > 0:
            loss_inv = F.mse_loss(target_orig[mask], target_masked[mask])

        loss_bound = torch.tensor(0.0, device=device)
        if invariance_on_deconvolved or lambda_bound > 0:
            loss_bound = (
                (
                    torch.relu(target_masked - max_val)
                    + torch.relu(min_val - target_masked)
                ).mean()
                + (
                    torch.relu(target_orig - max_val)
                    + torch.relu(min_val - target_orig)
                ).mean()
            ) / 2.0

        total_loss = (
            lambda_rec * loss_rec
            + lambda_inv * loss_inv
            + lambda_bound * loss_bound
        )

        optimizer.zero_grad()
        total_loss.backward()
        optimizer.step()

        if epoch % log_interval == 0:
            logger.info(
                f"{log_label} Epoch {epoch}/{n_epochs}, Loss: {total_loss.item():.4f} "
                f"(Rec: {loss_rec.item():.4f}, Inv: {loss_inv.item():.4f}, Bound: {loss_bound.item():.4f})"
            )

    f_model.eval()
    with torch.no_grad():
        deconvolved_norm = f_model(img_norm).clamp(min_val, max_val)

    if img_max_orig > img_min_orig:
        deconvolved_final = (deconvolved_norm - min_val) / (max_val - min_val)
        deconvolved_final = (
            deconvolved_final * (img_max_orig - img_min_orig) + img_min_orig
        )
    else:
        deconvolved_final = torch.full_like(deconvolved_norm, img_min_orig)

    return projection.restore(deconvolved_final)
