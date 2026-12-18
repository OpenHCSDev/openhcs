"""Shared frozen dataclass field mixins for Torch image/volume projections."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar, Self

from arraypipe.payload.lazy_gpu_imports import torch


@dataclass(frozen=True, kw_only=True)
class OriginalNdimProjectionFields:
    """Shared original rank and layout restoration for Torch tensor projections."""

    spatial_ndim: ClassVar[int]

    original_ndim: int

    @classmethod
    def _prepare_tensor(cls, tensor: torch.Tensor) -> torch.Tensor:
        return tensor.float()

    @classmethod
    def _normalize_batched_tensor(cls, tensor: torch.Tensor) -> torch.Tensor:
        return tensor.unsqueeze(1)

    @classmethod
    def _normalize_tensor(cls, tensor: torch.Tensor) -> torch.Tensor:
        prepared = cls._prepare_tensor(tensor)
        if prepared.ndim == cls.spatial_ndim:
            return prepared.unsqueeze(0).unsqueeze(0)
        if prepared.ndim == cls.spatial_ndim + 1:
            return cls._normalize_batched_tensor(prepared)
        if prepared.ndim == cls.spatial_ndim + 2:
            return prepared
        raise ValueError(
            f"Unsupported {cls.__name__} input ndim: {prepared.ndim} "
            f"(expected {cls.spatial_ndim}, {cls.spatial_ndim + 1}, or {cls.spatial_ndim + 2})."
        )

    def _should_squeeze_channel(self) -> bool:
        return True

    def restore(self, tensor: torch.Tensor) -> torch.Tensor:
        """Restore ``tensor`` back to ``original_ndim`` layout."""
        if self.original_ndim == self.spatial_ndim:
            return tensor.squeeze(0).squeeze(0)
        if (
            self.original_ndim == self.spatial_ndim + 1
            and self._should_squeeze_channel()
        ):
            return tensor.squeeze(1)
        return tensor


@dataclass(frozen=True, kw_only=True)
class TorchImageProjectionFields(OriginalNdimProjectionFields):
    """Shared fields for 2D/3D/4D Torch image layout projections."""

    spatial_ndim: ClassVar[int] = 2

    image: torch.Tensor

    @classmethod
    def from_image(cls, image: torch.Tensor) -> Self:
        return cls(original_ndim=image.ndim, image=cls._normalize_tensor(image))


@dataclass(frozen=True, kw_only=True)
class TorchVolumeProjectionFields(OriginalNdimProjectionFields):
    """Shared fields for 3D/4D/5D Torch volume layout projections."""

    spatial_ndim: ClassVar[int] = 3

    volume: torch.Tensor

    @classmethod
    def from_volume(cls, image_volume: torch.Tensor) -> Self:
        return cls(
            original_ndim=image_volume.ndim,
            volume=cls._normalize_tensor(image_volume),
        )

    def restore_mask_shape(self, segmentation_mask: torch.Tensor) -> torch.Tensor:
        if self.original_ndim == 3:
            return segmentation_mask
        if self.original_ndim == 4:
            return segmentation_mask.unsqueeze(0)
        return segmentation_mask.unsqueeze(0).unsqueeze(0)
