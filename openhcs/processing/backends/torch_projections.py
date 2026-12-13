"""Shared frozen dataclass field mixins for Torch image/volume projections."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from arraypipe.util.lazy_gpu_imports import torch


@dataclass(frozen=True, kw_only=True)
class OriginalNdimProjectionFields:
    """Shared original rank and layout restoration for Torch tensor projections."""

    __slots__ = ()
    spatial_ndim: ClassVar[int]

    original_ndim: int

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

    __slots__ = ()
    spatial_ndim: ClassVar[int] = 2

    image: torch.Tensor


@dataclass(frozen=True, kw_only=True)
class TorchVolumeProjectionFields(OriginalNdimProjectionFields):
    """Shared fields for 3D/4D/5D Torch volume layout projections."""

    __slots__ = ()
    spatial_ndim: ClassVar[int] = 3

    volume: torch.Tensor
