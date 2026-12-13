"""Shared frozen dataclass field mixins for Torch image/volume projections."""

from __future__ import annotations

from dataclasses import dataclass

from arraypipe.util.lazy_gpu_imports import torch


@dataclass(frozen=True, kw_only=True)
class OriginalNdimProjectionFields:
    """Shared original rank recorded by tensor layout projections."""

    __slots__ = ()

    original_ndim: int


@dataclass(frozen=True, kw_only=True)
class TorchImageProjectionFields(OriginalNdimProjectionFields):
    """Shared fields for 2D/3D/4D Torch image layout projections."""

    __slots__ = ()

    image: torch.Tensor


@dataclass(frozen=True, kw_only=True)
class TorchVolumeProjectionFields(OriginalNdimProjectionFields):
    """Shared fields for 3D/4D/5D Torch volume layout projections."""

    __slots__ = ()

    volume: torch.Tensor
