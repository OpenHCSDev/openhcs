"""Single runtime owner for optional skan skeleton-graph loading.

skan's CSR backend imports Numba at module load time, so loading skan when
Numba/llvmlite is unavailable (including under Windows Smart App Control)
fails with OSError or ModuleNotFoundError. Probe skan once here so callers
never duplicate lazy imports or fail during function catalog discovery.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Sequence
from typing import NoReturn, Protocol

import numpy as np
import pandas as pd

from openhcs.utils.numba_runtime import NUMBA_RUNTIME

SkeletonSpacing = float | Sequence[float]


class SkeletonGraphLike(Protocol):
    """Minimal protocol satisfied by ``skan.Skeleton``."""

    n_paths: int

    def path_coordinates(self, index: int) -> np.ndarray:
        """Return ordered coordinates for branch ``index``."""

    def path_label_image(self) -> np.ndarray:
        """Return integer label array mapping pixels to branch ids."""


class SkanRuntime(ABC):
    """Nominal owner for whether skan can construct and summarize skeletons."""

    @property
    @abstractmethod
    def is_available(self) -> bool:
        """Whether skan loaded cleanly."""

    @property
    @abstractmethod
    def version(self) -> str:
        """Installed skan version, or 'unavailable' when skan cannot load."""

    @abstractmethod
    def create_skeleton(
        self,
        skeleton: np.ndarray,
        *,
        spacing: SkeletonSpacing = 1,
    ) -> SkeletonGraphLike:
        """Construct a skan.Skeleton for ``skeleton``."""

    @abstractmethod
    def summarize_skeleton(
        self,
        skeleton_graph: SkeletonGraphLike,
        *,
        separator: str = "_",
    ) -> pd.DataFrame:
        """Run skan.summarize on ``skeleton_graph``."""


class AvailableSkanRuntime(SkanRuntime):
    """Active skan runtime backed by the imported skan package."""

    def __init__(
        self,
        *,
        skeleton_cls: Callable[..., SkeletonGraphLike],
        summarize_fn: Callable[..., pd.DataFrame],
        version: str,
    ) -> None:
        self._skeleton_cls = skeleton_cls
        self._summarize_fn = summarize_fn
        self._version = version

    @property
    def is_available(self) -> bool:
        return True

    @property
    def version(self) -> str:
        return self._version

    def create_skeleton(
        self,
        skeleton: np.ndarray,
        *,
        spacing: SkeletonSpacing = 1,
    ) -> SkeletonGraphLike:
        return self._skeleton_cls(skeleton, spacing=spacing)

    def summarize_skeleton(
        self,
        skeleton_graph: SkeletonGraphLike,
        *,
        separator: str = "_",
    ) -> pd.DataFrame:
        return self._summarize_fn(skeleton_graph, separator=separator)


class UnavailableSkanRuntime(SkanRuntime):
    """Fallback owner when skan or its Numba/llvmlite dependency cannot load."""

    def __init__(self, *, reason: str) -> None:
        self.reason = reason

    @property
    def is_available(self) -> bool:
        return False

    @property
    def version(self) -> str:
        return "unavailable"

    def _raise_unavailable(self) -> NoReturn:
        raise RuntimeError(
            f"skan skeleton analysis is unavailable in this environment: {self.reason}"
        )

    def create_skeleton(
        self,
        skeleton: np.ndarray,
        *,
        spacing: SkeletonSpacing = 1,
    ) -> SkeletonGraphLike:
        self._raise_unavailable()

    def summarize_skeleton(
        self,
        skeleton_graph: SkeletonGraphLike,
        *,
        separator: str = "_",
    ) -> pd.DataFrame:
        self._raise_unavailable()


def _load_skan_runtime() -> SkanRuntime:
    try:
        import skan
        from skan import Skeleton, summarize
    except (ModuleNotFoundError, OSError) as exc:
        return UnavailableSkanRuntime(reason=f"{type(exc).__name__}: {exc}")
    return AvailableSkanRuntime(
        skeleton_cls=Skeleton,
        summarize_fn=summarize,
        version=skan.__version__,
    )


def _probe_skan_runtime() -> SkanRuntime:
    return NUMBA_RUNTIME.when_available(
        _load_skan_runtime,
        on_unavailable=lambda reason: UnavailableSkanRuntime(
            reason=f"skan requires Numba ({reason})"
        ),
    )


SKAN_RUNTIME: SkanRuntime = _probe_skan_runtime()

__all__ = [
    "AvailableSkanRuntime",
    "SKAN_RUNTIME",
    "SkanRuntime",
    "SkeletonGraphLike",
    "SkeletonSpacing",
    "UnavailableSkanRuntime",
]
