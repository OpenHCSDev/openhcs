"""Object-outline backend strategies and scaling mode for OverlayOutlines."""

from __future__ import annotations

from abc import abstractmethod
from enum import Enum

import numpy as np
from metaclass_registry import AutoRegisterMeta

from openhcs.processing.backends.cellprofiler.segmentation.outline_rendering import _outline_numba
from openhcs.processing.backends.cellprofiler.shared._backend import (
    CellProfilerBackendStrategyMixin,
    CentrosomeNumpyBackend,
    NumbaNumpyDefaultBackend,
    NumpyNonDefaultBackend,
)


class ObjectOutlineBackendStrategy(
    CellProfilerBackendStrategyMixin,
    metaclass=AutoRegisterMeta,
):
    """Object outline operations keyed by OpenHCS memory type/provider."""


    @abstractmethod
    def outline(self, labels: np.ndarray) -> np.ndarray:
        """Return a labeled inner outline image."""


class NumbaNumpyObjectOutlineBackendStrategy(NumbaNumpyDefaultBackend, ObjectOutlineBackendStrategy):
    """Numba-accelerated NumPy object outline primitives."""
    def prepare_backend(self) -> None:
        labels = np.array([[0, 1, 1], [0, 1, 0], [2, 2, 0]], dtype=np.int32)
        self.outline(labels)

    def outline(self, labels: np.ndarray) -> np.ndarray:
        label_array = np.asarray(labels, dtype=np.int32)
        if label_array.ndim > 2:
            label_array = np.max(label_array, axis=tuple(range(label_array.ndim - 2)))
        if label_array.ndim != 2:
            raise NotImplementedError("Object outlines currently support 2-D labels.")
        return _outline_numba(np.ascontiguousarray(label_array))


class CentrosomeNumpyObjectOutlineBackendStrategy(
    CentrosomeNumpyBackend,
    NumpyNonDefaultBackend,
    NumbaNumpyObjectOutlineBackendStrategy,
):
    """Compatibility provider backed by the absorbed outline primitive."""


class MaxType(Enum):
    """Closed CellProfiler grayscale outline intensity modes."""

    MAX_IMAGE = ("max_image", "Max of image")
    MAX_POSSIBLE = ("max_possible", "Max possible")

    def outline_intensity(self, output: np.ndarray, *, blank_image: bool) -> float:
        """Resolve grayscale outline intensity for this mode."""
        if blank_image or self is MaxType.MAX_POSSIBLE:
            return 1.0
        return float(np.max(output))
