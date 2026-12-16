"""Shared CellProfiler morphology structuring-element semantics."""

from __future__ import annotations

from collections.abc import Callable
from enum import Enum
from typing import Annotated, TypeAlias

import numpy as np
from skimage.morphology import (
    ball,
    cube,
    diamond,
    disk,
    octagon,
    octahedron,
    square,
    star,
)


def _octagon(size: int) -> np.ndarray:
    return octagon(size, size)


class StructuringElement(str, Enum):
    """CellProfiler morphology structuring-element shapes."""

    _builder: Callable[[int], np.ndarray]

    def __new__(
        cls, value: str, builder: Callable[[int], np.ndarray]
    ) -> StructuringElement:
        member = str.__new__(cls, value)
        member._value_ = value
        member._builder = builder
        return member

    DISK = ("disk", disk)
    SQUARE = ("square", square)
    DIAMOND = ("diamond", diamond)
    OCTAGON = ("octagon", _octagon)
    STAR = ("star", star)
    BALL = ("ball", ball)
    CUBE = ("cube", cube)
    OCTAHEDRON = ("octahedron", octahedron)

    def build(self, size: int) -> np.ndarray:
        """Return the skimage structuring element for this shape."""
        return self._builder(size)


StructuringElementInput: TypeAlias = Annotated[
    StructuringElement,
    "Footprint shape used to select neighboring pixels for the morphology step.",
]
StructuringElementSize: TypeAlias = Annotated[
    int,
    "Positive footprint radius or extent in pixels.",
]


def build_structuring_element(
    structuring_element: StructuringElement,
    size: int,
) -> np.ndarray:
    """Build the requested skimage structuring element."""
    if size <= 0:
        raise ValueError(f"Structuring element size must be positive: {size!r}")
    if not isinstance(structuring_element, StructuringElement):
        raise TypeError("Structuring element must be a StructuringElement member")
    return structuring_element.build(size)


def adapt_structuring_element_rank(
    footprint: np.ndarray,
    spatial_rank: int,
) -> np.ndarray:
    """Return a footprint compatible with the target spatial rank.

    Lower-rank footprints expand with singleton leading axes so they do not
    operate across spatial axes the setting did not define. Volumetric
    footprints cannot be projected into a plane without changing the declared
    morphology and are rejected.
    """
    if spatial_rank <= 0:
        raise ValueError("spatial_rank must be positive.")
    if footprint.ndim == spatial_rank:
        return footprint
    if footprint.ndim > spatial_rank:
        raise ValueError(
            "Structuring-element rank exceeds the declared spatial domain: "
            f"footprint ndim={footprint.ndim}, spatial rank={spatial_rank}."
        )
    leading_axes = (1,) * (spatial_rank - footprint.ndim)
    return footprint.reshape((*leading_axes, *footprint.shape))
