"""Shared frozen dataclass field mixins for CellProfiler backend requests and stats."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Annotated

import numpy as np
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField


@dataclass(frozen=True)
class ImageLabelsFieldsMixin:
    """Shared 2D/3D image and object-label array fields."""

    __slots__ = ()

    image: np.ndarray
    labels: np.ndarray


@dataclass(frozen=True)
class ImageMaskFieldsMixin:
    """Shared image and binary mask array fields."""

    __slots__ = ()

    image: np.ndarray
    mask: np.ndarray


@dataclass(frozen=True)
class AnnotatedSliceObjectCountStatsMixin:
    """Shared measurement-row slice_index and object_count summary fields."""

    __slots__ = ()

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    object_count: int
