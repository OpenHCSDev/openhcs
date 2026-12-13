from __future__ import annotations

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class PlaneStats:
    """Base summary row for operations reported per runtime plane."""

    slice_index: int


@dataclass(frozen=True)
class PlaneObjectCountStats(PlaneStats):
    """Per-plane object-count summary row."""

    object_count: int


@dataclass(frozen=True, kw_only=True)
class ObjectRemovalStats(PlaneStats):
    """Shared object-removal count summary."""

    original_object_count: int
    objects_removed: int


@dataclass(frozen=True)
class ObjectCountTransitionStats(PlaneStats):
    """Shared input/output object-count transition summary."""

    input_object_count: int
    output_object_count: int


def positive_dense_label_count(labels: np.ndarray) -> int:
    """Return the count of positive labels present in a dense label image."""
    return int(len(np.unique(labels)) - (1 if 0 in labels else 0))
