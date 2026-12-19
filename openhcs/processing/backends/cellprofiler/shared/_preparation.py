"""Declared persistent kernel work shared by registry and callable preparation."""

from __future__ import annotations

import math

import numpy as np
from arraypipe.payload.image_uint8_conversion import RegisteredNumbaKernelPreparation
from arraypipe.object_labels.object_label_storage import DenseArrayObjectLabelStorageStrategy
from arraypipe.object_labels.runtime_object_label_domains import ObjectLabelDomain
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelVariantData,
)

from openhcs.processing.backends.cellprofiler.shared.perf_fixtures import capture_enabled


def warmup_label_payload(
    labels: np.ndarray,
    *,
    declared_object_ids: tuple[int, ...] | None = None,
) -> ObjectLabelPayload:
    """Wrap a dense warmup label array into an ``ObjectLabelPayload``."""
    return ObjectLabelPayload(
        variant_data=ObjectLabelVariantData(labels=labels),
        domain=(
            ObjectLabelDomain(declared_object_ids=declared_object_ids)
            if declared_object_ids is not None
            else ObjectLabelDomain()
        ),
    )


def warmup_image_and_labels(
    shape: tuple[int, ...],
    regions: tuple[tuple[slice, ...], ...],
    *,
    dtype: type[np.floating] | np.dtype = np.float32,
    zero_image: bool = False,
) -> tuple[np.ndarray, np.ndarray]:
    """Build a synthetic warmup image and labeled box mask for Numba preparation."""
    image = (
        np.zeros(shape, dtype=dtype)
        if zero_image
        else np.linspace(0.0, 1.0, math.prod(shape), dtype=dtype).reshape(shape)
    )
    labels = np.zeros(shape, dtype=np.int32)
    for label_id, region in enumerate(regions, start=1):
        labels[region] = label_id
    return image, labels


def warmup_image_and_label_payload(
    shape: tuple[int, ...],
    regions: tuple[tuple[slice, ...], ...],
    *,
    declared_object_ids: tuple[int, ...] | None = None,
    dtype: type[np.floating] | np.dtype = np.float32,
    zero_image: bool = False,
) -> tuple[np.ndarray, ObjectLabelPayload]:
    """Build a synthetic warmup image and wrapped ``ObjectLabelPayload``."""
    image, labels = warmup_image_and_labels(
        shape,
        regions,
        dtype=dtype,
        zero_image=zero_image,
    )
    return image, warmup_label_payload(
        labels,
        declared_object_ids=declared_object_ids,
    )


class CellProfilerCallableKernelPreparation(RegisteredNumbaKernelPreparation):
    """Keep CellProfiler fixture capture in the parent processing hook."""

    @classmethod
    def can_prepare_in_child(cls) -> bool:
        """Keep opt-in fixture writes out of cache-only children."""
        if capture_enabled():
            return False
        return super().can_prepare_in_child()

    @classmethod
    def prepare_registered_family(cls) -> None:
        if capture_enabled():
            return
        DenseArrayObjectLabelStorageStrategy.prepare_coordinates()
        super().prepare_registered_family()
