"""Shared frozen dataclass field mixins for CellProfiler backend requests and stats."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import MISSING, dataclass, fields
from typing import Annotated, Self, cast

import numpy as np
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField


@dataclass(frozen=True)
class RuntimeKwargsRecord:
    """Frozen dataclass record decoded directly from a runtime kwargs mapping."""

    __slots__ = ()

    @classmethod
    def from_mapping(cls, kwargs: Mapping[str, object]) -> Self:
        values: dict[str, object] = {}
        for record_field in fields(cls):
            if not record_field.init:
                continue
            if record_field.name in kwargs:
                values[record_field.name] = kwargs[record_field.name]
            elif (
                record_field.default is MISSING
                and record_field.default_factory is MISSING
            ):
                raise KeyError(record_field.name)
        return cast(Callable[..., Self], cls)(**values)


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


@dataclass(frozen=True, kw_only=True)
class ImageOptionalMaskFieldsMixin:
    """Shared image array and optional mask array fields."""

    __slots__ = ()

    image: np.ndarray
    mask: np.ndarray | None


@dataclass(frozen=True, kw_only=True)
class SourceOutputImageNamesFieldsMixin:
    """Shared source and output image name fields."""

    __slots__ = ()

    source_image_name: str
    output_image_name: str


@dataclass(frozen=True, kw_only=True)
class ObjectLabelRangeFieldsMixin:
    """Shared dense label array and label-id range fields."""

    __slots__ = ()

    labels: np.ndarray
    label_range: np.ndarray


@dataclass(frozen=True, kw_only=True)
class ObjectSliceMeasurementFieldsMixin:
    """Shared per-object measurement row slice_index and object_label fields."""

    __slots__ = ()

    slice_index: int
    object_label: int


@dataclass(frozen=True, kw_only=True)
class MinDistanceIntensityFieldsMixin:
    """Shared peak/seed minimum distance and intensity threshold fields."""

    __slots__ = ()

    min_distance: int
    min_intensity: float


@dataclass(frozen=True, kw_only=True)
class MeanStdIntensityFieldsMixin:
    """Shared mean and standard-deviation intensity measurement fields."""

    __slots__ = ()

    mean_intensity: float
    std_intensity: float


@dataclass(frozen=True, kw_only=True)
class AnnotatedFeatureSliceRowFieldsMixin:
    """Shared annotated slice_index and feature_name measurement row fields."""

    __slots__ = ()

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    feature_name: Annotated[str, MeasurementRowAxisField.FEATURE_NAME]
