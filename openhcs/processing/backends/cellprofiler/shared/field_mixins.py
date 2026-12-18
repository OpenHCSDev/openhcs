"""Shared frozen dataclass field mixins for CellProfiler backend requests and stats."""

from __future__ import annotations

from collections.abc import Mapping
from python_introspect import dataclass_from_mapping
from dataclasses import MISSING, dataclass, fields
from typing import Annotated, Self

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
        return dataclass_from_mapping(cls, values)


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
class SourceOutputImageNamesFieldsMixin:
    """Shared source and output image name fields."""

    __slots__ = ()

    source_image_name: str
    output_image_name: str

    def _validate_normalized_name(self, field_name: str, value: str) -> None:
        if not value.strip() or value != value.strip():
            raise ValueError(
                f"{type(self).__name__}.{field_name} must be a "
                "normalized non-empty string."
            )

    def __post_init__(self) -> None:
        for declared_field in fields(SourceOutputImageNamesFieldsMixin):
            self._validate_normalized_name(
                declared_field.name, getattr(self, declared_field.name)
            )




@dataclass(frozen=True, kw_only=True)
class ObjectSliceMeasurementFieldsMixin:
    """Shared per-object measurement row slice_index and object_label fields."""

    __slots__ = ()

    slice_index: int
    object_label: int


@dataclass(frozen=True, kw_only=True)
class MeanStdIntensityFieldsMixin:
    """Shared mean and standard-deviation intensity measurement fields."""

    __slots__ = ()

    mean_intensity: float = 0.0
    std_intensity: float = 0.0


@dataclass(frozen=True, kw_only=True)
class ImageIntensitySummaryFieldsMixin(MeanStdIntensityFieldsMixin):
    """Shared whole-image intensity summary measurement fields."""

    __slots__ = ()

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX] = 0
    total_intensity: float = 0.0
    median_intensity: float = 0.0
    mad_intensity: float = 0.0
    min_intensity: float = 0.0
    max_intensity: float = 0.0


@dataclass(frozen=True, kw_only=True)
class AnnotatedFeatureSliceRowFieldsMixin:
    """Shared annotated slice_index and feature_name measurement row fields."""

    __slots__ = ()

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    feature_name: Annotated[str, MeasurementRowAxisField.FEATURE_NAME]
