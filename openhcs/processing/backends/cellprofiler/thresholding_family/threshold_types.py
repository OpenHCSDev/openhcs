from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Annotated

import numpy as np
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import (
    MeasurementFeatureRecord,
)

from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum


class CellProfilerThresholdScope(Enum):
    """Closed CP global/adaptive threshold scope."""

    GLOBAL = "Global"
    ADAPTIVE = "Adaptive"

    @classmethod
    def from_module(
        cls,
        module: ModuleBlock,
    ) -> CellProfilerThresholdScope | None:
        """Return the threshold scope declared by one CellProfiler module."""

        value = CellProfilerModuleSettings.setting_value(module, "Threshold strategy")
        if value is None:
            return None
        return coerce_cellprofiler_enum(cls, value)

    def selected_value(self, values: tuple[str, ...]) -> str:
        """Return the CellProfiler threshold-method value active for this scope."""
        return values[0] if self is CellProfilerThresholdScope.GLOBAL else values[-1]

    def measurement_record(
        self,
        result: CellProfilerThresholdResult,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFields:
        """Project the shared result into this scope's exact row schema."""
        values: dict[str, object] = {
            "slice_index": slice_index,
            "final_threshold": float(result.final_threshold),
            "original_threshold": float(result.original_threshold),
            "weighted_variance": float(result.weighted_variance),
            "sum_of_entropies": float(result.sum_of_entropies),
        }
        if self is CellProfilerThresholdScope.ADAPTIVE:
            values["guide_threshold"] = result.guide_threshold
            return AdaptiveObjectThresholdResult(**values)
        return ObjectThresholdResult(**values)




@dataclass(frozen=True)
class ThresholdDiagnosticFields:
    """Diagnostic fields shared by global and adaptive threshold rows."""

    weighted_variance: float = 0.0
    sum_of_entropies: float = 0.0


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdDiagnostics(ThresholdDiagnosticFields):
    """CellProfiler threshold measurements emitted as runtime facts."""

    final_threshold: float
    original_threshold: float


def threshold_mask_for_image_domain(
    mask: np.ndarray, image_shape: tuple[int, ...], *, context: str
) -> np.ndarray | None:
    """Return the semantic threshold mask, dropping explicit all-true masks."""
    mask_array = np.asarray(mask, dtype=np.bool_)
    if mask_array.shape != image_shape:
        raise ValueError(
            f"{context} mask must match the image shape; got mask {mask_array.shape!r} for image {image_shape!r}."
        )
    if bool(np.all(mask_array)):
        return None
    return mask_array


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdResult(CellProfilerThresholdDiagnostics):
    """Threshold mask and diagnostics from one CP-compatible threshold request."""

    mask: np.ndarray
    guide_threshold: float | None = None
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL

    def measurement_record(
        self,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFields:
        """Return the exact nominal measurement row for this threshold scope."""

        return self.threshold_scope.measurement_record(
            self,
            slice_index=slice_index,
        )

    def measurement_rows(
        self,
        *,
        slice_index: int = 0,
    ) -> DataclassMeasurementColumnarRows:
        """Return schema-bearing rows without mirroring the result fields."""

        record = self.measurement_record(slice_index=slice_index)
        return DataclassMeasurementColumnarRows((record,), row_type=type(record))


def clip_threshold(
    threshold: float, threshold_min: float, threshold_max: float
) -> float:
    return float(min(max(float(threshold), threshold_min), threshold_max))


ThresholdScope = CellProfilerThresholdScope


@dataclass(frozen=True, kw_only=True)
class ThresholdMeasurementFields(
    MeasurementFeatureRecord,
    ThresholdDiagnosticFields,
):
    """Fields shared by every threshold measurement row schema."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    final_threshold: float
    original_threshold: float = 0.0


@dataclass(frozen=True)
class ObjectThresholdResult(ThresholdMeasurementFields):
    """Threshold measurement row emitted by global thresholding."""


@dataclass(frozen=True)
class AdaptiveObjectThresholdResult(ThresholdMeasurementFields):
    """Threshold measurement row emitted only by adaptive thresholding."""

    guide_threshold: float = 0.0
