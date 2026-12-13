from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from typing import Annotated, ClassVar

import numpy as np
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.cellprofiler.thresholding_family.threshold_primitives import (
    GuideThresholdMeasurementField,
    ThresholdMeasurementFeatureRecord,
)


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


@dataclass(frozen=True, kw_only=True)
class ThresholdValuePairFields:
    """Shared final and original threshold scalar pair."""

    final_threshold: float
    original_threshold: float


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdDiagnostics(ThresholdValuePairFields):
    """CellProfiler threshold measurements emitted as runtime facts."""

    weighted_variance: float
    sum_of_entropies: float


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


@dataclass(frozen=True)
class ThresholdDiagnosticFields:
    """Diagnostic fields shared by global and adaptive threshold rows."""

    weighted_variance: float = 0.0
    sum_of_entropies: float = 0.0


@dataclass(frozen=True, kw_only=True)
class CellProfilerThresholdResult(
    ThresholdValuePairFields,
    ThresholdDiagnosticFields,
):
    """Threshold mask and diagnostics from one CP-compatible threshold request."""

    mask: np.ndarray
    guide_threshold: float | None = None
    threshold_scope: CellProfilerThresholdScope = CellProfilerThresholdScope.GLOBAL

    def measurement_record(
        self,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFeatureRecord:
        """Return the exact nominal measurement row for this threshold scope."""

        return ThresholdMethodRowSelectionPolicy.for_enum_member(
            self.threshold_scope
        ).measurement_record(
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
    ThresholdMeasurementFeatureRecord,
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
class AdaptiveObjectThresholdResult(
    GuideThresholdMeasurementField,
    ThresholdMeasurementFields,
):
    """Threshold measurement row emitted only by adaptive thresholding."""


class ThresholdMethodRowSelectionPolicy(
    EnumKeyedStrategyMixin[CellProfilerThresholdScope], ABC, metaclass=AutoRegisterMeta
):
    """Own setting and result-row semantics for one threshold scope."""

    __registry_key__ = "scope_label"
    __enum_member_attr__ = "scope"
    scope: ClassVar[CellProfilerThresholdScope | None] = None
    scope_label: ClassVar[str | None] = None
    measurement_row_type: ClassVar[type[ThresholdMeasurementFeatureRecord]]
    include_guide_threshold: ClassVar[bool]

    def measurement_record(
        self,
        result: CellProfilerThresholdResult,
        *,
        slice_index: int,
    ) -> ThresholdMeasurementFeatureRecord:
        """Project the shared result into this scope's exact row schema."""

        values: dict[str, object] = {
            "slice_index": slice_index,
            "final_threshold": float(result.final_threshold),
            "original_threshold": float(result.original_threshold),
            "weighted_variance": float(result.weighted_variance),
            "sum_of_entropies": float(result.sum_of_entropies),
        }
        self.answer_include_guide_threshold(values, result)
        return self.measurement_row_type(**values)

    @abstractmethod
    def selected_value(self, values: tuple[str, ...]) -> str:
        """Return the CellProfiler threshold-method value active for this scope."""

    def answer_include_guide_threshold(self, values: dict[str, object], result: CellProfilerThresholdResult) -> None:
        """Answer include_guide_threshold branch on openhcs.processing.backends.cellprofiler.thresholding_family.threshold_types.ThresholdMethodRowSelectionPolicy."""
        values['guide_threshold'] = result.guide_threshold


class GlobalThresholdMethodRowSelectionPolicy(ThresholdMethodRowSelectionPolicy):
    """Global thresholding uses the first method row in upgraded CP settings."""

    scope = CellProfilerThresholdScope.GLOBAL
    measurement_row_type = ObjectThresholdResult
    include_guide_threshold = False

    def selected_value(self, values: tuple[str, ...]) -> str:
        return values[0]

    def answer_include_guide_threshold(self, values: dict[str, object], result: CellProfilerThresholdResult) -> None:
        pass


class AdaptiveThresholdMethodRowSelectionPolicy(ThresholdMethodRowSelectionPolicy):
    """Adaptive thresholding uses the local-method row in upgraded CP settings."""

    scope = CellProfilerThresholdScope.ADAPTIVE
    measurement_row_type = AdaptiveObjectThresholdResult
    include_guide_threshold = True

    def selected_value(self, values: tuple[str, ...]) -> str:
        return values[-1]
