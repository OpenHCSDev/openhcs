"""Typed CellProfiler measurement target-scope controls."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType

from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementScopeSelection,
)


CELLPROFILER_SCOPE_NAMES = MappingProxyType(
    {
        MeasurementScope.SAMPLE: "Image",
        MeasurementScope.RUN: "Experiment",
    }
)
"""CellProfiler's table names for the kernel's sample and run scopes."""


class CellProfilerMeasurementTargetScope(str, Enum):
    """Closed measurement target scopes used by CellProfiler modules."""

    IMAGE = "image"
    OBJECT = "object"
    BOTH = "both"

    @property
    def measurement_scope_selection(self) -> MeasurementScopeSelection:
        """Return the OpenHCS measurement scopes represented by this target."""
        match self:
            case CellProfilerMeasurementTargetScope.IMAGE:
                return MeasurementScopeSelection.of(MeasurementScope.SAMPLE)
            case CellProfilerMeasurementTargetScope.OBJECT:
                return MeasurementScopeSelection.of(MeasurementScope.OBJECT)
            case CellProfilerMeasurementTargetScope.BOTH:
                return MeasurementScopeSelection.of(
                    MeasurementScope.SAMPLE,
                    MeasurementScope.OBJECT,
                )
        raise TypeError(f"Unsupported CellProfiler measurement target {self!r}.")


class ValuePresence12(ABC):
    """Presence family for value in coerce_cellprofiler_measurement_target_scope."""

    @abstractmethod
    def for_value_coerce_cellprofiler_measurement_target_scope(self, default: CellProfilerMeasurementTargetScope) -> CellProfilerMeasurementTargetScope:
        """Apply value presence in coerce_cellprofiler_measurement_target_scope."""
        ...

    @classmethod
    def from_optional(cls, value: CellProfilerMeasurementTargetScope | str | None) -> ValuePresence12:
        return AbsentValuePresence12() if value is None else HeldValuePresence12(value)


@dataclass(frozen=True)
class AbsentValuePresence12(ValuePresence12):
    """Absent `ValuePresence12` carrying no value."""

    def for_value_coerce_cellprofiler_measurement_target_scope(self, default: CellProfilerMeasurementTargetScope) -> CellProfilerMeasurementTargetScope:
        return default


@dataclass(frozen=True)
class HeldValuePresence12(ValuePresence12):
    """Held `ValuePresence12` carrying its present value."""

    value: CellProfilerMeasurementTargetScope | str

    def for_value_coerce_cellprofiler_measurement_target_scope(self, default: CellProfilerMeasurementTargetScope) -> CellProfilerMeasurementTargetScope:
        if isinstance(self.value, CellProfilerMeasurementTargetScope):
            return self.value
        return CellProfilerMeasurementTargetScope(str(self.value))


def coerce_cellprofiler_measurement_target_scope(
    value: ValuePresence12,
    default: CellProfilerMeasurementTargetScope,
) -> CellProfilerMeasurementTargetScope:
    """Coerce an invocation value into a closed measurement target scope."""
    return value.for_value_coerce_cellprofiler_measurement_target_scope(default)
