"""Typed CellProfiler measurement target-scope controls."""

from __future__ import annotations

from enum import Enum
from types import MappingProxyType

from openhcs._presence import OptionalPresence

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


def coerce_cellprofiler_measurement_target_scope(
    value: CellProfilerMeasurementTargetScope | str | None,
    default: CellProfilerMeasurementTargetScope,
) -> CellProfilerMeasurementTargetScope:
    """Coerce an invocation value into a closed measurement target scope."""
    for present_value in OptionalPresence.from_optional(value):
        if isinstance(present_value, CellProfilerMeasurementTargetScope):
            return present_value
        return CellProfilerMeasurementTargetScope(str(present_value))
    return default
