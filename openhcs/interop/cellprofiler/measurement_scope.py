"""Typed CellProfiler measurement target-scope controls."""

from __future__ import annotations

from enum import Enum
from types import MappingProxyType

from arraypipe.measurements.runtime_measurements import (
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

    _measurement_scope_selection: MeasurementScopeSelection

    IMAGE = ("image", MeasurementScopeSelection.of(MeasurementScope.SAMPLE))
    OBJECT = ("object", MeasurementScopeSelection.of(MeasurementScope.OBJECT))
    BOTH = (
        "both",
        MeasurementScopeSelection.of(
            MeasurementScope.SAMPLE,
            MeasurementScope.OBJECT,
        ),
    )

    def __new__(
        cls, label: str, *extra: MeasurementScopeSelection
    ) -> CellProfilerMeasurementTargetScope:
        member = str.__new__(cls, label)
        member._value_ = label
        (member._measurement_scope_selection,) = extra
        return member

    @property
    def measurement_scope_selection(self) -> MeasurementScopeSelection:
        """Return the OpenHCS measurement scopes represented by this target."""
        return self._measurement_scope_selection


def coerce_cellprofiler_measurement_target_scope(
    value: CellProfilerMeasurementTargetScope | str | None,
    default: CellProfilerMeasurementTargetScope,
) -> CellProfilerMeasurementTargetScope:
    """Coerce an invocation value into a closed measurement target scope."""
    return default if value is None else CellProfilerMeasurementTargetScope(value)
