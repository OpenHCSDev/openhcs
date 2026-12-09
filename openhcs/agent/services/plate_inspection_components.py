from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from openhcs.agent.dto.plate_inspection_summary_dto import (
    PlateInspectionBounds,
    PlateInspectionComponentSummary,
    PlateInspectionComponentValue,
    PlateInspectionValueSource,
)
from openhcs.constants.constants import Backend
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.dataset_sources.metadata_component_values import MetadataComponentValueSet

_PLATE_METADATA_ERRORS: tuple[type[Exception], ...] = (
    OSError,
    LookupError,
    ValueError,
    TypeError,
    RuntimeError,
)


class PlateInspectionBackendProjection:
    """Project backend declarations to stable string names."""

    @staticmethod
    def names(backends: Sequence[Backend]) -> tuple[str, ...]:
        return tuple(backend.value for backend in backends)


@dataclass(frozen=True)
class PlateInspectionComponentEntrySet:
    """Nominal value set for one HCS component axis."""

    component: type[Axis]
    values: tuple[PlateInspectionComponentValue, ...] = ()

    @classmethod
    def empty(
        cls,
        component: type[Axis],
    ) -> PlateInspectionComponentEntrySet:
        return cls(component=component)

    @classmethod
    def parsed(
        cls,
        component: type[Axis],
        keys: tuple[str, ...],
    ) -> PlateInspectionComponentEntrySet:
        return cls(
            component=component,
            values=tuple(
                PlateInspectionComponentValue(
                    key=key,
                    declared_in_metadata=False,
                    observed_in_filenames=True,
                )
                for key in keys
            ),
        )

    @classmethod
    def metadata(
        cls,
        component: type[Axis],
        values: Mapping[str, str | None],
    ) -> PlateInspectionComponentEntrySet:
        return cls(
            component=component,
            values=tuple(
                PlateInspectionComponentValue(
                    key=str(key),
                    label=None if value is None else str(value),
                    declared_in_metadata=True,
                    observed_in_filenames=False,
                )
                for key, value in values.items()
            ),
        )

    def keys(self) -> tuple[str, ...]:
        return tuple(value.key for value in self.values)

    def contains(self, key: str) -> bool:
        return any(value.key == key for value in self.values)

    def label_for(self, key: str) -> str | None:
        for value in self.values:
            if value.key == key:
                return value.label
        return None


@dataclass(frozen=True)
class PlateInspectionComponentCollection:
    """Nominal collection of all inspected HCS component value sets."""

    entries: tuple[PlateInspectionComponentEntrySet, ...]

    @classmethod
    def empty(cls) -> PlateInspectionComponentCollection:
        return cls(
            tuple(
                PlateInspectionComponentEntrySet.empty(component)
                for component in AxisFamily.active().axes
            )
        )

    def for_component(
        self,
        component: type[Axis],
    ) -> PlateInspectionComponentEntrySet:
        for entry in self.entries:
            if entry.component is component:
                return entry
        return PlateInspectionComponentEntrySet.empty(component)


class PlateInspectionComponentMetadataAccess:
    """Read component maps through the microscope metadata handler contract."""

    def collect(
        self,
        metadata_handler: MetadataHandler,
        plate_path: Path,
    ) -> PlateInspectionComponentCollection:
        return PlateInspectionMetadataComponentProjection.from_value_set(
            metadata_handler.component_value_set(plate_path)
        )


class PlateInspectionMetadataComponentProjection:
    """Project the microscope metadata value set into inspection component entries."""

    @staticmethod
    def from_value_set(
        component_values: MetadataComponentValueSet,
    ) -> PlateInspectionComponentCollection:
        return PlateInspectionComponentCollection(
            tuple(
                PlateInspectionComponentEntrySet.metadata(component, values)
                if (values := component_values._component_values.value_for(component))
                is not None
                else PlateInspectionComponentEntrySet.empty(component)
                for component in AxisFamily.active().axes
            )
        )


class PlateInspectionComponentSummaryBuilder:
    """Merge metadata component maps with values observed in filenames."""

    def build(
        self,
        *,
        metadata_values: PlateInspectionComponentCollection,
        parsed_values: PlateInspectionComponentCollection,
        bounds: PlateInspectionBounds,
    ) -> tuple[PlateInspectionComponentSummary, ...]:
        summaries: list[PlateInspectionComponentSummary] = []
        for component in AxisFamily.active().axes:
            metadata_entries = metadata_values.for_component(component)
            parsed_entries = parsed_values.for_component(component)
            keys = tuple(
                sorted(
                    set(metadata_entries.keys()) | set(parsed_entries.keys()),
                    key=PlateInspectionComponentSort.key,
                )
            )
            values = tuple(
                PlateInspectionComponentValue(
                    key=key,
                    label=metadata_entries.label_for(key),
                    declared_in_metadata=metadata_entries.contains(key),
                    observed_in_filenames=parsed_entries.contains(key),
                )
                for key in keys[: bounds.max_component_values]
            )
            summaries.append(
                PlateInspectionComponentSummary(
                    component=component.name,
                    source=self._source(metadata_entries, parsed_entries),
                    count=len(keys),
                    values=values,
                    truncated_value_count=max(0, len(keys) - len(values)),
                )
            )
        return tuple(summaries)

    @staticmethod
    def _source(
        metadata_entries: PlateInspectionComponentEntrySet,
        parsed_entries: PlateInspectionComponentEntrySet,
    ) -> PlateInspectionValueSource:
        if metadata_entries.values and parsed_entries.values:
            return PlateInspectionValueSource.METADATA_AND_PARSED_FILENAMES
        if metadata_entries.values:
            return PlateInspectionValueSource.METADATA
        if parsed_entries.values:
            return PlateInspectionValueSource.PARSED_FILENAMES
        return PlateInspectionValueSource.UNAVAILABLE


class PlateInspectionComponentSort:
    """Stable sort key for component values."""

    @staticmethod
    def key(value: str) -> tuple[int, int | str]:
        if value.isdigit():
            return (0, int(value))
        return (1, value)
