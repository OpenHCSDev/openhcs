from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass


from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentMap,
    ComponentValue,
    ComponentWireValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentMetadataNormalizer
from openhcs.runtime.viewer.viewer_component_system import (
    ComponentValues,
    ViewerComponentLayout,
)
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering


class ViewerComponentAddress(ABC):
    """Minimal address contract for component-indexed stream items."""

    @property
    @abstractmethod
    def components(self) -> ComponentMap:
        """Return component metadata for the addressed payload."""


class ViewerComponentAddressedItem(ABC):
    """Minimal item contract for component-indexed stream payloads."""

    @property
    @abstractmethod
    def address(self) -> ViewerComponentAddress:
        """Return the component-addressed payload identity."""


@dataclass(frozen=True)
class ViewerComponentValueDomainEntry:
    """Declared observed values for one component in a viewer stream batch."""

    component: str
    values: tuple[ComponentValue, ...]

    @classmethod
    def from_values(
        cls,
        component: str,
        values: Sequence[ComponentValue],
    ) -> ViewerComponentValueDomainEntry:
        unique_values = sorted(set(values), key=ViewerComponentValueOrdering.key)
        return cls(component=component, values=tuple(unique_values))

    @classmethod
    def from_declared_values(
        cls, component: str, values: Sequence[ComponentValue]
    ) -> ViewerComponentValueDomainEntry:
        """Preserve pixel-plane order, refusing ambiguous coordinate assignments."""
        ordered_values = tuple(values)
        if len(set(ordered_values)) != len(ordered_values):
            raise ValueError(
                "Declared plane coordinates must be unique after normalization."
            )
        return cls(component=component, values=ordered_values)


@dataclass(frozen=True)
class ViewerComponentValueDomainPayload:
    """Batch-level component value domain shared by viewer receivers."""

    entries: tuple[ViewerComponentValueDomainEntry, ...]

    @classmethod
    def empty(cls) -> ViewerComponentValueDomainPayload:
        return cls(entries=())

    @classmethod
    def from_component_metadata(
        cls,
        *,
        component_layout: ViewerComponentLayout,
        metadata_items: Sequence[Mapping[str, ComponentValue] | None],
    ) -> ViewerComponentValueDomainPayload:
        normalizer = component_layout.normalizer()
        values_by_component: dict[str, list[ComponentValue]] = {
            component: [] for component in component_layout.component_order
        }
        for metadata in metadata_items:
            if metadata is None:
                continue
            normalized_metadata = normalizer.normalize(dict(metadata))
            for component in component_layout.component_order:
                if component in normalized_metadata:
                    values_by_component[component].append(
                        normalized_metadata[component]
                    )
        return cls(
            entries=tuple(
                ViewerComponentValueDomainEntry.from_values(component, values)
                for component, values in values_by_component.items()
                if values
            )
        )

    @classmethod
    def from_wire_mapping(
        cls,
        payload: Mapping[str, Sequence[ComponentWireValue]],
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentValueDomainPayload:
        """Decode observed values, sorted and without duplicates."""
        return cls(
            tuple(
                ViewerComponentValueDomainEntry.from_values(
                    entry.component, entry.values
                )
                for entry in cls._wire_entries(
                    payload, declared_axes=declared_axes, context=context
                )
            )
        )

    @classmethod
    def from_ordered_wire_mapping(
        cls,
        payload: Mapping[str, Sequence[ComponentWireValue]],
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentValueDomainPayload:
        """Decode an explicitly ordered pixel-plane coordinate declaration."""
        return cls(
            tuple(
                ViewerComponentValueDomainEntry.from_declared_values(
                    entry.component, entry.values
                )
                for entry in cls._wire_entries(
                    payload, declared_axes=declared_axes, context=context
                )
            )
        )

    @classmethod
    def _wire_entries(
        cls,
        payload: Mapping[str, Sequence[ComponentWireValue]],
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> tuple[ViewerComponentValueDomainEntry, ...]:
        """Parse and normalize external coordinates once for either decoder."""
        normalizer = ViewerComponentMetadataNormalizer(declared_axes)
        entries = []
        for component, raw_values in payload.items():
            if isinstance(raw_values, str) or not isinstance(raw_values, Sequence):
                raise TypeError(
                    f"{context} component domain for {component!r} must be a sequence."
                )
            component_name = str(component)
            entries.append(
                ViewerComponentValueDomainEntry(
                    component_name,
                    tuple(
                        normalizer.normalize_value(
                            component_name,
                            ViewerComponentValueParser.parse(
                                value,
                                context=f"{context} component {component!r}",
                            ),
                        )
                        for value in raw_values
                    ),
                )
            )
        return tuple(entries)

    def component_values(self) -> ComponentValues:
        return {entry.component: list(entry.values) for entry in self.entries}

    def required_component_values(self, components: Sequence[str]) -> ComponentValues:
        values = self.component_values()
        missing = tuple(
            component for component in components if component not in values
        )
        if missing:
            raise ValueError(
                "Declared component value domain missing required component(s): "
                f"{missing!r}."
            )
        return {component: list(values[component]) for component in components}

    def observed_cardinality(self, component: str) -> int:
        values = self.component_values()
        if component not in values:
            return 0
        return len(values[component])

    def component_value_counts(
        self,
        component_order: Sequence[str],
    ) -> tuple[tuple[str, int], ...]:
        return tuple(
            (component, self.observed_cardinality(component))
            for component in component_order
        )

    def to_wire_mapping(self) -> dict[str, list[ComponentValue]]:
        return {entry.component: list(entry.values) for entry in self.entries}

    def __bool__(self) -> bool:
        return bool(self.entries)


@dataclass(slots=True)
class ViewerComponentValueDomain:
    """Own observed and declared values for one routed component domain."""

    axis_components: tuple[str, ...]
    observed_values: dict[str, set[ComponentValue]]
    declared_values: dict[str, set[ComponentValue]]

    @classmethod
    def for_axes(
        cls,
        axis_components: Sequence[str],
    ) -> ViewerComponentValueDomain:
        axes = tuple(axis_components)
        return cls(
            axis_components=axes,
            observed_values={component: set() for component in axes},
            declared_values={component: set() for component in axes},
        )

    def replace_observed(
        self,
        layer_items: Sequence[ViewerComponentAddressedItem],
    ) -> None:
        self.observed_values = {component: set() for component in self.axis_components}
        for item in layer_items:
            components = item.address.components
            for component in self.axis_components:
                if component in components:
                    self.observed_values[component].add(components[component])

    def observe_component_values(
        self,
        component_values: ComponentValues,
    ) -> None:
        for component, values in component_values.items():
            if component not in self.observed_values:
                raise ValueError(
                    "Component value domain cannot observe undeclared component "
                    f"{component!r}; axes={self.axis_components!r}."
                )
            self.observed_values[component].update(values)

    def declare(
        self,
        component_values: ComponentValues,
    ) -> None:
        missing = tuple(
            component
            for component in self.axis_components
            if component not in component_values
        )
        if missing:
            raise ValueError(
                "Declared component value domain is missing route axis component(s) "
                f"{missing!r}."
            )
        self.declared_values = {
            component: set(component_values[component])
            for component in self.axis_components
        }

    def observed(self) -> ComponentValues:
        return {
            component: sorted(values, key=ViewerComponentValueOrdering.key)
            for component, values in self.observed_values.items()
        }

    def coordinate_values(self, component: str) -> set[ComponentValue]:
        if component not in self.observed_values:
            return set()
        return self.observed_values[component] | self.declared_values[component]
