from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from typing import TypeAlias

from polystore.streaming.receivers.core.metadata_presentation import ComponentMetadataPresentationABC

from openhcs.core.axes.axis_declarations import PartitionAxis
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentMap,
    ComponentValue,
    ComponentWireValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_display import DeclaredAxes

ComponentNameMetadataWireMapping: TypeAlias = Mapping[
    str,
    Mapping[ComponentWireValue, ComponentWireValue],
]


@dataclass(frozen=True)
class ViewerComponentMetadataNormalizer:
    """Normalize component metadata by the stream's declared axes."""

    declared_axes: DeclaredAxes

    def normalize(self, components: ComponentMap) -> ComponentMap:
        return {
            component: self.normalize_value(component, value)
            for component, value in components.items()
        }

    def normalize_value(self, component: str, value: ComponentValue) -> ComponentValue:
        return self.declared_axes.normalize_value(component, value)


@dataclass(slots=True)
class ViewerComponentValueNameStore:
    """Display names for values of one component."""

    names_by_value: dict[str, ComponentValue] = field(default_factory=dict)

    @classmethod
    def from_mapping(
        cls,
        value_names: Mapping[ComponentWireValue, ComponentWireValue],
        *,
        context: str,
    ) -> ViewerComponentValueNameStore:
        store = cls()
        store.merge_mapping(value_names, context=context)
        return store

    def merge_mapping(
        self,
        value_names: Mapping[ComponentWireValue, ComponentWireValue],
        *,
        context: str,
    ) -> None:
        for value_key, display_name in value_names.items():
            self.names_by_value[str(value_key)] = ViewerComponentValueParser.parse(
                display_name,
                context=context,
            )

    def merge_store(self, value_names: ViewerComponentValueNameStore) -> None:
        self.names_by_value.update(value_names.names_by_value)

    def normalized_values(
        self,
        component: str,
        normalizer: ViewerComponentMetadataNormalizer,
    ) -> tuple[ComponentValue, ...]:
        return tuple(
            normalizer.normalize_value(component, value_key)
            for value_key in self.names_by_value
        )

    def display_name(self, value: ComponentValue) -> ComponentValue:
        return self.names_by_value.get(str(value))

    def to_wire_mapping(self) -> dict[str, ComponentValue]:
        return dict(self.names_by_value)


@dataclass(slots=True)
class ViewerComponentNameMetadataStore:
    """Mutable storage for component-value display names."""

    values: dict[str, ViewerComponentValueNameStore] = field(default_factory=dict)

    def merge_mapping(
        self,
        incoming: ComponentNameMetadataWireMapping,
        *,
        context: str,
    ) -> None:
        for component, value_names in incoming.items():
            if not isinstance(value_names, Mapping):
                raise TypeError(
                    f"Component-name metadata entry for {component!r} must be a mapping."
                )
            component_key = str(component)
            if component_key not in self.values:
                self.values[component_key] = ViewerComponentValueNameStore()
            self.values[component_key].merge_mapping(
                value_names,
                context=context,
            )

    def merge_store(self, incoming: ViewerComponentNameMetadataStore) -> None:
        for component, value_names in incoming.values.items():
            if component not in self.values:
                self.values[component] = ViewerComponentValueNameStore()
            self.values[component].merge_store(value_names)

    def clear(self) -> None:
        self.values.clear()

    def normalized_values(
        self,
        component: str,
        normalizer: ViewerComponentMetadataNormalizer,
    ) -> tuple[ComponentValue, ...]:
        if component not in self.values:
            return ()
        return self.values[component].normalized_values(component, normalizer)

    def display_name(
        self,
        component: str,
        value: ComponentValue,
    ) -> ComponentValue:
        if component not in self.values:
            return None
        return self.values[component].display_name(value)

    def __bool__(self) -> bool:
        return bool(self.values)

    def __contains__(self, component: str) -> bool:
        return component in self.values


@dataclass(frozen=True, kw_only=True)
class ViewerComponentNameMetadata(ComponentMetadataPresentationABC[ComponentValue]):
    """Component-value display names shared by viewer receivers."""

    store: ViewerComponentNameMetadataStore = field(
        default_factory=ViewerComponentNameMetadataStore
    )
    declared_axes: DeclaredAxes = field(default_factory=DeclaredAxes)

    @classmethod
    def empty(cls) -> ViewerComponentNameMetadata:
        return cls()

    @classmethod
    def from_wire_mapping(
        cls,
        payload: ComponentNameMetadataWireMapping,
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentNameMetadata:
        metadata = cls(declared_axes=declared_axes)
        metadata.store.merge_mapping(
            payload,
            context=context,
        )
        return metadata

    def merge(self, incoming: ViewerComponentNameMetadata) -> None:
        self.store.merge_store(incoming.store)
        self.declare(incoming.declared_axes)

    def declare(self, declared_axes: DeclaredAxes) -> None:
        """Label components by the latest stream's axis declarations."""

        if declared_axes:
            object.__setattr__(self, "declared_axes", declared_axes)

    def clear(self) -> None:
        self.store.clear()

    def to_wire_mapping(self) -> dict[str, dict[str, ComponentValue]]:
        return {
            component: value_names.to_wire_mapping()
            for component, value_names in self.store.values.items()
        }

    def display_name(self, component: str, value: ComponentValue) -> str | None:
        name = self.store.display_name(component, value)
        if name is None or str(name).lower() == "none":
            return None
        return str(name)

    def abbreviation(self, component: str) -> str:
        """The axis's declared label; an undeclared component keeps its name."""

        return self.declared_axes.label(component)

    def named_axis_label(self, component: str, value: ComponentValue, name: str) -> str:
        if component in self.declared_axes.names_with_role(PartitionAxis):
            return str(name)
        return f"{self.abbreviation(component)} {value}: {name}"

    def compact_tuple_labels(
        self,
        components: Sequence[str],
        values: Sequence[ComponentValue],
        *,
        context: str,
    ) -> list[str]:
        labels = []
        for component_index, component in enumerate(components):
            try:
                value = values[component_index]
            except IndexError as error:
                raise ValueError(
                    f"{context} value {tuple(values)!r} does not include "
                    f"component {component!r}."
                ) from error
            labels.append(self.compact_label(component, value))
        return labels

    def compact_tuple_label(
        self,
        components: Sequence[str],
        values: Sequence[ComponentValue],
        *,
        default: str,
        context: str,
    ) -> str:
        labels = self.compact_tuple_labels(
            components,
            values,
            context=context,
        )
        if labels:
            return " | ".join(labels)
        return default

    def __bool__(self) -> bool:
        return bool(self.store)

    def __contains__(self, component: str) -> bool:
        return component in self.store

    def __iter__(self):
        return iter(self.store.values)
