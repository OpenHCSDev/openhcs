"""Shared component semantics for streaming viewer backends."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar, Generic, TypeAlias, TypeVar

from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from polystore.streaming_constants import StreamingDataType
from zmqruntime.viewer_protocol import (
    ViewerBatchDisplayPayload,
    ViewerBatchContextWireField,
    ViewerBatchMessageType,
    ViewerBatchWireField,
    ViewerDisplayConfigWireField,
    ViewerWireMapping,
    ViewerWireValue,
)
from polystore.streaming.viewer_transport import ViewerDisplayConfigABC

from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.napari_display_settings import NapariSlots
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentMap,
    ComponentValue,
    ComponentWireValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_component_metadata import (
    ViewerComponentMetadataNormalizer,
    ViewerComponentNameMetadata,
)
from openhcs.runtime.viewer.viewer_display import (
    FijiSlots,
    ViewerSlot,
)
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering
ComponentValues: TypeAlias = dict[str, list[ComponentValue]]
ComponentDomainKey: TypeAlias = str | tuple[str, ...] | tuple[str, tuple[str, ...]]
ComponentModeMap: TypeAlias = dict[str, str]
DisplayModeValue: TypeAlias = str | Enum
DisplayComponentName: TypeAlias = str | Enum
DisplayConfigMappingValue: TypeAlias = (
    Mapping[str, DisplayModeValue] | Sequence[DisplayComponentName]
)
ComponentMetadataItems: TypeAlias = Sequence[Mapping[str, ComponentValue] | None]
ViewerBatchField: TypeAlias = ViewerBatchWireField | ViewerBatchContextWireField
DisplayConfigT = TypeVar("DisplayConfigT")
WindowProjectionProviderT = TypeVar("WindowProjectionProviderT")
HandlerRequestT = TypeVar("HandlerRequestT")
HandlerT = TypeVar("HandlerT", bound="ViewerStreamingDataTypeHandler")


class ViewerStreamingDataTypeHandlerMeta(AutoRegisterMeta):
    """Create one streaming-data-type registry for each concrete viewer family."""

    REGISTRY_KEY = "streaming_data_type"
    FAMILY_ROOT_MARKER = "__viewer_streaming_data_type_template__"

    def __new__(mcs, name: str, bases: tuple[type, ...], attrs: dict):
        starts_backend_family = any(
            ViewerStreamingDataTypeHandlerMeta.FAMILY_ROOT_MARKER in base.__dict__
            and base.__dict__[ViewerStreamingDataTypeHandlerMeta.FAMILY_ROOT_MARKER]
            is True
            for base in bases
        )
        if starts_backend_family:
            registry = LazyDiscoveryDict(enable_cache=False)
            attrs["__registry__"] = registry
            attrs["__registry_key__"] = mcs.REGISTRY_KEY
            attrs["__skip_if_no_key__"] = True
            discovery_package = attrs.get("__module__", "").rpartition(".")[0] or None
            return super().__new__(
                mcs,
                name,
                bases,
                attrs,
                registry_config=RegistryConfig(
                    registry_dict=registry,
                    key_attribute=mcs.REGISTRY_KEY,
                    skip_if_no_key=True,
                    registry_name=f"{name} streaming data type",
                    discovery_package=discovery_package,
                ),
            )
        return super().__new__(mcs, name, bases, attrs)


class ViewerStreamingDataTypeHandler(
    ABC,
    Generic[HandlerRequestT],
    metaclass=ViewerStreamingDataTypeHandlerMeta,
):
    """Template for viewer handlers registered by streaming payload type."""

    __viewer_streaming_data_type_template__: ClassVar[bool] = True
    __registry__: ClassVar[
        Mapping[StreamingDataType, type[ViewerStreamingDataTypeHandler]]
    ]
    streaming_data_type: ClassVar[StreamingDataType | None] = None

    @classmethod
    def registered_data_types(cls) -> tuple[StreamingDataType, ...]:
        return tuple(cls.__registry__)

    @classmethod
    def for_data_type(
        cls: type[HandlerT],
        payload_stream_data_type: StreamingDataType,
    ) -> HandlerT:
        if payload_stream_data_type not in cls.__registry__:
            raise ValueError(
                f"No {cls.__name__} registered for type {payload_stream_data_type!r}."
            )
        handler_type = cls.__registry__[payload_stream_data_type]
        return handler_type()

    @abstractmethod
    def handle(self, request: HandlerRequestT) -> None:
        """Handle one typed streaming payload batch."""


@dataclass(frozen=True)
class ViewerDisplayConfigInput(ABC, metaclass=AutoRegisterMeta):
    """Nominal input adapter for viewer display configs."""

    __registry_key__ = "DISPLAY_CONFIG_INPUT_KIND"
    __skip_if_no_key__ = True
    DISPLAY_CONFIG_INPUT_KIND: ClassVar[str | None] = None

    @abstractmethod
    def layout(self) -> ViewerComponentLayout:
        """Return a normalized component layout."""


@dataclass(frozen=True)
class ViewerMappingDisplayConfigInput(ViewerDisplayConfigInput):
    """Mapping-backed viewer display config input."""

    DISPLAY_CONFIG_INPUT_KIND = "mapping"
    mapping_display_config: Mapping[str, DisplayConfigMappingValue]

    def layout(self) -> ViewerComponentLayout:
        return ViewerComponentLayoutMappingParser.layout(self.mapping_display_config)


@dataclass(frozen=True)
class ViewerObjectDisplayConfigInput(ViewerDisplayConfigInput):
    """Object-backed viewer display config input."""

    DISPLAY_CONFIG_INPUT_KIND = "object"
    object_display_config: ViewerDisplayConfigABC

    def layout(self) -> ViewerComponentLayout:
        return ViewerComponentLayout.from_parts(
            component_modes=self.object_display_config.component_modes(),
            component_order=self.object_display_config.COMPONENT_ORDER,
            declared_axes=DeclaredAxes.from_display_payload(
                self.object_display_config.display_payload_extra()
            ),
        )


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


class ViewerComponentLayoutMappingParser:
    """Validate mapping-style display configs before layout construction."""

    @classmethod
    def layout(
        cls,
        mapping_display_config: Mapping[str, DisplayConfigMappingValue],
    ) -> ViewerComponentLayout:
        component_modes = cls._required_value(
            mapping_display_config,
            ViewerDisplayConfigWireField.COMPONENT_MODES,
            Mapping,
            "mapping",
        )
        component_order = cls._required_value(
            mapping_display_config,
            ViewerDisplayConfigWireField.COMPONENT_ORDER,
            Sequence,
            "sequence",
        )
        if isinstance(component_order, str):
            raise TypeError("display_config['component_order'] must be a sequence.")
        return ViewerComponentLayout.from_parts(
            component_modes=component_modes,
            component_order=component_order,
            declared_axes=DeclaredAxes.from_display_payload(mapping_display_config),
        )

    @staticmethod
    def _required_value(
        mapping_display_config: Mapping[str, DisplayConfigMappingValue],
        field_name: ViewerDisplayConfigWireField,
        expected_type: type | tuple[type, ...],
        expected_name: str,
    ) -> DisplayConfigMappingValue:
        value = mapping_display_config[field_name.value]
        if not isinstance(value, expected_type):
            raise TypeError(
                f"display_config[{field_name.value!r}] must be a {expected_name}."
            )
        return value


@dataclass(frozen=True)
class ViewerComponentLayout(ViewerBatchDisplayPayload):
    """The slot of each declared axis, and the axes one stream addresses.

    ``component_modes`` gives every declared axis its slot wire value;
    ``component_order`` is the declared-order subset this stream addresses.
    Both are checked against the stream's own ``declared_axes``.
    """

    declared_axes: DeclaredAxes = field(default_factory=DeclaredAxes)

    @classmethod
    def from_parts(
        cls,
        *,
        component_modes: Mapping[str, DisplayModeValue],
        component_order: Sequence[DisplayComponentName],
        declared_axes: DeclaredAxes,
    ) -> ViewerComponentLayout:
        order = tuple(str(component) for component in component_order)
        modes = {
            str(component): cls._mode_value(mode)
            for component, mode in component_modes.items()
        }
        declared_axes.require_names(tuple(modes), context="Viewer display modes")
        unplaced = tuple(component for component in order if component not in modes)
        if unplaced:
            raise ValueError(
                f"Viewer display order {order!r} has axes without a slot: {unplaced!r}."
            )
        return cls(component_modes=modes, component_order=order, declared_axes=declared_axes)

    @classmethod
    def empty(cls) -> ViewerComponentLayout:
        return cls(component_modes={}, component_order=())

    @staticmethod
    def _mode_value(mode: DisplayModeValue) -> str:
        if isinstance(mode, Enum):
            return str(mode.value)
        return str(mode)

    def components_in(self, slot: type[ViewerSlot]) -> tuple[str, ...]:
        """Addressed axes placed in ``slot``, in declared order."""

        return tuple(
            component
            for component in self.component_order
            if self.component_modes[component] == slot.wire_value
        )

    def names_with_role(self, role) -> tuple[str, ...]:
        return self.declared_axes.names_with_role(role)

    def with_modes(self, component_modes: Mapping[str, DisplayModeValue]) -> ViewerComponentLayout:
        return self.from_parts(
            component_modes=component_modes,
            component_order=self.component_order,
            declared_axes=self.declared_axes,
        )

    def with_order(self, component_order: Sequence[str]) -> ViewerComponentLayout:
        return self.from_parts(
            component_modes=self.component_modes,
            component_order=component_order,
            declared_axes=self.declared_axes,
        )

    def declared_layout(self) -> ViewerComponentLayout:
        """This layout addressing every declared axis it places."""

        return self.with_order(
            tuple(name for name in self.declared_axes.names() if name in self.component_modes)
        )

    def normalizer(self) -> ViewerComponentMetadataNormalizer:
        return ViewerComponentMetadataNormalizer(self.declared_axes)

    def group_window_sources(self, sources):
        from polystore.streaming.receivers.core import group_items_into_windows

        return group_items_into_windows(
            sources,
            display_layout=self,
            window_components=self.components_in(FijiSlots.Window),
        )

    def group_window_payloads(
        self, payloads: Sequence[Mapping[str, ComponentWireValue]]
    ):
        from polystore.streaming.receivers.core import WindowProjectionSource

        return self.group_window_sources(
            WindowProjectionSource.from_wire_payloads(payloads)
        )

    def group_window_payload_providers(
        self,
        items: Sequence[WindowProjectionProviderT],
    ):
        from polystore.streaming.receivers.core import WindowProjectionSource

        return self.group_window_sources(
            WindowProjectionSource.from_payload_providers(items)
        )

    def with_shared_stack_axes(
        self,
        layouts: Sequence[ViewerComponentLayout],
    ) -> ViewerComponentLayout:
        """Derive shared native slots without changing any route's grouping.

        A component stacked by one participating declaration needs the same
        coordinate slot in every native layer, even when another route groups
        that component into separate layers. Component order remains explicit.
        """
        for layout in layouts:
            if layout.component_order != self.component_order:
                raise ValueError("Shared viewer layouts require the same component order.")
        stack_axes = {
            component
            for layout in (self, *layouts)
            for component in layout.components_in(NapariSlots.Stack)
        }
        return self.with_modes(
            {
                **self.component_modes,
                **{component: NapariSlots.Stack.wire_value for component in stack_axes},
            }
        )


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


@dataclass(frozen=True)
class ViewerBatchPayloadFields:
    """Fail-loud typed access to one viewer batch wire payload."""

    payload: ViewerWireMapping
    context: str

    def required_value(self, field: ViewerBatchField) -> ViewerWireValue:
        if field.value not in self.payload:
            raise ValueError(f"{self.context} missing required field: {field.value!r}")
        return self.payload[field.value]

    def required_mapping(self, field: ViewerBatchField) -> ViewerWireMapping:
        value = self.required_value(field)
        if not isinstance(value, Mapping):
            raise TypeError(f"{self.context} field {field.value!r} must be a mapping.")
        return value

    def optional_mapping(self, field: ViewerBatchField) -> ViewerWireMapping:
        if field.value not in self.payload:
            return {}
        value = self.payload[field.value]
        if not isinstance(value, Mapping):
            raise TypeError(f"{self.context} field {field.value!r} must be a mapping.")
        return value

    def required_sequence(self, field: ViewerBatchField) -> Sequence[ViewerWireValue]:
        value = self.required_value(field)
        if isinstance(value, str) or not isinstance(value, Sequence):
            raise TypeError(f"{self.context} field {field.value!r} must be a sequence.")
        return value

    def required_mapping_items(
        self,
        field: ViewerBatchField,
    ) -> list[ViewerWireMapping]:
        items = []
        for index, item in enumerate(self.required_sequence(field)):
            if not isinstance(item, Mapping):
                raise TypeError(
                    f"{self.context} field {field.value!r} item {index} must be a mapping."
                )
            items.append(item)
        return items

    def required_optional_string(self, field: ViewerBatchField) -> str | None:
        value = self.required_value(field)
        if value is None:
            return None
        if not isinstance(value, str):
            raise TypeError(
                f"{self.context} field {field.value!r} must be a string or None."
            )
        return value

    def message_type(self) -> ViewerBatchMessageType:
        return ViewerBatchMessageType(
            str(self.required_value(ViewerBatchWireField.TYPE))
        )

    def require_batch_message(self) -> None:
        message_type = self.message_type()
        if message_type is not ViewerBatchMessageType.BATCH:
            raise ValueError(
                f"{self.context} must be a batch message, got {message_type.value!r}."
            )

    def require_fields(self, fields: Sequence[ViewerBatchField]) -> None:
        missing = tuple(
            field.value for field in fields if field.value not in self.payload
        )
        if missing:
            raise ValueError(f"{self.context} missing required fields: {missing!r}.")

    def required_component_names_metadata(
        self,
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentNameMetadata:
        return ViewerComponentNameMetadata.from_wire_mapping(
            self.required_mapping(ViewerBatchWireField.COMPONENT_NAMES_METADATA),
            declared_axes=declared_axes,
            context=context,
        )

    def optional_component_names_metadata(
        self,
        *,
        declared_axes: DeclaredAxes,
        context: str,
    ) -> ViewerComponentNameMetadata:
        return ViewerComponentNameMetadata.from_wire_mapping(
            self.optional_mapping(ViewerBatchWireField.COMPONENT_NAMES_METADATA),
            declared_axes=declared_axes,
            context=context,
        )

    def component_axis_semantics(
        self,
        display_config: ViewerDisplayConfigInput,
        *,
        context: str,
    ) -> ViewerComponentAxisSemantics:
        layout = display_config.layout()
        return ViewerComponentAxisSemantics(
            entries=ViewerComponentValueDomainPayload.from_wire_mapping(
                self.required_mapping(ViewerBatchWireField.COMPONENT_VALUE_DOMAIN),
                declared_axes=layout.declared_axes,
                context=context,
            ).entries,
            layout=layout,
        )


@dataclass(frozen=True)
class ViewerComponentAxisSemantics(ViewerComponentValueDomainPayload):
    """Shared component-axis layout plus declared value-domain carrier."""

    layout: ViewerComponentLayout

    def axis_projection_semantics(self) -> ViewerComponentAxisSemantics:
        """Derive the route-addressable axes from its declared value domain."""
        return self.for_display_layout(self.layout)

    def for_display_layout(
        self,
        layout: ViewerComponentLayout,
    ) -> ViewerComponentAxisSemantics:
        """Project this route's declared domain into shared display slots."""
        declared_components = self.component_values()
        component_order = tuple(
            component for component in layout.component_order
            if component in declared_components
        )
        return ViewerComponentAxisSemantics(
            entries=self.entries,
            layout=layout.with_order(component_order),
        )

    @property
    def component_order(self) -> tuple[str, ...]:
        return self.layout.component_order

    @property
    def component_modes(self) -> ComponentModeMap:
        return self.layout.component_modes



class ViewerComponentAxisSemanticsFactory:
    """Build component-axis semantics from a display config and its values."""

    @staticmethod
    def from_display_config(
        display_config: ViewerDisplayConfigInput,
        value_domain: ViewerComponentValueDomainPayload,
    ) -> ViewerComponentAxisSemantics:
        return ViewerComponentAxisSemantics(
            entries=value_domain.entries,
            layout=display_config.layout(),
        )

    @staticmethod
    def empty() -> ViewerComponentAxisSemantics:
        return ViewerComponentAxisSemantics(entries=(), layout=ViewerComponentLayout.empty())


@dataclass(frozen=True, kw_only=True)
class ViewerDisplayBatchContext(
    ViewerComponentAxisSemantics,
    ViewerComponentNameMetadata,
    Generic[DisplayConfigT],
):
    """Shared viewer batch context for display config and component domains."""

    viewer_display_config: DisplayConfigT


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
