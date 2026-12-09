"""Shared component semantics for streaming viewer backends."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar, Generic, TypeAlias, TypeVar

from arraypipe.axes.declared_axes import DeclaredAxes
from metaclass_registry import AutoRegisterMeta, LazyDiscoveryDict, RegistryConfig
from polystore.streaming_constants import StreamingDataType
from zmqruntime.viewer_protocol import (
    ViewerBatchDisplayPayload,
    ViewerBatchContextWireField,
    ViewerBatchWireField,
    ViewerDisplayConfigWireField,
)
from polystore.streaming.viewer_transport import ViewerDisplayConfigABC

from openhcs.core.axes.viewer_component_coordinates import (
    ComponentValue,
    ComponentWireValue,
)
from openhcs.core.axes.viewer_component_metadata import ViewerComponentMetadataNormalizer
from openhcs.core.axes.viewer_display import ViewerSlot
from openhcs.runtime.viewer.fiji_display_settings import FijiSlots
from openhcs.runtime.viewer.napari_display_settings import NapariSlots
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
