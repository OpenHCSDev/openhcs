"""Shared Napari streaming handler axis declarations."""

from __future__ import annotations

import logging
from collections.abc import Mapping
from dataclasses import dataclass, field
from functools import singledispatch
from typing import ClassVar, TypeAlias

import numpy as np
from arraypipe.axes.viewer_component_coordinates import ComponentMap
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerNativeWindowGeometry,
    ViewerNativeWindowPresentation,
    ViewerNativeWindowState,
)
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming_constants import StreamingDataType


from qtpy.QtCore import QRect
from qtpy.QtWidgets import QWidget


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariNativeWindowPresentation(ViewerNativeWindowPresentation):
    """The existing detached Qt window owns geometry and focus, not a cache."""

    window: QWidget

    def focus(self) -> None:
        if self.window.isMinimized():
            self.window.showNormal()
        self.window.show()
        self.window.raise_()
        self.window.activateWindow()

    def position(self, geometry: ViewerNativeWindowGeometry) -> None:
        rectangle = QRect(geometry.x, geometry.y, geometry.width, geometry.height)
        screen = self.window.screen()
        if screen is None or not screen.availableGeometry().contains(rectangle):
            raise ValueError("Window geometry must fit the current native screen.")
        if (
            geometry.width < self.window.minimumWidth()
            or geometry.height < self.window.minimumHeight()
        ):
            raise ValueError("Window geometry is smaller than the native minimum size.")
        if self.window.isMaximized() or self.window.isMinimized():
            self.window.showNormal()
        self.window.setGeometry(rectangle)

    def snapshot(self) -> ViewerNativeWindowState:
        geometry = self.window.geometry()
        return ViewerNativeWindowState(
            geometry=ViewerNativeWindowGeometry(
                geometry.x(), geometry.y(), geometry.width(), geometry.height()
            ),
            visible=self.window.isVisible(),
            active=self.window.isActiveWindow(),
            minimized=self.window.isMinimized(),
        )


LayerKwargValue: TypeAlias = str | int | float | bool | tuple | list | dict | None
LayerData: TypeAlias = np.ndarray | list | tuple | str | int | float | bool | None


@singledispatch
def coerce_layer_data(value: object) -> LayerData:
    raise TypeError(f'Expected Napari LayerData, got {type(value).__name__}')

@coerce_layer_data.register(type(None) | bool | int | float | str | np.ndarray | list | tuple)
def _(value: LayerData) -> LayerData:
    return value
ShapePayloadValue: TypeAlias = LayerData | dict
ShapePayloadMap: TypeAlias = Mapping[str, ShapePayloadValue]


@dataclass(frozen=True)
class NapariStreamLayerAddress:
    """Component/path/data-type identity for one staged stream payload."""

    components: ComponentMap
    path: str
    stream_layer_data_type: StreamingDataType

    def with_components(self, components: ComponentMap) -> NapariStreamLayerAddress:
        """Return the same payload address after component normalization."""
        return NapariStreamLayerAddress(
            components=components,
            path=self.path,
            stream_layer_data_type=self.stream_layer_data_type,
        )

    def same_layer_slot(self, other: NapariStreamLayerAddress) -> bool:
        """Return whether two payloads replace the same component/data-type slot."""
        return (
            self.components == other.components
            and self.stream_layer_data_type == other.stream_layer_data_type
        )


@dataclass(frozen=True, kw_only=True)
class NapariStreamLayerMetadataFields:
    """Shared producer, address, image metadata, and plane domain for streamed Napari layers."""

    producer: StreamProducerIdentity
    address: NapariStreamLayerAddress
    image_metadata: ImagePayloadMetadata
    plane_component_domain: ViewerComponentValueDomainPayload


@dataclass(frozen=True, kw_only=True)
class NapariStreamLayerItem(NapariStreamLayerMetadataFields):
    """One component-addressed payload staged for a Napari layer update."""

    data: LayerData

    ELEMENT_IDENTITY_FEATURE: ClassVar[str] = "openhcs_source_element"

    def element_identity(self, member_index: int, coordinate_index: int = 0) -> str:
        """Identify a source member independently of projected axes or table order.

        Native features carry this derived, opaque key; the source item remains
        its owner. Member positions refer to this unchanged streamed payload,
        not to rows in a subsequently assembled native layer.
        """
        return repr((
            self.producer,
            tuple(sorted(self.address.components.items())),
            self.address.path,
            member_index,
            coordinate_index,
        ))


@dataclass(slots=True)
class NapariComponentGroupStore:
    """Own accumulated stream items by Napari layer route."""

    groups: dict[str, list[NapariStreamLayerItem]] = field(default_factory=dict)

    def producer_identities(self, layer_key: str) -> frozenset[StreamProducerIdentity]:
        return frozenset(item.producer for item in self.groups.get(layer_key) or ())

    def items(self, layer_key: str) -> list[NapariStreamLayerItem]:
        return self.groups.setdefault(layer_key, [])

    def existing_items(self, layer_key: str) -> list[NapariStreamLayerItem] | None:
        return self.groups.get(layer_key)

    def item_count(self, layer_key: str) -> int:
        items = self.groups.get(layer_key)
        return 0 if items is None else len(items)

    def purge(self, layer_key: str) -> None:
        self.groups.pop(layer_key, None)

    def clear(self) -> None:
        self.groups.clear()

    def __len__(self) -> int:
        return len(self.groups)

    def __iter__(self):
        return iter(self.groups)


DEFAULT_LAYER_BATCH_DEBOUNCE_DELAY_MS = 1000
