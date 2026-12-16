"""Shared Napari streaming handler axis declarations."""

from __future__ import annotations

import logging
import threading
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import ClassVar, TypeAlias

import numpy as np
from arraypipe.axes.viewer_component_coordinates import ComponentMap
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.runtime.viewer.viewer_control_protocol import ApplicationViewerServerABC
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerNativeWindowGeometry,
    ViewerNativeWindowPresentation,
    ViewerNativeWindowState,
)
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming_constants import StreamingDataType


from polystore.streaming.receivers.napari import NapariBatchProcessor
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


@dataclass(slots=True)
class NapariLayerBatchDebouncePolicy:
    """Shared debounce policy for Napari layer updates and batch processors."""

    delay_ms: int = 1000

    def start_timer(self, timer: object) -> None:
        timer.start(self.delay_ms)

    def create_processor(
        self,
        *,
        napari_server: ApplicationViewerServerABC,
    ) -> NapariBatchProcessor:
        return NapariBatchProcessor(
            napari_server=napari_server,
        )


@dataclass(slots=True)
class NapariBatchProcessorStore:
    """Own lazy NapariBatchProcessor instances by layer key."""

    debounce_policy: NapariLayerBatchDebouncePolicy = field(
        default_factory=NapariLayerBatchDebouncePolicy
    )
    processors: dict[str, NapariBatchProcessor] = field(default_factory=dict)
    lock: threading.Lock = field(default_factory=threading.Lock)

    def purge(self, layer_key: str) -> None:
        with self.lock:
            self.processors.pop(layer_key, None)

    def get_or_create(
        self,
        *,
        layer_key: str,
        napari_server: ApplicationViewerServerABC,
    ) -> NapariBatchProcessor:
        with self.lock:
            if layer_key not in self.processors:
                self.processors[layer_key] = self.debounce_policy.create_processor(
                    napari_server=napari_server,
                )
                logger.info(
                    "NapariViewerServer: Created batch processor for layer '%s'",
                    layer_key,
                )
            return self.processors[layer_key]
