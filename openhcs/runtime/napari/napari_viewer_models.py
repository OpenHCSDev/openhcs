from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import ClassVar, TypeAlias, TypeVar

import numpy as np
from arraypipe.axes.viewer_batch_payloads import (
    ViewerBatchPayloadFields,
    ViewerDisplayBatchContext,
)
from arraypipe.axes.viewer_component_system import ViewerMappingDisplayConfigInput
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerBatchWireField,
    ViewerControlResponseField,
)
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.napari.napari_layer_kinds import NapariLayerUpdates
from openhcs.runtime.napari.napari_streaming_handlers import NapariStreamLayerItem
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings

_NAPARI_LAYER_UPDATES = NapariLayerUpdates()


DEFAULT_DIRECT_IMAGE_PATH = "<direct_napari_image>"


DEFAULT_IMAGE_DATA_TYPE = "image"


NapariWireValue: TypeAlias = (
    str | int | float | bool | np.ndarray | np.dtype | tuple | list | dict | None
)


NapariBatchImagePayloads: TypeAlias = list[Mapping[str, NapariWireValue]]


NapariComponentModeMap: TypeAlias = dict[str, str]


NapariComponentGroups: TypeAlias = dict[str, list[NapariStreamLayerItem]]


NapariViewerProjectionRequestT = TypeVar("NapariViewerProjectionRequestT")


@dataclass(frozen=True)
class NapariBatchPayload(ViewerDisplayBatchContext[NapariDisplaySettings]):
    """Typed view of an incoming batch message."""

    images: NapariBatchImagePayloads
    msg_type: ViewerBatchMessageType

    @classmethod
    def from_json_payload(
        cls,
        data: Mapping[str, NapariWireValue],
    ) -> NapariBatchPayload:
        fields = ViewerBatchPayloadFields(data, "Napari batch message")
        display_config_payload = fields.required_mapping(
            ViewerBatchWireField.DISPLAY_CONFIG
        )
        component_axis_semantics = fields.component_axis_semantics(
            ViewerMappingDisplayConfigInput(display_config_payload),
            context="Napari component value domain",
        )
        component_names_metadata = fields.optional_component_names_metadata(
            declared_axes=component_axis_semantics.layout.declared_axes,
            context="Napari component-name metadata",
        )
        return cls(
            msg_type=fields.message_type(),
            images=fields.required_mapping_items(ViewerBatchWireField.IMAGES),
            viewer_display_config=NapariDisplaySettings.from_display_payload(
                display_config_payload
            ),
            store=component_names_metadata.store,
            declared_axes=component_names_metadata.declared_axes,
            entries=component_axis_semantics.entries,
            layout=component_axis_semantics.layout,
        )


@dataclass(frozen=True)
class NapariStreamMessageReply:
    """Reply sent on the Napari REP socket for one stream message."""

    status: ViewerProtocolStatus
    msg_type: ViewerBatchMessageType | None
    error: str | None = None

    @classmethod
    def success(
        cls,
        msg_type: ViewerBatchMessageType | None,
    ) -> NapariStreamMessageReply:
        return cls(ViewerProtocolStatus.SUCCESS, msg_type)

    @classmethod
    def failure(
        cls,
        msg_type: ViewerBatchMessageType | None,
        error: str,
    ) -> NapariStreamMessageReply:
        return cls(ViewerProtocolStatus.ERROR, msg_type, error)

    def to_wire_mapping(self) -> dict[str, NapariWireValue]:
        reply: dict[str, NapariWireValue] = {
            ViewerControlResponseField.STATUS.value: self.status.value,
            ViewerBatchWireField.TYPE.value: (
                self.msg_type.value if self.msg_type is not None else None
            ),
        }
        if self.error is not None:
            reply[ViewerControlResponseField.MESSAGE.value] = self.error
        return reply


_ACK_ERROR = ViewerProtocolStatus.ERROR.value


_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value


NAPARI_SETTLEMENT_UPDATE_YIELD_MS = 10


# ZMQ connection delay (ms)
ZMQ_CONNECTION_DELAY_MS = 100  # Brief delay for ZMQ connection to establish


class NapariDimensionLabelRouteSource(ABC):
    """Why a route owns Napari's dimension labels; each reason is a subclass."""

    description: ClassVar[str]
    """The reason as logged."""
    unresolved: ClassVar[bool] = False
    """No route could be chosen from the viewer's context."""

    @classmethod
    def resolution(
        cls,
        route_key: str | None = None,
    ) -> NapariDimensionLabelRouteResolution:
        """Return one resolved dimension-label route record carrying this source."""
        return NapariDimensionLabelRouteResolution(route_key=route_key, source=cls)


class SelectedOpenHCSLayerRoute(NapariDimensionLabelRouteSource):
    description = "selected OpenHCS layer"


class UpdatedOpenHCSLayerRoute(NapariDimensionLabelRouteSource):
    description = "updated OpenHCS layer"


class ActiveStreamRoute(NapariDimensionLabelRouteSource):
    description = "active stream layer context"


class CompatibleStreamRoute(NapariDimensionLabelRouteSource):
    description = "compatible stream layer context"


class ActiveNonOpenHCSLayerRoute(NapariDimensionLabelRouteSource):
    description = "active non-OpenHCS layer"


class MissingRoute(NapariDimensionLabelRouteSource):
    description = "missing"
    unresolved = True


@dataclass(frozen=True)
class NapariDimensionLabelRouteResolution:
    """Resolved dimension-label route plus the reason it was selected."""

    route_key: str | None
    source: type[NapariDimensionLabelRouteSource]


class NapariLayerDisplayWork(ABC):
    """One handler-owned display operation advanced in bounded Qt work units."""

    @abstractmethod
    def advance(self) -> bool:
        """Execute one bounded unit and return whether the operation is complete."""


@dataclass(slots=True)
class NapariImmediateLayerDisplayWork(NapariLayerDisplayWork):
    """Adapt an existing atomic display handler to the bounded-work contract."""

    callback: Callable[[], None]
    complete: bool = False

    def advance(self) -> bool:
        if not self.complete:
            self.callback()
            self.complete = True
        return True
