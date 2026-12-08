from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar, TypeAlias, TypeVar

import numpy as np
from zmqruntime.viewer_protocol import ViewerProtocolStatus, ViewerWireField

from openhcs.runtime.napari.napari_layer_kinds import NapariLayerUpdates
from openhcs.runtime.napari.napari_shape_layer_payload import VisualMetadataField
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerItem,
)
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings
from openhcs.runtime.viewer.viewer_component_system import (
    ViewerBatchPayloadFields,
    ViewerDisplayBatchContext,
    ViewerMappingDisplayConfigInput,
)
from openhcs.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerBatchWireField,
    ViewerControlResponseField,
)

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


class NapariWireField(str, Enum):
    """Wire keys used by Napari stream and ROI payloads."""

    CENTER = "center"
    COORDINATES = "coordinates"
    RADII = "radii"


@dataclass(frozen=True)
class PayloadMap:
    """Typed accessor for one JSON-derived payload mapping."""

    payload: Mapping[str, NapariWireValue]
    context: str

    def required(
        self,
        field: NapariWireField | ViewerBatchWireField,
    ) -> NapariWireValue:
        if field.value not in self.payload:
            raise ValueError(
                f"{self.context} missing required payload field '{field.value}'"
            )
        return self.payload[field.value]

    def optional(
        self,
        field: NapariWireField | ViewerBatchWireField,
    ) -> NapariWireValue | None:
        if field.value in self.payload:
            return self.payload[field.value]
        return None

    def required_mapping(
        self,
        field: NapariWireField | ViewerBatchWireField,
    ) -> Mapping[str, NapariWireValue]:
        return self._mapping(field, self.required(field))

    def optional_mapping(
        self,
        field: NapariWireField | ViewerBatchWireField,
    ) -> Mapping[str, NapariWireValue]:
        if field.value not in self.payload:
            return {}
        return self._mapping(field, self.payload[field.value])

    def _mapping(
        self,
        field: NapariWireField | ViewerBatchWireField,
        value: NapariWireValue,
    ) -> Mapping[str, NapariWireValue]:
        if not isinstance(value, dict):
            raise TypeError(
                f"{self.context} field '{field.value}' must be a dict, "
                f"got {type(value).__name__}"
            )
        return value


def _napari_wire_str_mapping(
    payload: Mapping[str, NapariWireValue],
    field: NapariWireField,
    context: str,
) -> Mapping[str, str]:
    result: dict[str, str] = {}
    for key, value in payload.items():
        if not isinstance(key, str):
            raise TypeError(
                f"{context} field '{field.value}' must use string keys, "
                f"got {type(key).__name__}"
            )
        if not isinstance(value, str):
            raise TypeError(
                f"{context} field '{field.value}' values must be strings, "
                f"got {type(value).__name__}"
            )
        result[key] = value
    return result


@dataclass(frozen=True)
class ShapePayload:
    """Typed view of one Napari ROI shape payload."""

    payload: Mapping[str, NapariWireValue]

    @property
    def shape_type(self) -> str:
        return str(
            PayloadMap(self.payload, "Napari shape payload").required(
                ViewerBatchWireField.TYPE
            )
        )

    @property
    def coordinates(self) -> LayerData:
        return PayloadMap(self.payload, "Napari shape payload").required(
            NapariWireField.COORDINATES
        )

    @property
    def metadata(self) -> VisualMetadata:
        return VisualMetadata(
            PayloadMap(self.payload, "Napari shape payload").optional_mapping(
                ViewerWireField.METADATA
            )
        )


@dataclass(frozen=True)
class VisualMetadata:
    """Optional display metadata attached to one shape payload."""

    metadata: Mapping[str, NapariWireValue]

    def value(
        self,
        field: VisualMetadataField,
        default: NapariWireValue,
    ) -> NapariWireValue:
        if field.value in self.metadata:
            return self.metadata[field.value]
        return default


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


@dataclass(frozen=True)
class ShapeCoordinateBounds:
    """Aggregate YX coordinate bounds for Napari shape payload state."""

    min_y: float | None
    min_x: float | None
    max_y: float | None
    max_x: float | None
    coordinate_count: int = 0

    @classmethod
    def empty(cls) -> ShapeCoordinateBounds:
        return cls(None, None, None, None, 0)

    @property
    def has_coordinates(self) -> bool:
        return self.coordinate_count > 0

    def union(self, other: ShapeCoordinateBounds) -> ShapeCoordinateBounds:
        if not self.has_coordinates:
            return other
        if not other.has_coordinates:
            return self
        return type(self)(
            min_y=min(float(self.min_y), float(other.min_y)),
            min_x=min(float(self.min_x), float(other.min_x)),
            max_y=max(float(self.max_y), float(other.max_y)),
            max_x=max(float(self.max_x), float(other.max_x)),
            coordinate_count=self.coordinate_count + other.coordinate_count,
        )

    def outside_source_shape(self, source_shape_yx: tuple[int, int]) -> bool:
        if not self.has_coordinates:
            return False
        height, width = source_shape_yx
        # Mask-derived Napari polygons can trace image pixel edges at +/-0.5.
        min_y = -0.5
        min_x = -0.5
        max_y = height - 0.5
        max_x = width - 0.5
        return (
            float(self.min_y) < min_y
            or float(self.min_x) < min_x
            or float(self.max_y) > max_y
            or float(self.max_x) > max_x
        )

    def to_wire_mapping(self) -> dict[str, NapariWireValue]:
        if not self.has_coordinates:
            return {}
        return {
            "min_yx": (float(self.min_y), float(self.min_x)),
            "max_yx": (float(self.max_y), float(self.max_x)),
            "coordinate_count": self.coordinate_count,
        }

    @classmethod
    def from_shape_payload(
        cls,
        payload: Mapping[str, NapariWireValue],
    ) -> ShapeCoordinateBounds | None:
        coordinates = payload.get(NapariWireField.COORDINATES.value)
        if coordinates is not None:
            return cls.from_yx_coordinates(coordinates)
        center = payload.get(NapariWireField.CENTER.value)
        radii = payload.get(NapariWireField.RADII.value)
        if center is not None and radii is not None:
            return cls.from_center_radii(center, radii)
        return None

    @classmethod
    def from_yx_coordinates(
        cls,
        coordinates: NapariWireValue,
    ) -> ShapeCoordinateBounds | None:
        array = np.asarray(coordinates, dtype=float)
        if array.ndim == 1 and array.size == 2:
            array = array.reshape(1, 2)
        if array.ndim < 2 or array.shape[-1] != 2:
            return None
        points = array.reshape(-1, 2)
        return cls.from_points(points)

    @classmethod
    def from_center_radii(
        cls,
        center: NapariWireValue,
        radii: NapariWireValue,
    ) -> ShapeCoordinateBounds | None:
        center_array = np.asarray(center, dtype=float)
        radii_array = np.asarray(radii, dtype=float)
        if center_array.shape != (2,) or radii_array.shape != (2,):
            return None
        y, x = center_array
        radius_y, radius_x = radii_array
        return cls(
            min_y=float(y - radius_y),
            min_x=float(x - radius_x),
            max_y=float(y + radius_y),
            max_x=float(x + radius_x),
            coordinate_count=4,
        )

    @classmethod
    def from_points(cls, points: np.ndarray) -> ShapeCoordinateBounds:
        return cls(
            min_y=float(points[:, 0].min()),
            min_x=float(points[:, 1].min()),
            max_y=float(points[:, 0].max()),
            max_x=float(points[:, 1].max()),
            coordinate_count=int(points.shape[0]),
        )


@dataclass(slots=True)
class _NapariShapePayloadBudget:
    remaining_payloads: int | None

    def record_limit(self, maximum_per_record: int) -> int:
        if self.remaining_payloads is None:
            return maximum_per_record
        return min(maximum_per_record, self.remaining_payloads)

    def consume(self, payload_count: int) -> None:
        if self.remaining_payloads is None:
            return
        self.remaining_payloads -= payload_count
