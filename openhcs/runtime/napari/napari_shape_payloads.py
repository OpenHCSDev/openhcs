from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraypipe.runtime.viewer.viewer_protocol import ViewerBatchWireField
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.runtime.napari.napari_shape_layer_payload import VisualMetadataField
from openhcs.runtime.napari.napari_streaming_handlers import LayerData
from openhcs.runtime.napari.napari_viewer_models import NapariWireValue


class NapariWireField(str, Enum):
    """Wire keys used by Napari stream and ROI payloads."""

    CENTER = "center"
    COORDINATES = "coordinates"
    RADII = "radii"


@dataclass(frozen=True, slots=True)
class PayloadField:
    """Typed accessor bound to one key of a JSON-derived payload mapping."""

    payload_map: PayloadMap
    field: NapariWireField | ViewerBatchWireField | ViewerWireField

    def required(self) -> NapariWireValue:
        if self.field.value not in self.payload_map.payload:
            raise ValueError(
                f"{self.payload_map.context} missing required payload field '{self.field.value}'"
            )
        return self.payload_map.payload[self.field.value]

    def optional(self) -> NapariWireValue | None:
        if self.field.value in self.payload_map.payload:
            return self.payload_map.payload[self.field.value]
        return None

    def required_mapping(self) -> Mapping[str, NapariWireValue]:
        return self._mapping(self.required())

    def optional_mapping(self) -> Mapping[str, NapariWireValue]:
        if self.field.value not in self.payload_map.payload:
            return {}
        return self._mapping(self.payload_map.payload[self.field.value])

    def _mapping(
        self,
        value: NapariWireValue,
    ) -> Mapping[str, NapariWireValue]:
        if not isinstance(value, dict):
            raise TypeError(
                f"{self.payload_map.context} field '{self.field.value}' must be a dict, "
                f"got {type(value).__name__}"
            )
        return value


@dataclass(frozen=True)
class PayloadMap:
    """Typed accessor for one JSON-derived payload mapping."""

    payload: Mapping[str, NapariWireValue]
    context: str

    def __getitem__(
        self,
        field: NapariWireField | ViewerBatchWireField | ViewerWireField,
    ) -> PayloadField:
        """Bind field decoding to one wire key."""
        return PayloadField(self, field)


@dataclass(frozen=True)
class ShapePayload:
    """Typed view of one Napari ROI shape payload."""

    payload: Mapping[str, NapariWireValue]

    @property
    def shape_type(self) -> str:
        return str(
            PayloadMap(self.payload, "Napari shape payload")[
                ViewerBatchWireField.TYPE
            ].required()
        )

    @property
    def coordinates(self) -> LayerData:
        return PayloadMap(self.payload, "Napari shape payload")[
            NapariWireField.COORDINATES
        ].required()

    @property
    def metadata(self) -> VisualMetadata:
        return VisualMetadata(
            PayloadMap(self.payload, "Napari shape payload")[
                ViewerWireField.METADATA
            ].optional_mapping()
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
