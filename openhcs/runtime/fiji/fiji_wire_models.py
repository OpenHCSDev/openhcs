from __future__ import annotations

import threading
import logging
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import ClassVar, TypeAlias

import numpy as np
from polystore.streaming import StreamingSharedMemoryAuthority
from polystore.streaming.receivers.core import (
    GroupedWindowItems,
    WindowProjectionPayloadProvider,
)
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import ZMQConfig
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerProtocolStatus, ViewerWireField

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.runtime.fiji.fiji_macro_runtime import (
    FijiMacroExecutionRequest,
    FijiMacroExecutionResponse,
)
from openhcs.runtime.viewer.viewer_component_metadata import (
    ViewerComponentMetadataNormalizer,
    ViewerComponentNameMetadata,
)
from openhcs.runtime.viewer.viewer_control_actions import (
    ViewerControlAction,
    control_reply,
)
from openhcs.runtime.viewer.viewer_layer_projection import ViewerDimensionValues
from openhcs.runtime.viewer.viewer_lifecycle import (
    SettlementFailed,
    SettlementRunning,
    ViewerServerLaunchRequest,
)
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.utils.numba_runtime import NUMBA_FLOAT_DTYPES
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentMetadataPayload,
)
from openhcs.runtime.viewer.viewer_component_system import (
    ViewerBatchPayloadFields,
    ViewerComponentAxisSemantics,
    ViewerComponentValueDomainPayload,
    ViewerDisplayBatchContext,
    ViewerMappingDisplayConfigInput,
)
from openhcs.runtime.viewer.viewer_contract_types import (
    SettlementComplete,
    ViewerSettleProgress,
)
from openhcs.runtime.viewer.viewer_display import (
    DeclaredAxes,
    FijiDisplaySettings,
    FijiSlots,
)
from openhcs.runtime.viewer.viewer_protocol import (
    FijiPayloadKind,
    ViewerBatchContextWireField,
    ViewerBatchWireField,
    ViewerComponentValueOrdering,
    ViewerControlResponseField,
)

FijiWireScalar: TypeAlias = str | int | float | bool | None


FijiWireValue: TypeAlias = FijiWireScalar | np.ndarray | np.dtype | tuple | list | dict


FijiDimensionComponents: TypeAlias = list[str]


FijiDimensionValues: TypeAlias = list[tuple]


FijiCoordinateKey: TypeAlias = tuple[tuple, tuple, tuple]


FijiFixedLabels: TypeAlias = tuple[tuple[str, ComponentValue], ...]


@dataclass(slots=True)
class FijiBatchSettlementState:
    """Own queued and active Fiji display-batch settlement progress."""

    _lock: threading.Lock = field(default_factory=threading.Lock)
    _pending_item_count: int = 0
    _active_update: bool = False
    _active_item_count: int = 0
    _completed_update_count: int = 0
    _total_update_count: int = 0
    _active_route: str | None = None
    _active_route_work_unit_count: int = 0
    _route_serial: int = 0
    _failure_message: str | None = None

    def queue_items(self, item_count: int) -> None:
        """Record exact pending items independently of debounce drain timing."""

        if item_count <= 0:
            raise ValueError("Fiji settlement queue item count must be positive.")
        with self._lock:
            self._pending_item_count += item_count
            self._total_update_count += item_count

    def begin_pending_update(self, item_count: int) -> str:
        """Claim the exact pending debounce aggregate for native processing."""

        if item_count <= 0:
            raise ValueError("Fiji settlement active item count must be positive.")
        with self._lock:
            if self._active_update:
                raise RuntimeError(
                    f"Fiji settlement route {self._active_route!r} is already active."
                )
            if item_count > self._pending_item_count:
                raise RuntimeError(
                    f"Fiji settlement cannot claim {item_count} item(s); only "
                    f"{self._pending_item_count} are pending."
                )
            self._pending_item_count -= item_count
            self._active_update = True
            self._active_item_count = item_count
            self._route_serial += 1
            self._active_route = f"fiji-display-batch-{self._route_serial}"
            self._active_route_work_unit_count = 0
            return self._active_route

    def complete_active_work_unit(self, route: str) -> None:
        """Record one bounded native Fiji work unit."""

        with self._lock:
            self._require_active_route(route)
            self._active_route_work_unit_count += 1

    def complete_active_update(self, route: str) -> None:
        """Release one successfully rendered debounce aggregate."""

        with self._lock:
            self._require_active_route(route)
            self._active_update = False
            self._completed_update_count += self._active_item_count
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0

    def fail_active_update(self, route: str, error: Exception) -> None:
        """Retain a terminal native-rendering failure for settle callers."""

        with self._lock:
            self._require_active_route(route)
            self._active_update = False
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0
            self._failure_message = str(error)

    def progress(self) -> ViewerSettleProgress:
        """Project the thread-safe Fiji state onto the shared settle contract."""

        with self._lock:
            if self._failure_message is not None:
                phase = SettlementFailed
            elif (
                self._completed_update_count == self._total_update_count
                and not self._pending_item_count
                and not self._active_update
            ):
                phase = SettlementComplete
            else:
                phase = SettlementRunning
            return ViewerSettleProgress.classified(
                phase=phase,
                completed_update_count=self._completed_update_count,
                total_update_count=self._total_update_count,
                active_route=self._active_route,
                active_route_work_unit_count=(
                    self._active_route_work_unit_count
                    if self._active_route is not None
                    else 0
                ),
            )

    def failure_message(self) -> str | None:
        """Return the retained native-rendering failure, if any."""

        with self._lock:
            return self._failure_message

    def reset(self) -> None:
        """Reset terminal settlement state before a new persistent-viewer run."""

        with self._lock:
            if self._pending_item_count or self._active_update:
                raise RuntimeError(
                    "Cannot reset Fiji settlement while display work is pending "
                    "or active."
                )
            self._active_item_count = 0
            self._completed_update_count = 0
            self._total_update_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0
            self._failure_message = None

    def _require_active_route(self, route: str) -> None:
        if not self._active_update or self._active_route != route:
            raise RuntimeError(
                f"Cannot advance Fiji settlement route {route!r}; active route "
                f"is {self._active_route!r}."
            )


@dataclass(frozen=True)
class FijiDimensionStorage:
    """Stored ImageJ C/Z/T domains for one Fiji window."""

    c: FijiDimensionValues
    z: FijiDimensionValues
    t: FijiDimensionValues


@dataclass(frozen=True)
class FijiSharedMemorySpec:
    """Shared-memory image payload fields required before local copying."""

    name: str
    shape: tuple[int, ...]
    dtype: np.dtype


@dataclass(frozen=True)
class _FijiSharedMemoryWireFields:
    shm_name: str
    shape: Sequence[int]
    dtype: np.dtype | str

    def to_spec(self) -> FijiSharedMemorySpec:
        return FijiSharedMemorySpec(
            name=str(self.shm_name),
            shape=tuple(self.shape),
            dtype=np.dtype(self.dtype),
        )


@dataclass(frozen=True)
class FijiImagePayload:
    """Typed image payload used inside Fiji hyperstack construction."""

    data: np.ndarray
    metadata: Mapping[str, ComponentValue]
    transfer: ImageTransferIdentity | None = None

    @property
    def image_id(self) -> str | None:
        return None if self.transfer is None else self.transfer.image_id


@dataclass(frozen=True)
class FijiWireItem(WindowProjectionPayloadProvider):
    """Nominal Fiji stream item with all raw wire-key semantics localized."""

    payload: dict[str, FijiWireValue]
    transfer: ImageTransferIdentity | None = field(default=None, kw_only=True)

    @classmethod
    def from_payload(cls, payload: FijiWireValue) -> FijiWireItem:
        if not isinstance(payload, Mapping):
            raise TypeError("Fiji batch item must be a mapping.")
        return cls(dict(payload), transfer=ImageTransferIdentity.from_item(payload))

    @classmethod
    def from_payloads(cls, payloads: Sequence[FijiWireValue]) -> list[FijiWireItem]:
        return [cls.from_payload(payload) for payload in payloads]

    def window_projection_payload(self) -> Mapping[str, FijiWireValue]:
        return self.payload

    @property
    def payload_kind(self) -> FijiPayloadKind | None:
        raw = self.payload.get("data_type")
        return None if raw is None else FijiPayloadKind.from_payload(str(raw))

    @property
    def payload_kind_text(self) -> str | None:
        value = self.payload.get("data_type")
        if value is None:
            return None
        return str(value)

    @property
    def image_id(self) -> str | None:
        return None if self.transfer is None else self.transfer.image_id

    @property
    def metadata(self) -> Mapping[str, ComponentValue]:
        value = self.payload.get("metadata")
        if value is None:
            return {}
        if not isinstance(value, Mapping):
            raise TypeError("Fiji item metadata must be a mapping.")
        return ViewerComponentMetadataPayload.component_map(
            value,
            context="Fiji item metadata",
        )

    @property
    def data(self) -> np.ndarray:
        value = self.payload["data"]
        if not isinstance(value, np.ndarray):
            raise TypeError("Fiji image item data must be a numpy array.")
        return value

    @property
    def shared_memory(self) -> FijiSharedMemorySpec | None:
        kind = self.payload_kind
        if (
            kind is None
            or not kind.uses_shared_memory
            or "shm_name" not in self.payload
        ):
            return None
        return _FijiSharedMemoryWireFields(
            shm_name=self.payload["shm_name"],
            shape=self.payload["shape"],
            dtype=self.payload["dtype"],
        ).to_spec()

    def with_local_data(self, data: np.ndarray) -> FijiWireItem:
        copied = self.payload.copy()
        copied["data"] = data
        copied.pop("shm_name", None)
        copied.pop("shape", None)
        copied.pop("dtype", None)
        return replace(self, payload=copied)

    def image_payload(self) -> FijiImagePayload | None:
        if "data" not in self.payload:
            return None
        return FijiImagePayload(
            data=self.data,
            metadata=self.metadata,
            transfer=self.transfer,
        )

    @property
    def rois(self) -> Sequence[FijiWireValue]:
        value = self.payload.get("rois")
        if value is None:
            return ()
        if not isinstance(value, Sequence) or isinstance(value, str):
            raise TypeError("Fiji ROI item rois must be a sequence.")
        return value

    @property
    def path(self) -> str:
        value = self.payload.get("path")
        if value is None:
            return "unknown"
        return str(value)

    def for_item_handle(self, image_data_list: list[FijiImagePayload], request) -> None:
        """Handle item presence for FijiImagePayloadHandler.handle."""
        if self.shared_memory is not None:
            loaded = request.server.load_images_from_shared_memory([self.payload], error_callback=request.server.send_ack)
            image_data_list.extend((payload for loaded_item in loaded if (payload := FijiWireItem.from_payload(loaded_item).image_payload()) is not None))


@dataclass(frozen=True)
class FijiPayloadLocalPlaneExpander:
    """Project one ordered payload-local plane axis into scalar Fiji items."""

    declared_axes: DeclaredAxes

    def expand_items(
        self,
        items: Sequence[FijiWireItem],
    ) -> list[FijiWireItem]:
        return [projected for item in items for projected in self.expand_item(item)]

    def expand_item(self, item: FijiWireItem) -> tuple[FijiWireItem, ...]:
        domain = self._plane_component_domain(item)
        if not domain.entries:
            return (item,)
        if len(domain.entries) != 1:
            raise ValueError(
                "Fiji payload-local plane projection requires exactly one "
                "component declaration."
            )
        self._require_plane_axis(item)
        entry = domain.entries[0]
        if not entry.values:
            raise ValueError(
                "Fiji payload-local plane projection requires at least one "
                f"coordinate for component {entry.component!r}."
            )
        self._require_consistent_scalar_metadata(item, entry.component, entry.values)

        if ViewerWireField.DATA.value not in item.payload:
            if len(entry.values) != 1:
                raise ValueError(
                    "Fiji cannot project a multi-plane component declaration "
                    "without an image payload."
                )
            return (
                self._project_metadata_item(
                    item,
                    component=entry.component,
                    value=entry.values[0],
                ),
            )

        data = item.data
        if data.ndim < 3:
            raise ValueError(
                "Fiji payload-local plane projection requires an image with a "
                f"leading plane axis, got shape {data.shape!r}."
            )
        if data.shape[0] != len(entry.values):
            raise ValueError(
                "Fiji payload-local plane coordinate count does not match the "
                f"leading image axis: {len(entry.values)} != {data.shape[0]}."
            )
        return tuple(
            self._project_plane_item(
                item,
                component=entry.component,
                value=value,
                data=data[index],
            )
            for index, value in enumerate(entry.values)
        )

    def _plane_component_domain(
        self, item: FijiWireItem
    ) -> ViewerComponentValueDomainPayload:
        raw_domain = item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
        if raw_domain is None:
            return ViewerComponentValueDomainPayload.empty()
        if not isinstance(raw_domain, Mapping):
            raise TypeError("Fiji item plane_component_values field must be a mapping.")
        return ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
            raw_domain,
            declared_axes=self.declared_axes,
            context="Fiji image plane component values",
        )

    @staticmethod
    def _require_plane_axis(item: FijiWireItem) -> type[RuntimePlaneAxis]:
        raw_axis = item.payload.get(ViewerWireField.PLANE_AXIS.value)
        if raw_axis is None:
            raise ValueError(
                "Fiji payload-local plane component declaration requires plane_axis."
            )
        try:
            return RuntimePlaneAxis.named(raw_axis)
        except (TypeError, ValueError) as error:
            raise ValueError(
                f"Unsupported Fiji payload-local plane axis {raw_axis!r}."
            ) from error

    def _require_consistent_scalar_metadata(
        self,
        item: FijiWireItem,
        component: str,
        values: Sequence[ComponentValue],
    ) -> None:
        if component not in item.metadata:
            return
        normalized = ViewerComponentMetadataNormalizer(self.declared_axes).normalize_value(
            component,
            item.metadata[component],
        )
        if len(values) != 1 or normalized != values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {component!r}."
            )

    @staticmethod
    def _projected_payload(
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> dict[str, FijiWireValue]:
        payload = item.payload.copy()
        metadata = dict(item.metadata)
        metadata[component] = value
        payload[ViewerWireField.METADATA.value] = metadata
        payload.pop(ViewerWireField.PLANE_AXIS.value, None)
        payload.pop(ViewerWireField.PLANE_COMPONENT_VALUES.value, None)
        return payload

    @classmethod
    def _project_metadata_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> FijiWireItem:
        return FijiWireItem(
            cls._projected_payload(item, component=component, value=value)
        )

    @classmethod
    def _project_plane_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
        data: np.ndarray,
    ) -> FijiWireItem:
        payload = cls._projected_payload(item, component=component, value=value)
        payload[ViewerWireField.DATA.value] = data
        return FijiWireItem(payload)


@dataclass(frozen=True)
class FijiImageItemCollection:
    """Typed collection of Fiji image item payloads."""

    items: tuple[FijiImagePayload, ...]

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> FijiImageItemCollection:
        return cls(tuple(images))

    def coordinate_payload_lookup(
        self,
        coordinates: FijiHyperstackCoordinates,
    ) -> dict[FijiCoordinateKey, FijiImagePayload]:
        return {coordinates.key(item.metadata): item for item in self.items}

    def coordinate_data_lookup(
        self,
        coordinates: FijiHyperstackCoordinates,
    ) -> dict[FijiCoordinateKey, np.ndarray]:
        return {coordinates.key(item.metadata): item.data for item in self.items}


@dataclass(frozen=True)
class FijiImagePlaneLookup:
    """Image planes keyed by their shared OpenHCS C/Z/T coordinate tuple."""

    planes: dict[FijiCoordinateKey, np.ndarray]

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
        coordinates: FijiHyperstackCoordinates,
    ) -> FijiImagePlaneLookup:
        return cls(
            FijiImageItemCollection.from_images(images).coordinate_data_lookup(
                coordinates
            )
        )

    def contains(self, key: FijiCoordinateKey) -> bool:
        return key in self.planes

    def data_for(self, key: FijiCoordinateKey) -> np.ndarray:
        return self.planes[key]


class FijiPlaneGeometry:
    """2D plane extraction and spatial padding for Fiji stacks."""

    @staticmethod
    def extract_2d_plane(np_data: np.ndarray) -> np.ndarray:
        if np_data.ndim == 3:
            return np_data[np_data.shape[0] // 2]
        return np_data

    @staticmethod
    def pad_to_shape(
        np_data: np.ndarray,
        target_height: int,
        target_width: int,
    ) -> np.ndarray:
        current_height, current_width = np_data.shape[-2:]
        if current_height == target_height and current_width == target_width:
            return np_data

        if current_height > target_height or current_width > target_width:
            raise ValueError(
                f"Cannot pad plane {(current_height, current_width)} "
                f"to smaller target {(target_height, target_width)}"
            )

        padded = np.zeros((target_height, target_width), dtype=np_data.dtype)
        padded[:current_height, :current_width] = np_data
        return padded

    @classmethod
    def target_spatial_shape(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> tuple[int, int]:
        max_height = 0
        max_width = 0
        for image in FijiImageItemCollection.from_images(images).items:
            plane = cls.extract_2d_plane(image.data)
            height, width = plane.shape[-2:]
            max_height = max(max_height, height)
            max_width = max(max_width, width)
        return max_height, max_width


@dataclass(frozen=True)
class FijiStackSliceLabelBuilder:
    """Build ImageJ slice labels from Fiji hyperstack coordinates."""

    coordinates: FijiHyperstackCoordinates

    def label_for(self, key: FijiCoordinateKey) -> str:
        label_parts = [
            f"{axis.name.upper()}{'_'.join(str(value) for value in axis_key)}"
            for axis_key, axis in zip(key, self.coordinates.axes(), strict=True)
            if axis.components
        ]
        if label_parts:
            return "_".join(label_parts)
        return "slice"


@dataclass(frozen=True)
class FijiImageStackBuilder:
    """Create an ImageJ ImageStack from typed Fiji image planes."""

    PLANES_PER_WORK_UNIT: ClassVar[int] = 32

    image_lookup: FijiImagePlaneLookup
    coordinates: FijiHyperstackCoordinates
    width: int
    height: int

    def build(
        self,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        import scyjava as sj

        ImageStack = sj.jimport("ij.ImageStack")
        stack = ImageStack(self.width, self.height)
        label_builder = FijiStackSliceLabelBuilder(self.coordinates)
        pending_plane_count = 0

        for t_key in self.coordinates.t.values:
            for z_key in self.coordinates.z.values:
                for c_key in self.coordinates.c.values:
                    key = (c_key, z_key, t_key)
                    if self.image_lookup.contains(key):
                        processor = self._processor_for_key(key)
                        stack.addSlice(label_builder.label_for(key), processor)
                    else:
                        stack.addSlice("BLANK", self._blank_processor(sj))
                    pending_plane_count += 1
                    if pending_plane_count == self.PLANES_PER_WORK_UNIT:
                        if work_unit_completed is not None:
                            work_unit_completed()
                        pending_plane_count = 0
        if pending_plane_count and work_unit_completed is not None:
            work_unit_completed()
        return stack

    def _processor_for_key(self, key: FijiCoordinateKey):
        plane = FijiPlaneGeometry.extract_2d_plane(self.image_lookup.data_for(key))
        plane = FijiPlaneGeometry.pad_to_shape(plane, self.height, self.width)
        return self.processor_for_padded_plane(plane)

    def processor_for_padded_plane(self, plane: np.ndarray):
        """Convert one exact-size NumPy plane through ImageJ's pixel owner."""
        if plane.shape != (self.height, self.width):
            raise ValueError(
                f"Fiji padded plane has shape {plane.shape!r}, expected "
                f"{(self.height, self.width)!r}."
            )
        import jpype
        import scyjava as sj

        flattened = np.ascontiguousarray(plane).flatten()
        return self._processor_for_flattened_plane(flattened, jpype, sj)

    def _processor_for_flattened_plane(self, flattened: np.ndarray, jpype, sj):
        ByteProcessor = sj.jimport("ij.process.ByteProcessor")
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        FloatProcessor = sj.jimport("ij.process.FloatProcessor")

        if flattened.dtype == np.uint8:
            java_array = jpype.JArray(jpype.JByte)(flattened.astype(np.int8))
            return ByteProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in (np.uint16, np.int16):
            java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
            return ShortProcessor(self.width, self.height, java_array, None)
        if flattened.dtype in NUMBA_FLOAT_DTYPES:
            java_array = jpype.JArray(jpype.JFloat)(flattened.astype(np.float32))
            return FloatProcessor(self.width, self.height, java_array)

        java_array = jpype.JArray(jpype.JShort)(flattened.astype(np.int16))
        return ShortProcessor(self.width, self.height, java_array, None)

    def _blank_processor(self, sj):
        ShortProcessor = sj.jimport("ij.process.ShortProcessor")
        return ShortProcessor(self.width, self.height)


@dataclass(frozen=True)
class FijiDimensionAxis:
    """One ImageJ hyperstack axis backed by one or more OpenHCS components."""

    name: str
    components: FijiDimensionComponents
    values: FijiDimensionValues

    @classmethod
    def collect(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        items: Sequence[FijiWireItem],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(item.metadata, components)
            for item in items
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    @classmethod
    def collect_from_images(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        images: Sequence[FijiImagePayload],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(image.metadata, components)
            for image in images
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    def with_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return FijiDimensionAxis(
            name=self.name,
            components=self.components,
            values=values,
        )

    def merge_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return self.with_values(
            ViewerDimensionValues.merge(
                self.values,
                values,
            )
        )

    def value_tuple(self, metadata: Mapping[str, ComponentValue]) -> tuple:
        return ViewerDimensionValues.value_tuple(metadata, self.components)

    def index(self, metadata: Mapping[str, ComponentValue]) -> int:
        return ViewerDimensionValues.index(
            metadata,
            self.components,
            self.values,
        )

    def label_for_value(
        self,
        axis_value: Sequence[ComponentValue],
        component_names_metadata: ViewerComponentNameMetadata,
        *,
        fallback_label: str,
    ) -> str:
        labels = component_names_metadata.compact_tuple_labels(
            self.components,
            axis_value,
            context=f"Fiji {self.name!r} axis",
        )
        if labels:
            return " | ".join(labels)
        return fallback_label

    def labels_for_position(
        self,
        one_based_position: int,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> list[str]:
        if not self.components or not self.values:
            return []
        if one_based_position <= 0 or one_based_position > len(self.values):
            return []
        return component_names_metadata.compact_tuple_labels(
            self.components,
            self.values[one_based_position - 1],
            context=f"Fiji {self.name!r} axis",
        )


@dataclass(frozen=True)
class FijiHyperstackCoordinates:
    """Complete ImageJ C/Z/T coordinate domain for one Fiji window."""

    c: FijiDimensionAxis
    z: FijiDimensionAxis
    t: FijiDimensionAxis

    def axes(self) -> tuple[FijiDimensionAxis, FijiDimensionAxis, FijiDimensionAxis]:
        """The hyperstack dimensions in ImageJ's C, Z, T order."""

        return (self.c, self.z, self.t)

    def merge_storage(
        self,
        stored: FijiDimensionStorage,
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=self.c.merge_values(stored.c),
            z=self.z.merge_values(stored.z),
            t=self.t.merge_values(stored.t),
        )

    def storage(self) -> FijiDimensionStorage:
        return FijiDimensionStorage(
            c=self.c.values,
            z=self.z.values,
            t=self.t.values,
        )

    def dimensions(self) -> tuple[int, int, int]:
        return tuple(len(axis.values) for axis in self.axes())

    def key(self, metadata: Mapping[str, ComponentValue]) -> FijiCoordinateKey:
        return tuple(axis.value_tuple(metadata) for axis in self.axes())

    def imagej_position(
        self,
        metadata: Mapping[str, ComponentValue],
    ) -> tuple[int, int, int]:
        return tuple(axis.index(metadata) + 1 for axis in self.axes())

    def stack_index(self, key: FijiCoordinateKey) -> int:
        """Return the 1-based ImageJ stack position for a C/Z/T key."""
        c_key, z_key, t_key = key
        c_idx = self.c.values.index(c_key)
        z_idx = self.z.values.index(z_key)
        t_idx = self.t.values.index(t_key)
        n_channels, n_slices, _ = self.dimensions()
        return (t_idx * n_slices * n_channels) + (z_idx * n_channels) + c_idx + 1

    def contains_axis_values(self, key: FijiCoordinateKey) -> bool:
        return all(
            axis_key in axis.values
            for axis_key, axis in zip(key, self.axes(), strict=True)
        )

    def label_text_for_position(
        self,
        *,
        imp,
        component_names_metadata: ViewerComponentNameMetadata,
        fixed_labels: FijiFixedLabels,
    ) -> str | None:
        labels = [
            component_names_metadata.compact_label(component, value)
            for component, value in fixed_labels
        ]
        labels.extend(
            self.c.labels_for_position(
                imp.getChannel(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.z.labels_for_position(
                imp.getSlice(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.t.labels_for_position(
                imp.getFrame(),
                component_names_metadata,
            )
        )
        if not labels:
            return None
        return " | ".join(labels)

logger = logging.getLogger(__name__)


FijiDisplayRange: TypeAlias = tuple[float, float]


FijiDisplayRanges: TypeAlias = list[FijiDisplayRange]


@dataclass(frozen=True)
class FijiDisplayItemContext(ViewerDisplayBatchContext[FijiDisplaySettings]):
    """Shared Fiji display context for item batches and deferred processing."""


@dataclass(frozen=True)
class FijiBatchProcessingContext(FijiDisplayItemContext):
    """Semantic context carried through PolyStore's debounced batch engine."""

    images_dir: str | None


@dataclass(frozen=True)
class FijiImageIntensityRange:
    """Global display range across typed Fiji image payloads."""

    minimum: float
    maximum: float

    @classmethod
    def from_images(
        cls,
        images: Sequence[FijiImagePayload],
    ) -> FijiImageIntensityRange:
        minimum = float("inf")
        maximum = float("-inf")
        for image in FijiImageItemCollection.from_images(images).items:
            plane = FijiPlaneGeometry.extract_2d_plane(image.data)
            minimum = min(minimum, float(np.min(plane)))
            maximum = max(maximum, float(np.max(plane)))
        return cls(minimum=minimum, maximum=maximum)


@dataclass(frozen=True)
class FijiSharedMemoryItemCopier:
    """Copy shared-memory Fiji image payloads into local process memory."""

    send_error_ack: Callable[[ImageTransferIdentity | None, str], None]

    def copy(self, items: Sequence[FijiWireItem]) -> list[FijiWireItem]:
        copied_items = []
        for item in items:
            shared_memory_spec = item.shared_memory
            if shared_memory_spec is None:
                copied_items.append(item)
                continue

            try:
                data = StreamingSharedMemoryAuthority.copy_sender_owned_array(
                    name=shared_memory_spec.name,
                    shape=shared_memory_spec.shape,
                    dtype=shared_memory_spec.dtype,
                )
                copied_items.append(item.with_local_data(data))
                logger.debug(
                    "📋 FIJI SERVER: Copied image data from shared memory %s",
                    shared_memory_spec.name,
                )
            except Exception as error:
                logger.error(
                    "📋 FIJI SERVER: Failed to copy from shared memory %s: %s",
                    shared_memory_spec.name,
                    error,
                )
                self.send_error_ack(item.transfer, str(error))
        return copied_items


@dataclass(frozen=True)
class FijiHyperstackCoordinateComponents:
    """OpenHCS components assigned to ImageJ C/Z/T dimensions."""

    c: FijiDimensionComponents
    z: FijiDimensionComponents
    t: FijiDimensionComponents

    def collect(self, items: Sequence[FijiWireItem]) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect(
                name="c",
                components=self.c,
                items=items,
            ),
            z=FijiDimensionAxis.collect(
                name="z",
                components=self.z,
                items=items,
            ),
            t=FijiDimensionAxis.collect(
                name="t",
                components=self.t,
                items=items,
            ),
        )

    def collect_images(
        self,
        images: Sequence[FijiImagePayload],
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect_from_images(
                name="c",
                components=self.c,
                images=images,
            ),
            z=FijiDimensionAxis.collect_from_images(
                name="z",
                components=self.z,
                images=images,
            ),
            t=FijiDimensionAxis.collect_from_images(
                name="t",
                components=self.t,
                images=images,
            ),
        )


@dataclass(frozen=True)
class FijiItemBatch(FijiDisplayItemContext):
    """Shared Fiji item batch payload after display/config normalization."""

    items: list[FijiWireItem]


@dataclass(frozen=True)
class FijiWindowProcessingRequest(FijiDisplayItemContext):
    """Inputs for processing one Fiji window projection."""

    window_key: str
    projection: FijiWindowItemProjection

    @property
    def items(self) -> list[FijiWireItem]:
        return self.projection.windows[self.window_key]

    @property
    def coordinate_components(self) -> FijiHyperstackCoordinateComponents:
        return self.projection.coordinate_components

    @property
    def fixed_labels(self) -> FijiFixedLabels:
        return self.projection.fixed_window_labels[self.window_key]


class FijiControlAction(ViewerControlAction, family_root=True):
    """Fiji control actions, answered on the server's control thread."""

    __registry__: ClassVar[dict[str, type[ViewerControlAction]]] = {}


class FijiRunMacroControlAction(FijiControlAction):
    """Execute an ImageJ macro inside the managed PyImageJ process."""

    message_type = FijiMacroExecutionRequest.message_type

    def handle(self, server, message: Mapping[str, FijiWireValue]) -> dict[str, object]:
        payload = message.get(ViewerControlResponseField.PAYLOAD.value)
        try:
            if not isinstance(payload, FijiMacroExecutionRequest):
                raise TypeError(
                    "Fiji macro control payload must be a FijiMacroExecutionRequest."
                )
            outputs = payload.execute(server.ij)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            logger.exception("Managed Fiji macro execution failed")
            return control_reply(ViewerProtocolStatus.ERROR, message=str(error))
        return control_reply(
            ViewerProtocolStatus.SUCCESS,
            payload=FijiMacroExecutionResponse(outputs),
        )


FIJI_BATCH_REQUIRED_FIELDS: tuple[
    ViewerBatchWireField | ViewerBatchContextWireField, ...
] = (
    ViewerBatchWireField.IMAGES,
    ViewerBatchWireField.DISPLAY_CONFIG,
    ViewerBatchContextWireField.IMAGES_DIR,
    ViewerBatchWireField.COMPONENT_NAMES_METADATA,
    ViewerBatchWireField.COMPONENT_VALUE_DOMAIN,
)


@dataclass(frozen=True)
class FijiBatchWireParser:
    """Validate and normalize one raw Fiji batch message."""

    payload: Mapping[str, FijiWireValue]

    def batch_message(self) -> FijiBatchMessage:
        fields = ViewerBatchPayloadFields(self.payload, "Fiji batch message")
        fields.require_batch_message()
        fields.require_fields(FIJI_BATCH_REQUIRED_FIELDS)
        raw_items = fields.required_sequence(ViewerBatchWireField.IMAGES)
        display_config_payload = fields.required_mapping(
            ViewerBatchWireField.DISPLAY_CONFIG
        )
        display_config = FijiDisplaySettings.from_display_payload(display_config_payload)
        component_axis_semantics = fields.component_axis_semantics(
            ViewerMappingDisplayConfigInput(display_config_payload),
            context="Fiji component value domain",
        )
        component_names_metadata = fields.required_component_names_metadata(
            declared_axes=component_axis_semantics.layout.declared_axes,
            context="Fiji batch component-name metadata",
        )
        return FijiBatchMessage(
            items=FijiWireItem.from_payloads(raw_items),
            viewer_display_config=display_config,
            images_dir=fields.required_optional_string(
                ViewerBatchContextWireField.IMAGES_DIR
            ),
            store=component_names_metadata.store,
            declared_axes=component_names_metadata.declared_axes,
            entries=component_axis_semantics.entries,
            layout=component_axis_semantics.layout,
        )


@dataclass(frozen=True)
class FijiBatchMessage(FijiItemBatch):
    """Validated Fiji stream batch payload."""

    images_dir: str | None

    def processing_context(self) -> FijiBatchProcessingContext:
        return FijiBatchProcessingContext(
            viewer_display_config=self.viewer_display_config,
            images_dir=self.images_dir,
            store=self.store,
            declared_axes=self.declared_axes,
            entries=self.entries,
            layout=self.layout,
        )


@dataclass(frozen=True)
class FijiPayloadKindItemGroup:
    """Items for one registered Fiji streaming handler type."""

    payload_stream_data_type: StreamingDataType
    items: list[FijiWireItem] = field(default_factory=list)

    def accepts(self, payload_kind: FijiPayloadKind) -> bool:
        return self.payload_stream_data_type is payload_kind.streaming_data_type

    def add(self, item: FijiWireItem) -> None:
        self.items.append(item)


@dataclass(frozen=True)
class FijiWindowItemProjection(GroupedWindowItems[FijiWireItem]):
    """Fiji-owned bridge from component layout to windowed item processing."""

    coordinate_components: FijiHyperstackCoordinateComponents
    component_value_counts: tuple[tuple[str, int], ...]

    @classmethod
    def from_items(
        cls,
        items: Sequence[FijiWireItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> FijiWindowItemProjection:
        projected_items = FijiPayloadLocalPlaneExpander(
            component_axis_semantics.layout.declared_axes
        ).expand_items(items)
        layout = component_axis_semantics.layout
        projection = layout.group_window_payload_providers(projected_items)
        return cls(
            window_components=projection.window_components,
            coordinate_components=FijiHyperstackCoordinateComponents(
                c=layout.components_in(FijiSlots.HyperstackChannel),
                z=layout.components_in(FijiSlots.HyperstackSlice),
                t=layout.components_in(FijiSlots.HyperstackFrame),
            ),
            windows=projection.windows,
            fixed_window_labels=projection.fixed_window_labels,
            component_value_counts=component_axis_semantics.component_value_counts(
                component_axis_semantics.layout.component_order
            ),
        )

    def log_summary(self) -> None:
        logger.info(
            "🔍 FIJI SERVER: Component cardinality: %s",
            list(self.component_value_counts),
        )
        logger.info("🗂️  FIJI SERVER: Dimension mapping:")
        logger.info("  WINDOW: %s", self.window_components)
        logger.info("  CHANNEL: %s", self.coordinate_components.c)
        logger.info("  SLICE: %s", self.coordinate_components.z)
        logger.info("  FRAME: %s", self.coordinate_components.t)


@dataclass(frozen=True)
class FijiViewerServerLaunchConfig(ViewerServerLaunchRequest):
    """Nominal launch configuration for a Fiji viewer server process."""

    fiji_viewer_title: str
    fiji_display_config: FijiDisplaySettings | None
    display_enabled: bool = True
    zmq_config: ZMQConfig | None = None

    @property
    def resolved_zmq_config(self) -> ZMQConfig:
        if self.zmq_config is not None:
            return self.zmq_config
        return OPENHCS_ZMQ_CONFIG


@dataclass(frozen=True)
class FijiInteractiveModeFailure:
    """Classify PyImageJ interactive-mode startup failures at the boundary."""

    error: OSError

    CANNOT_ENABLE_INTERACTIVE_MODE: ClassVar[str] = "Cannot enable interactive mode"

    def is_supported_headless_fallback(self) -> bool:
        return any(
            str(argument) == self.CANNOT_ENABLE_INTERACTIVE_MODE
            for argument in self.error.args
        )


@dataclass(frozen=True)
class FijiRoiManagerProvider:
    """Create or retrieve the ImageJ ROI manager on the correct thread."""

    def manager(self):
        import scyjava as sj

        RoiManager = sj.jimport("ij.plugin.frame.RoiManager")
        roi_manager = RoiManager.getInstance()
        if roi_manager is not None:
            return roi_manager

        roi_manager_holder = [None]
        self.invoke_on_event_dispatch_thread(
            lambda: roi_manager_holder.__setitem__(0, RoiManager())
        )
        return roi_manager_holder[0]

    def add_rois(self, roi_manager, java_rois: Sequence[object]) -> None:
        """Apply one bounded ROI-manager mutation on Swing's event thread."""

        def add_work_unit() -> None:
            for java_roi in java_rois:
                roi_manager.addRoi(java_roi)

        self.invoke_on_event_dispatch_thread(add_work_unit)

    def show(self, roi_manager) -> None:
        """Show the ROI manager on Swing's event thread."""

        self.invoke_on_event_dispatch_thread(lambda: roi_manager.setVisible(True))

    @staticmethod
    def invoke_on_event_dispatch_thread(action: Callable[[], None]) -> None:
        """Run one bounded ImageJ UI mutation on Swing's event thread."""

        import scyjava as sj

        try:
            from jpype import JImplements, JOverride
        except ImportError:
            logger.warning(
                "JPype not available; running Fiji UI work without EDT dispatch."
            )
            action()
            return

        SwingUtilities = sj.jimport("javax.swing.SwingUtilities")
        if SwingUtilities.isEventDispatchThread():
            action()
            return

        @JImplements("java.lang.Runnable")
        class FijiUiWorkUnit:
            @JOverride
            def run(self):
                action()

        SwingUtilities.invokeAndWait(FijiUiWorkUnit())


@dataclass(frozen=True)
class FijiWindowCoordinateResolution:
    """Coordinate domain resolved against stored per-window dimensions."""

    coordinates: FijiHyperstackCoordinates
    stored: FijiDimensionStorage | None = None

    @property
    def has_stored_dimensions(self) -> bool:
        return False

    def expanded_dimensions(self) -> bool:
        if self.stored is None:
            return False
        return (
            len(self.coordinates.c.values) > len(self.stored.c)
            or len(self.coordinates.z.values)
            > len(self.stored.z)
            or len(self.coordinates.t.values) > len(self.stored.t)
        )

    def when_has_stored_dimensions(self, request, coordinates, logger) -> None:
        """Handle has_stored_dimensions branch on FijiWindowCoordinateResolution."""
        logger.info(f"🔬 FIJI SERVER: First batch for window '{request.window_key}': {len(coordinates.c.values)}C x {len(coordinates.z.values)}Z x {len(coordinates.t.values)}T")


@dataclass(frozen=True)
class HasStoredDimensionsFijiWindowCoordinateResolution(FijiWindowCoordinateResolution):
    """FijiWindowCoordinateResolution subtype where has_stored_dimensions holds."""

    @property
    def has_stored_dimensions(self) -> bool:
        return True

    def when_has_stored_dimensions(self, request, coordinates, logger) -> None:
        stored = self.stored
        if self.expanded_dimensions():
            logger.info(f"🔬 FIJI SERVER: Expanded dimensions for window '{request.window_key}': {len(stored.c)}→{len(coordinates.c.values)}C, {len(stored.z)}→{len(coordinates.z.values)}Z, {len(stored.t)}→{len(coordinates.t.values)}T")
        else:
            logger.info(f"🔬 FIJI SERVER: Reusing stored dimension values for window '{request.window_key}'")


class FijiWindowState:
    """Mutable state for one Fiji window/hyperstack identity."""

    __slots__ = (
        "dimension_storage",
        "fixed_labels",
        "image_plus",
        "images",
        "roi_group_id",
        "window_key",
    )

    def __init__(
        self,
        window_key: str,
        image_plus=None,
        images: Sequence[FijiImagePayload] = (),
    ) -> None:
        self.window_key = window_key
        self.image_plus = image_plus
        self.images = list(images)
        self.dimension_storage: FijiDimensionStorage | None = None
        self.fixed_labels: FijiFixedLabels = ()
        self.roi_group_id: int | None = None

    def has_hyperstack(self) -> bool:
        return self.image_plus is not None

    def is_visible(self) -> bool:
        if self.image_plus is None:
            return False
        try:
            window = self.image_plus.getWindow()
            return window is not None and window.isVisible()
        except (RuntimeError, OSError, TypeError, ValueError):
            return False

    def close_hyperstack(self) -> None:
        if self.image_plus is None:
            return
        try:
            self.image_plus.close()
        except (RuntimeError, OSError, TypeError, ValueError):
            pass
        self.image_plus = None

    def for_state_count_with_dimensions(self):
        """Handle state presence for FijiWindowRegistry.count_with_dimensions."""
        if self.dimension_storage is not None:
            return 1
        return 0

    def for_state_group_id(self, owner: FijiWindowRegistry) -> None:
        """Handle state presence for FijiWindowRegistry.group_id."""
        if self.roi_group_id is None:
            self.roi_group_id = owner._next_group_id
            owner._next_group_id += 1

    def for_state_store_hyperstack(self, image_plus) -> None:
        """Handle state presence for FijiWindowRegistry.store_hyperstack."""
        if self.image_plus is not None and self.image_plus is not image_plus:
            self.close_hyperstack()

    def for_state_resolve_coordinates(self, current_coordinates: FijiHyperstackCoordinates) -> FijiWindowCoordinateResolution:
        """Handle state presence for FijiWindowRegistry.resolve_coordinates."""
        if self.dimension_storage is None:
            return FijiWindowCoordinateResolution(current_coordinates)
        return HasStoredDimensionsFijiWindowCoordinateResolution(current_coordinates.merge_storage(self.dimension_storage), self.dimension_storage)


class FijiWindowRegistry:
    """Own Fiji window state and keep window-scoped identities consistent."""

    def __init__(self) -> None:
        self._states: dict[str, FijiWindowState] = {}
        self._next_group_id = 1

    def state_for(self, window_key: str) -> FijiWindowState:
        if window_key not in self._states:
            self._states[window_key] = FijiWindowState(window_key)
        return self._states[window_key]

    def count_with_dimensions(self) -> int:
        return sum(state.for_state_count_with_dimensions() for state in self._states.values())

    def clear_dimensions_and_labels(self) -> None:
        for state in self._states.values():
            state.dimension_storage = None
            state.fixed_labels = ()

    def resolve_coordinates(
        self,
        window_key: str,
        current_coordinates: FijiHyperstackCoordinates,
    ) -> FijiWindowCoordinateResolution:
        state = self._states.get(window_key)
        if state is None:
            return FijiWindowCoordinateResolution(current_coordinates)
        return state.for_state_resolve_coordinates(current_coordinates)

    def store_dimensions(
        self,
        window_key: str,
        coordinates: FijiHyperstackCoordinates,
    ) -> None:
        self.state_for(window_key).dimension_storage = coordinates.storage()

    def store_fixed_labels(
        self,
        window_key: str,
        fixed_labels: Sequence[tuple[str, ComponentValue]],
    ) -> None:
        self.state_for(window_key).fixed_labels = tuple(fixed_labels)

    def fixed_labels(self, window_key: str) -> FijiFixedLabels:
        state = self._states.get(window_key)
        if state is None:
            return ()
        return state.fixed_labels

    def open_hyperstack(self, window_key: str):
        state = self._states.get(window_key)
        if state is None or not state.has_hyperstack():
            return None
        if state.is_visible():
            return state.image_plus
        self.remove(window_key, close_hyperstack=False)
        return None

    def images(self, window_key: str) -> list[FijiImagePayload]:
        return list(self.state_for(window_key).images)

    def replace_images(
        self,
        window_key: str,
        images: Sequence[FijiImagePayload],
    ) -> None:
        self.state_for(window_key).images = list(images)

    def store_hyperstack(
        self,
        window_key: str,
        image_plus,
        images: Sequence[FijiImagePayload],
    ) -> None:
        state = self.state_for(window_key)
        state.for_state_store_hyperstack(image_plus)
        state.image_plus = image_plus
        state.images = list(images)

    def remove(self, window_key: str, *, close_hyperstack: bool = True) -> None:
        state = self._states.pop(window_key, None)
        if state is not None and close_hyperstack:
            state.close_hyperstack()

    def group_id(self, window_key: str) -> int:
        state = self.state_for(window_key)
        state.for_state_group_id(self)
        return state.roi_group_id
