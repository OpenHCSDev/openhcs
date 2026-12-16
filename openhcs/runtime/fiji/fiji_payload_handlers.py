from __future__ import annotations

import logging
import time
from dataclasses import dataclass
from typing import ClassVar

from arraypipe.config.streaming_config_factory import ViewerProcessLaunchConfig
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import TransportMode, ZMQConfig
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
from pathlib import Path
from polystore.roi_converters import FijiROIConverter
import traceback

from collections.abc import Callable, Mapping
import zmq
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from arraypipe.runtime.viewer.viewer_control_actions import ViewerServerPort
from arraypipe.runtime.viewer.viewer_control_protocol import ApplicationViewerServerABC
from polystore.imagej_runtime import FIJI_IMAGEJ_RUNTIME
from openhcs.application import OpenHCS
from openhcs.runtime.viewer.viewer_families import FijiViewer
from collections.abc import Sequence
from dataclasses import field
import numpy as np
from arraypipe.util.numba_runtime import NUMBA_FLOAT_DTYPES

import json
import threading
from arraypipe.axes.viewer_component_system import (
    ViewerStreamingDataTypeHandler,
    ViewerStreamingDataTypeHandlerMeta,
)
from polystore.streaming.receivers.core import DebouncedBatchEngine
from zmqruntime.messages import ImageTransferIdentity

from contextlib import AbstractContextManager

from arraypipe.execution.viewer_contract_types import (
    SettlementComplete,
)
from arraypipe.runtime.viewer.viewer_control_protocol import (
    SettlementFailed,
    SettlementRunning,
)

from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from polystore.streaming.receivers.core import GroupedWindowItems
from openhcs.runtime.viewer.fiji_display_settings import FijiSlots

from arraypipe.axes.declared_axes import DeclaredAxes
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxis
from polystore.streaming import StreamingSharedMemoryAuthority
from zmqruntime.viewer_protocol import ViewerWireField

from typing import TypeAlias
from arraypipe.axes.viewer_component_ordering import ViewerComponentValueOrdering
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerDimensionValues
from enum import Enum
from dataclasses import replace
from arraypipe.axes.viewer_batch_payloads import (
    ViewerBatchPayloadFields,
    ViewerDisplayBatchContext,
)
from arraypipe.axes.viewer_component_coordinates import (
    ViewerComponentMetadataPayload,
)
from arraypipe.axes.viewer_component_system import ViewerMappingDisplayConfigInput
from arraypipe.runtime.viewer.viewer_control_actions import (
    ViewerControlAction,
    control_reply,
)
from arraypipe.runtime.viewer.viewer_launch import ViewerServerLaunchRequest
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchContextWireField,
    ViewerBatchWireField,
    ViewerControlResponseField,
)
from polystore.streaming.receivers.core import WindowProjectionPayloadProvider
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.runtime.fiji.fiji_macro_runtime import (
    FijiMacroExecutionRequest,
    FijiMacroExecutionResponse,
)

logger = logging.getLogger(__name__)
class FijiPayloadKind(Enum):
    """Payload strings sent to the Fiji viewer process."""

    IMAGE = ("image", StreamingDataType.IMAGE, True)
    ROIS = ("rois", StreamingDataType.ROIS, False)

    def __init__(
        self,
        wire_value: str,
        streaming_data_type: StreamingDataType,
        uses_shared_memory: bool,
    ) -> None:
        self.wire_value = wire_value
        self.streaming_data_type = streaming_data_type
        self.uses_shared_memory = uses_shared_memory

    @classmethod
    def from_payload(cls, payload: str) -> FijiPayloadKind | None:
        wire_value = str(payload)
        for kind in cls:
            if kind.wire_value == wire_value:
                return kind
        return None
FijiWireScalar: TypeAlias = str | int | float | bool | None
FijiWireValue: TypeAlias = FijiWireScalar | np.ndarray | np.dtype | tuple | list | dict
@dataclass(frozen=True)
class FijiSharedMemorySpec:
    """Shared-memory image payload fields required before local copying."""

    name: str
    shape: tuple[int, ...]
    dtype: np.dtype
class ImageIdMixin:
    """Own the image_id declarations."""

    @property
    def image_id(self) -> str | None:
        return None if self.transfer is None else self.transfer.image_id
@dataclass(frozen=True)
class FijiImagePayload(ImageIdMixin):
    """Typed image payload used inside Fiji hyperstack construction."""

    data: np.ndarray
    metadata: Mapping[str, ComponentValue]
    transfer: ImageTransferIdentity | None = None
@dataclass(frozen=True)
class FijiWireItem(ImageIdMixin, WindowProjectionPayloadProvider):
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
        return FijiSharedMemorySpec(
            name=str(self.payload["shm_name"]),
            shape=tuple(self.payload["shape"]),
            dtype=np.dtype(self.payload["dtype"]),
        )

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
class FijiDisplayItemContext(ViewerDisplayBatchContext[FijiDisplaySettings]):
    """Shared Fiji display context for item batches and deferred processing."""
@dataclass(frozen=True)
class FijiBatchProcessingContext(FijiDisplayItemContext):
    """Semantic context carried through PolyStore's debounced batch engine."""

    images_dir: str | None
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
def parse_fiji_batch_wire_message(
    payload: Mapping[str, FijiWireValue],
) -> FijiBatchMessage:
    """Validate and normalize one raw Fiji batch message."""
    fields = ViewerBatchPayloadFields(payload, "Fiji batch message")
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
class FijiBatchMessage(FijiDisplayItemContext):
    """Validated Fiji stream batch payload."""

    items: list[FijiWireItem]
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


FijiDimensionComponents: TypeAlias = list[str]

FijiDimensionValues: TypeAlias = list[tuple]

FijiCoordinateKey: TypeAlias = tuple[tuple, tuple, tuple]

FijiFixedLabels: TypeAlias = tuple[tuple[str, ComponentValue], ...]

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
        items: Sequence[FijiWireItem | FijiImagePayload],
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

    @classmethod
    def collect(
        cls,
        components: tuple[
            FijiDimensionComponents, FijiDimensionComponents, FijiDimensionComponents
        ],
        items: Sequence[FijiWireItem | FijiImagePayload],
    ) -> FijiHyperstackCoordinates:
        c_components, z_components, t_components = components
        return cls(
            c=FijiDimensionAxis.collect(name="c", components=c_components, items=items),
            z=FijiDimensionAxis.collect(name="z", components=z_components, items=items),
            t=FijiDimensionAxis.collect(name="t", components=t_components, items=items),
        )

    def components(
        self,
    ) -> tuple[
        FijiDimensionComponents, FijiDimensionComponents, FijiDimensionComponents
    ]:
        return (self.c.components, self.z.components, self.t.components)

    def axes(self) -> tuple[FijiDimensionAxis, FijiDimensionAxis, FijiDimensionAxis]:
        """The hyperstack dimensions in ImageJ's C, Z, T order."""

        return (self.c, self.z, self.t)

    def merge_storage(
        self,
        stored: tuple[FijiDimensionValues, FijiDimensionValues, FijiDimensionValues],
    ) -> FijiHyperstackCoordinates:
        c_vals, z_vals, t_vals = stored
        return FijiHyperstackCoordinates(
            c=self.c.merge_values(c_vals),
            z=self.z.merge_values(z_vals),
            t=self.t.merge_values(t_vals),
        )

    def storage(
        self,
    ) -> tuple[FijiDimensionValues, FijiDimensionValues, FijiDimensionValues]:
        return (self.c.values, self.z.values, self.t.values)

    def dimensions(self) -> tuple[int, int, int]:
        return tuple(len(axis.values) for axis in self.axes())

    def requires_hyperstack_conversion(self) -> bool:
        """Whether any C/Z/T axis spans more than one plane."""
        return any(size > 1 for size in self.dimensions())

    def single_channel_title_suffix(
        self,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> str:
        """Return the ``[channel]`` window-title suffix for single-channel stacks."""
        if not component_names_metadata or len(self.c.values) != 1:
            return ""
        if not self.c.components:
            return ""
        channel_name = component_names_metadata.display_name(
            self.c.components[0],
            self.c.values[0][0],
        )
        return f" [{channel_name}]" if channel_name is not None else ""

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


logger = logging.getLogger(__name__)

def expand_fiji_payload_items(
    items: Sequence[FijiWireItem],
    *,
    declared_axes: DeclaredAxes,
) -> list[FijiWireItem]:
    """Project one ordered payload-local plane axis into scalar Fiji items."""
    return [
        projected
        for item in items
        for projected in _expand_fiji_payload_item(item, declared_axes=declared_axes)
    ]

def _expand_fiji_payload_item(
    item: FijiWireItem,
    *,
    declared_axes: DeclaredAxes,
) -> tuple[FijiWireItem, ...]:
    raw_domain = item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
    if raw_domain is None:
        return (item,)
    if not isinstance(raw_domain, Mapping):
        raise TypeError("Fiji item plane_component_values field must be a mapping.")
    domain = ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
        raw_domain,
        declared_axes=declared_axes,
        context="Fiji image plane component values",
    )
    if not domain.entries:
        return (item,)
    if len(domain.entries) != 1:
        raise ValueError(
            "Fiji payload-local plane projection requires exactly one "
            "component declaration."
        )
    raw_axis = item.payload.get(ViewerWireField.PLANE_AXIS.value)
    if raw_axis is None:
        raise ValueError(
            "Fiji payload-local plane component declaration requires plane_axis."
        )
    try:
        RuntimePlaneAxis.named(raw_axis)
    except (TypeError, ValueError) as error:
        raise ValueError(
            f"Unsupported Fiji payload-local plane axis {raw_axis!r}."
        ) from error
    entry = domain.entries[0]
    if not entry.values:
        raise ValueError(
            "Fiji payload-local plane projection requires at least one "
            f"coordinate for component {entry.component!r}."
        )
    if entry.component in item.metadata:
        normalized = declared_axes.normalize_value(entry.component, item.metadata[entry.component])
        if len(entry.values) != 1 or normalized != entry.values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {entry.component!r}."
            )

    if ViewerWireField.DATA.value not in item.payload:
        if len(entry.values) != 1:
            raise ValueError(
                "Fiji cannot project a multi-plane component declaration "
                "without an image payload."
            )
        return (
            FijiWireItem(
                _projected_fiji_payload(item, component=entry.component, value=entry.values[0])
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
    result: list[FijiWireItem] = []
    for index, value in enumerate(entry.values):
        payload = _projected_fiji_payload(item, component=entry.component, value=value)
        payload[ViewerWireField.DATA.value] = data[index]
        result.append(FijiWireItem(payload))
    return tuple(result)

def _projected_fiji_payload(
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

def copy_fiji_shared_memory_items(
    items: Sequence[FijiWireItem],
    send_error_ack: Callable[[ImageTransferIdentity | None, str], None],
) -> list[FijiWireItem]:
    """Copy shared-memory Fiji image payloads into local process memory."""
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
            send_error_ack(item.transfer, str(error))
    return copied_items


logger = logging.getLogger(__name__)

@dataclass(frozen=True)
class FijiWindowProcessingRequest(FijiDisplayItemContext):
    """Inputs for processing one Fiji window projection."""

    window_key: str
    projection: FijiWindowItemProjection

    @property
    def items(self) -> list[FijiWireItem]:
        return self.projection.windows[self.window_key]

    @property
    def coordinate_components(
        self,
    ) -> tuple[
        FijiDimensionComponents, FijiDimensionComponents, FijiDimensionComponents
    ]:
        return self.projection.coordinate_components

    @property
    def fixed_labels(self) -> FijiFixedLabels:
        return self.projection.fixed_window_labels[self.window_key]

@dataclass(frozen=True)
class FijiWindowItemProjection(GroupedWindowItems[FijiWireItem]):
    """Fiji-owned bridge from component layout to windowed item processing."""

    coordinate_components: tuple[
        FijiDimensionComponents, FijiDimensionComponents, FijiDimensionComponents
    ]
    component_value_counts: tuple[tuple[str, int], ...]

    @classmethod
    def from_items(
        cls,
        items: Sequence[FijiWireItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> FijiWindowItemProjection:
        projected_items = expand_fiji_payload_items(
            items,
            declared_axes=component_axis_semantics.layout.declared_axes,
        )
        layout = component_axis_semantics.layout
        projection = layout.group_window_payload_providers(
            projected_items,
            window_slot=FijiSlots.Window,
        )
        return cls(
            window_components=projection.window_components,
            coordinate_components=(
                layout.components_in(FijiSlots.HyperstackChannel),
                layout.components_in(FijiSlots.HyperstackSlice),
                layout.components_in(FijiSlots.HyperstackFrame),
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
        c_components, z_components, t_components = self.coordinate_components
        logger.info("  CHANNEL: %s", c_components)
        logger.info("  SLICE: %s", z_components)
        logger.info("  FRAME: %s", t_components)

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
        self.dimension_storage: (
            tuple[FijiDimensionValues, FijiDimensionValues, FijiDimensionValues] | None
        ) = None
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

    def group_id(self, owner: FijiWindowRegistry) -> int:
        """Return or allocate this window's ROI group identifier."""
        if self.roi_group_id is None:
            self.roi_group_id = owner.allocate_group_id()
        return self.roi_group_id

    def store_dimensions(self, coordinates: FijiHyperstackCoordinates) -> None:
        self.dimension_storage = coordinates.storage()

    def store_fixed_labels(
        self,
        fixed_labels: Sequence[tuple[str, ComponentValue]],
    ) -> None:
        self.fixed_labels = tuple(fixed_labels)

    def image_list(self) -> list[FijiImagePayload]:
        return list(self.images)

    def replace_images(self, images: Sequence[FijiImagePayload]) -> None:
        self.images = list(images)

    def store_hyperstack(
        self,
        image_plus,
        images: Sequence[FijiImagePayload],
    ) -> None:
        if self.image_plus is not None and self.image_plus is not image_plus:
            self.close_hyperstack()
        self.image_plus = image_plus
        self.images = list(images)

    def resolve_coordinates(
        self,
        current_coordinates: FijiHyperstackCoordinates,
        log: logging.Logger,
    ) -> FijiHyperstackCoordinates:
        stored = self.dimension_storage
        if stored is None:
            log.info(
                "🔬 FIJI SERVER: First batch for window '%s': %dC x %dZ x %dT",
                self.window_key,
                len(current_coordinates.c.values),
                len(current_coordinates.z.values),
                len(current_coordinates.t.values),
            )
            return current_coordinates
        coordinates = current_coordinates.merge_storage(stored)
        expanded = (
            len(coordinates.c.values) > len(stored.c)
            or len(coordinates.z.values) > len(stored.z)
            or len(coordinates.t.values) > len(stored.t)
        )
        if expanded:
            log.info(
                "🔬 FIJI SERVER: Expanded dimensions for window '%s': %d→%dC, %d→%dZ, %d→%dT",
                self.window_key,
                len(stored.c),
                len(coordinates.c.values),
                len(stored.z),
                len(coordinates.z.values),
                len(stored.t),
                len(coordinates.t.values),
            )
        else:
            log.info(
                "🔬 FIJI SERVER: Reusing stored dimension values for window '%s'",
                self.window_key,
            )
        return coordinates

class FijiWindowRegistry:
    """Own Fiji window state and keep window-scoped identities consistent."""

    def __init__(self) -> None:
        self._states: dict[str, FijiWindowState] = {}
        self._next_group_id = 1

    def state(self, window_key: str) -> FijiWindowState:
        if window_key not in self._states:
            self._states[window_key] = FijiWindowState(window_key)
        return self._states[window_key]

    def open_hyperstack(self, window_key: str):
        state = self._states.get(window_key)
        if state is None or not state.has_hyperstack():
            return None
        if state.is_visible():
            return state.image_plus
        self.remove(window_key, close_hyperstack=False)
        return None

    def fixed_labels(self, window_key: str) -> FijiFixedLabels:
        state = self._states.get(window_key)
        return () if state is None else state.fixed_labels

    def remove(self, window_key: str, *, close_hyperstack: bool = True) -> None:
        state = self._states.pop(window_key, None)
        if state is not None and close_hyperstack:
            state.close_hyperstack()

    def allocate_group_id(self) -> int:
        group_id = self._next_group_id
        self._next_group_id += 1
        return group_id

    def count_with_dimensions(self) -> int:
        return sum(state.for_state_count_with_dimensions() for state in self._states.values())

    def clear_dimensions_and_labels(self) -> None:
        for state in self._states.values():
            state.dimension_storage = None
            state.fixed_labels = ()


logger = logging.getLogger(__name__)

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

    def complete_work_unit(self, route: str) -> None:
        """Record one bounded native Fiji work unit."""
        with self._lock:
            self._require_active(route)
            self._active_route_work_unit_count += 1

    def complete_route(self, route: str) -> None:
        """Release one successfully rendered debounce aggregate."""
        with self._lock:
            self._require_active(route)
            self._active_update = False
            self._completed_update_count += self._active_item_count
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0

    def fail_route(self, route: str, error: Exception) -> None:
        """Retain a terminal native-rendering failure for settle callers."""
        with self._lock:
            self._require_active(route)
            self._active_update = False
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0
            self._failure_message = str(error)

    def _require_active(self, route: str) -> None:
        if not self._active_update or self._active_route != route:
            raise RuntimeError(
                f"Cannot advance Fiji settlement route {route!r}; active route "
                f"is {self._active_route!r}."
            )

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

def _invoke_fiji_on_edt(action: Callable[[], None]) -> None:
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

def get_fiji_roi_manager():
    """Create or retrieve the ImageJ ROI manager on the correct thread."""
    import scyjava as sj

    RoiManager = sj.jimport("ij.plugin.frame.RoiManager")
    roi_manager = RoiManager.getInstance()
    if roi_manager is not None:
        return roi_manager

    roi_manager_holder = [None]
    _invoke_fiji_on_edt(lambda: roi_manager_holder.__setitem__(0, RoiManager()))
    return roi_manager_holder[0]

def add_fiji_rois(roi_manager, java_rois: Sequence[object]) -> None:
    """Apply one bounded ROI-manager mutation on Swing's event thread."""

    def add_work_unit() -> None:
        for java_roi in java_rois:
            roi_manager.addRoi(java_roi)

    _invoke_fiji_on_edt(add_work_unit)

def show_fiji_roi_manager(roi_manager) -> None:
    """Show the ROI manager on Swing's event thread."""
    _invoke_fiji_on_edt(lambda: roi_manager.setVisible(True))


logger = logging.getLogger(__name__)

def _build_dimension_text_roi(sj, label_text: str):
    """Build the styled ImageJ TextRoi used for top-left dimension labels."""
    TextRoi = sj.jimport("ij.gui.TextRoi")
    Font = sj.jimport("java.awt.Font")
    Color = sj.jimport("java.awt.Color")

    text_roi = TextRoi(10, 20, label_text)
    text_roi.setFont(Font("SansSerif", Font.BOLD, 16))
    text_roi.setFillColor(Color.WHITE)
    text_roi.setStrokeColor(Color.BLACK)
    text_roi.setStrokeWidth(2.0)
    return text_roi

class FijiDimensionOverlayController:
    """Applies display ranges/LUTs, channel labels, and live dimension overlays to ImagePlus windows."""

    def __init__(
        self,
        *,
        windows: FijiWindowRegistry,
        hyperstack_lock: AbstractContextManager[object],
        ij_gateway: Callable[[], object | None],
    ) -> None:
        self._windows = windows
        self._hyperstack_lock = hyperstack_lock
        self._ij_gateway = ij_gateway

    def apply_display_settings(
        self,
        imp,
        window_key: str,
        lut_name: str,
        auto_contrast: bool,
        nChannels: int,
        preserved_ranges: FijiDisplayRanges | None = None,
        skip_auto_contrast: bool = False,
    ) -> None:
        """Apply LUT and display settings to ImagePlus."""
        if preserved_ranges:
            for c in range(1, min(nChannels, len(preserved_ranges)) + 1):
                min_val, max_val = preserved_ranges[c - 1]
                imp.setC(c)
                imp.setDisplayRange(min_val, max_val)
            return

        ij = self._ij_gateway()
        if ij is None:
            return
        if lut_name not in ("Grays", "grays") and nChannels == 1:
            try:
                ij.IJ.run(imp, lut_name, "")
            except Exception as e:
                logger.warning(
                    f"🔬 FIJI SERVER: Failed to apply LUT {lut_name}: {e}"
                )

        if auto_contrast and not skip_auto_contrast:
            try:
                ij.IJ.run(imp, "Enhance Contrast", "saturated=0.35")
                logger.info(
                    f"🔬 FIJI SERVER: ✅ Applied auto-contrast to '{window_key}' "
                    f"(nChannels={nChannels})"
                )
            except Exception as e:
                logger.warning(
                    f"🔬 FIJI SERVER: Failed to apply auto-contrast: {e}"
                )

    def set_dimension_labels(
        self,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Set ImageJ channel label properties from component metadata."""
        try:
            logger.info(
                f"🏷️  FIJI SERVER: _set_dimension_labels called with {len(coordinates.c.values)} channels"
            )
            logger.info(
                f"🏷️  FIJI SERVER: channel axis components = {coordinates.c.components}"
            )
            logger.info(
                f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
            )

            if coordinates.c.components and coordinates.c.values:
                logger.info(
                    f"🏷️  FIJI SERVER: Setting labels for {len(coordinates.c.values)} channels"
                )
                for idx, channel_tuple in enumerate(
                    coordinates.c.values, start=1
                ):
                    label = coordinates.c.label_for_value(
                        channel_tuple,
                        component_names_metadata,
                        fallback_label=f"{coordinates.c.name.upper()}{idx}",
                    )
                    imp.setProperty(f"Label{idx}", label)
                    logger.info(
                        f"🏷️  FIJI SERVER: Set channel {idx} label: '{label}' (property key: 'Label{idx}')"
                    )
                    verified_label = imp.getProperty(f"Label{idx}")
                    logger.info(
                        f"🏷️  FIJI SERVER: Verified channel {idx} label: '{verified_label}'"
                    )
        except Exception as e:
            logger.warning(f"Failed to set dimension labels: {e}", exc_info=True)

    def _apply_dimension_label_overlay(
        self,
        sj,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
        *,
        reuse_existing: bool,
        repaint: bool,
    ) -> bool:
        label_text = coordinates.label_text_for_position(
            imp=imp,
            component_names_metadata=component_names_metadata,
            fixed_labels=self._windows.fixed_labels(window_key),
        )
        if label_text is None:
            return False
        Overlay = sj.jimport("ij.gui.Overlay")
        text_roi = _build_dimension_text_roi(sj, label_text)
        overlay = imp.getOverlay() if reuse_existing else None
        if overlay is None:
            overlay = Overlay()
        else:
            overlay.clear()
        overlay.add(text_roi)
        imp.setOverlay(overlay)
        if repaint:
            canvas = imp.getCanvas()
            if canvas is not None:
                canvas.repaint()
        return True

    def create_dimension_label_overlay(
        self,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Create an on-screen text overlay showing current dimension labels."""
        import scyjava as sj

        try:
            if not self._apply_dimension_label_overlay(
                sj,
                window_key,
                imp,
                coordinates,
                component_names_metadata,
                reuse_existing=True,
                repaint=False,
            ):
                logger.info(
                    "🏷️  FIJI SERVER: No dimensions to label (no channels/slices/frames)"
                )
                return
            self._add_dimension_change_listener(
                window_key,
                imp,
                coordinates,
                component_names_metadata,
            )
        except Exception as e:
            logger.error(
                f"🏷️  FIJI SERVER: Failed to create dimension label overlay: {e}",
                exc_info=True,
            )

    def _add_dimension_change_listener(
        self,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> None:
        """Attach scrollbar and window-close listeners to keep overlays and registry in sync."""
        import jpype
        import scyjava as sj

        try:
            def update_overlay():
                try:
                    self._apply_dimension_label_overlay(
                        sj,
                        window_key,
                        imp,
                        coordinates,
                        component_names_metadata,
                        reuse_existing=False,
                        repaint=True,
                    )
                except Exception as e:
                    logger.error(
                        f"🔄 FIJI SERVER: Error updating overlay: {e}", exc_info=True
                    )

            window = imp.getWindow()
            if window is None:
                logger.warning("🏷️  FIJI SERVER: No window found, cannot add listeners")
                return

            try:
                @jpype.JImplements("java.awt.event.AdjustmentListener")
                class DimensionScrollbarListener:
                    @jpype.JOverride
                    def adjustmentValueChanged(self, event):
                        update_overlay()

                listener = DimensionScrollbarListener()
                added = []

                logger.info(
                    f"🏷️  FIJI SERVER: Window type: {type(window).__name__}"
                )
                logger.info(
                    f"🏷️  FIJI SERVER: Hyperstack: {imp.getNChannels()}C x {imp.getNSlices()}Z x {imp.getNFrames()}T"
                )

                try:
                    ScrollbarWithLabel = sj.jimport("ij.gui.ScrollbarWithLabel")
                    components = window.getComponents()
                    logger.info(
                        f"🏷️  FIJI SERVER: Window has {len(components)} components"
                    )

                    scrollbar_count = 0
                    for i, comp in enumerate(components):
                        comp_type = type(comp).__name__
                        logger.info(
                            f"🏷️  FIJI SERVER:   Component {i}: {comp_type}"
                        )
                        if isinstance(comp, ScrollbarWithLabel):
                            try:
                                comp.addAdjustmentListener(listener)
                                scrollbar_count += 1
                                added.append(f"scrollbar_{i}")
                                logger.info(
                                    f"🏷️  FIJI SERVER:     Added listener to scrollbar {i}"
                                )
                            except Exception as e:
                                logger.warning(
                                    f"🏷️  FIJI SERVER:     Could not attach listener: {e}"
                                )

                    logger.info(
                        f"🏷️  FIJI SERVER: Attached listeners to {scrollbar_count} scrollbars"
                    )
                except Exception as e:
                    logger.warning(
                        f"🏷️  FIJI SERVER: Could not enumerate components: {e}"
                    )

                if added:
                    logger.info(
                        f"🏷️  FIJI SERVER: Added scrollbar listeners for: {', '.join(added)}"
                    )
                else:
                    logger.warning(
                        "🏷️  FIJI SERVER: No scrollbars found to attach listener (not a hyperstack?)"
                    )

                captured_window_key = window_key
                captured_windows = self._windows
                captured_lock = self._hyperstack_lock

                @jpype.JImplements("java.awt.event.WindowListener")
                class WindowCloseListener:
                    @jpype.JOverride
                    def windowClosing(self, event):
                        with captured_lock:
                            captured_windows.remove(
                                captured_window_key,
                                close_hyperstack=False,
                            )
                            logger.info(
                                f"🔬 FIJI SERVER: Cleaned up hyperstack '{captured_window_key}' after window close"
                            )

                    @jpype.JOverride
                    def windowClosed(self, event):
                        pass

                    @jpype.JOverride
                    def windowOpened(self, event):
                        pass

                    @jpype.JOverride
                    def windowIconified(self, event):
                        pass

                    @jpype.JOverride
                    def windowDeiconified(self, event):
                        pass

                    @jpype.JOverride
                    def windowActivated(self, event):
                        pass

                    @jpype.JOverride
                    def windowDeactivated(self, event):
                        pass

                window.addWindowListener(WindowCloseListener())
                logger.info(
                    f"🏷️  FIJI SERVER: Added window close listener for '{window_key}'"
                )
            except Exception as e:
                logger.warning(
                    f"Could not add scrollbar listeners: {e}", exc_info=True
                )
        except Exception as e:
            logger.error(
                f"🏷️  FIJI SERVER: Failed to add dimension change listener: {e}",
                exc_info=True,
            )


logger = logging.getLogger(__name__)

_ACK_ERROR = ViewerProtocolStatus.ERROR.value

@dataclass(frozen=True)
class FijiPayloadHandlerRequest(FijiDisplayItemContext):
    """Typed execution request for one Fiji payload handler."""

    server: object
    window_key: str
    items: list[FijiWireItem]
    coordinates: FijiHyperstackCoordinates
    work_unit_completed: Callable[[], None] | None

    def notify_work_unit_completed(self) -> None:
        """Invoke the optional completion callback for one streamed work unit."""
        if self.work_unit_completed is not None:
            self.work_unit_completed()

class FijiPayloadHandler(
    ViewerStreamingDataTypeHandler[FijiPayloadHandlerRequest],
    metaclass=ViewerStreamingDataTypeHandlerMeta,
):
    """Executable handler for one Fiji streaming payload kind."""

@dataclass(slots=True)
class FijiBatchDispatcher:
    """Own Fiji batch ingestion, debouncing, and window dispatch."""

    server: object
    engine: DebouncedBatchEngine = field(init=False)
    settlement: FijiBatchSettlementState = field(
        default_factory=FijiBatchSettlementState
    )
    processing_lock: threading.Lock = field(default_factory=threading.Lock)
    hyperstack_lock: threading.Lock = field(default_factory=threading.Lock)

    def __post_init__(self) -> None:
        self.engine = DebouncedBatchEngine(
            process_fn=self.process_items_with_context,
            debounce_delay_ms=self.server.DEBOUNCE_DELAY_MS,
            max_debounce_wait_ms=self.server.MAX_DEBOUNCE_WAIT_MS,
        )

    def _send_error_ack(
        self,
        transfer: ImageTransferIdentity | None,
        error: str,
    ) -> None:
        self.server.send_ack(transfer, status=_ACK_ERROR, error=error)

    def flush(self) -> None:
        """Force immediate processing of the pending batch."""
        self.engine.flush()

    def process_items_with_context(
        self,
        items: list[FijiWireItem],
        context: Mapping[str, FijiBatchProcessingContext],
    ) -> None:
        """Batch-engine callback that unpacks context into arguments."""
        if not items:
            return
        logger.info(f"🔄 FIJI SERVER: Processing debounced batch of {len(items)} items")
        with self.processing_lock:
            active_route = self.settlement.begin_pending_update(len(items))
            try:
                batch_context = context.get("batch_context")
                if not isinstance(batch_context, FijiBatchProcessingContext):
                    raise TypeError(
                        "Fiji debounced batch context missing "
                        "FijiBatchProcessingContext."
                    )
                self._process_item_batch(items, batch_context, active_route)
            except Exception as error:
                self.settlement.fail_route(active_route, error)
                raise
            self.settlement.complete_route(active_route)

    def _process_item_batch(
        self,
        items: list[FijiWireItem],
        batch_context: FijiBatchProcessingContext,
        settlement_route: str | None = None,
    ) -> None:
        """Project a copied batch into Fiji window groups and dispatch handlers."""
        if not items:
            return
        projection = FijiWindowItemProjection.from_items(items, batch_context)
        projection.log_summary()
        work_unit_completed = (
            None
            if settlement_route is None
            else lambda: self.settlement.complete_work_unit(settlement_route)
        )
        for window_key in projection.windows:
            self.process_window_group(
                FijiWindowProcessingRequest(
                    window_key=window_key,
                    viewer_display_config=batch_context.viewer_display_config,
                    projection=projection,
                    store=batch_context.store,
                    declared_axes=batch_context.declared_axes,
                    entries=batch_context.entries,
                    layout=batch_context.layout,
                ),
                work_unit_completed=work_unit_completed,
            )

    def process_image_message(self, message: bytes) -> dict:
        """Parse, copy, and queue one incoming Fiji batch message."""

        try:
            data = json.loads(message.decode("utf-8"))
            batch_message = parse_fiji_batch_wire_message(data)

            logger.info(
                "📨 FIJI SERVER: Received batch message with %d items",
                len(batch_message.items),
            )

            if not batch_message.items:
                return {
                    "status": ViewerProtocolStatus.SUCCESS.value,
                    "message": "Empty batch",
                }

            copied_items = copy_fiji_shared_memory_items(
                batch_message.items,
                self._send_error_ack,
            )
            self.settlement.queue_items(len(copied_items))
            self.engine.enqueue(
                items=copied_items,
                context={"batch_context": batch_message.processing_context()},
            )

            return {
                "status": ViewerProtocolStatus.SUCCESS.value,
                "message": "Data copied, queued for processing",
            }

        except (json.JSONDecodeError, UnicodeDecodeError, LookupError, OSError, RuntimeError, TypeError, ValueError) as e:
            logger.error(
                f"📨 FIJI SERVER: Error processing message: {e}", exc_info=True
            )
            return {"status": "error", "message": str(e)}

    def process_window_group(
        self,
        request: FijiWindowProcessingRequest,
        *,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Process all items for one Fiji window group."""
        with self.hyperstack_lock:
            self.process_window_group_locked(
                request,
                work_unit_completed=work_unit_completed,
            )

    def process_window_group_locked(
        self,
        request: FijiWindowProcessingRequest,
        *,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Process a Fiji window group while the hyperstack lock is held."""
        window = self.server.windows.state(request.window_key)
        coordinates = window.resolve_coordinates(
            FijiHyperstackCoordinates.collect(
                request.coordinate_components, request.items
            ),
            logger,
        )

        window.store_fixed_labels(request.fixed_labels)
        window.store_dimensions(coordinates)

        groups: dict[object, list[FijiWireItem]] = {
            data_type: []
            for data_type in FijiPayloadHandler.registered_data_types()
        }
        for item in request.items:
            payload_kind = item.payload_kind
            if payload_kind is None:
                logger.warning(
                    "🔬 FIJI SERVER: Unknown data type string: %s",
                    item.payload_kind_text,
                )
                continue
            bucket = groups.get(payload_kind.streaming_data_type)
            if bucket is None:
                raise ValueError(
                    f"No Fiji handler bucket for payload kind {payload_kind!r}."
                )
            bucket.append(item)
        for data_type in FijiPayloadHandler.registered_data_types():
            group_items = groups[data_type]
            if not group_items:
                continue
            FijiPayloadHandler.for_data_type(data_type).handle(
                FijiPayloadHandlerRequest(
                    server=self.server,
                    window_key=request.window_key,
                    items=group_items,
                    viewer_display_config=request.viewer_display_config,
                    coordinates=coordinates,
                    store=request.store,
                    declared_axes=request.declared_axes,
                    entries=request.entries,
                    layout=request.layout,
                    work_unit_completed=work_unit_completed,
                )
            )


def extract_2d_plane(np_data: np.ndarray) -> np.ndarray:
    """Extract a 2D plane from a 2D or 3D Fiji image array."""
    if np_data.ndim == 3:
        return np_data[np_data.shape[0] // 2]
    return np_data

def pad_plane_to_shape(
    np_data: np.ndarray,
    target_height: int,
    target_width: int,
) -> np.ndarray:
    """Zero-pad a 2D Fiji plane to the target spatial shape."""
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

def fiji_target_spatial_shape(images: Sequence[FijiImagePayload]) -> tuple[int, int]:
    """Compute the maximum (height, width) across Fiji image payloads."""
    max_height = 0
    max_width = 0
    for image in images:
        height, width = extract_2d_plane(image.data).shape[-2:]
        max_height = max(max_height, height)
        max_width = max(max_width, width)
    return max_height, max_width

@dataclass(frozen=True)
class FijiImageStackBuilder:
    """Create an ImageJ ImageStack from typed Fiji image planes."""

    PLANES_PER_WORK_UNIT: ClassVar[int] = 32

    image_planes: dict[FijiCoordinateKey, np.ndarray]
    coordinates: FijiHyperstackCoordinates
    height: int = field(kw_only=True)
    width: int = field(kw_only=True)

    @classmethod
    def from_images(
        cls,
        images,
        *,
        coordinates: FijiHyperstackCoordinates,
        width: int,
        height: int,
    ) -> FijiImageStackBuilder:
        """Build a stack builder directly from raw image items and hyperstack coordinates."""
        return cls(
            image_planes={
                coordinates.key(item.metadata): item.data for item in images
            },
            coordinates=coordinates,
            width=width,
            height=height,
        )

    def _slice_label(self, key: FijiCoordinateKey) -> str:
        label_parts = [
            f"{axis.name.upper()}{'_'.join(str(value) for value in axis_key)}"
            for axis_key, axis in zip(key, self.coordinates.axes(), strict=True)
            if axis.components
        ]
        return "_".join(label_parts) if label_parts else "slice"

    def build(
        self,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        import scyjava as sj

        ImageStack = sj.jimport("ij.ImageStack")
        stack = ImageStack(self.width, self.height)
        pending_plane_count = 0

        for t_key in self.coordinates.t.values:
            for z_key in self.coordinates.z.values:
                for c_key in self.coordinates.c.values:
                    key = (c_key, z_key, t_key)
                    if key in self.image_planes:
                        processor = self._processor_for_key(key)
                        stack.addSlice(self._slice_label(key), processor)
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
        plane = extract_2d_plane(self.image_planes[key])
        plane = pad_plane_to_shape(plane, self.height, self.width)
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

def fiji_image_intensity_range(
    images: Sequence[FijiImagePayload],
) -> tuple[float, float]:
    """Compute global (min, max) display range across typed Fiji image payloads."""
    minimum = float("inf")
    maximum = float("-inf")
    for image in images:
        plane = extract_2d_plane(image.data)
        minimum = min(minimum, float(np.min(plane)))
        maximum = max(maximum, float(np.max(plane)))
    return minimum, maximum

logger = logging.getLogger(__name__)

_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value

def build_single_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    window_key: str,
    images: list[FijiImagePayload],
    display_config: FijiDisplaySettings,
    coordinates: FijiHyperstackCoordinates,
    component_names_metadata: ViewerComponentNameMetadata | None = None,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Build or incrementally update one ImageJ hyperstack from streamed images."""
    existing_imp = server.windows.open_hyperstack(window_key)
    if existing_imp is not None:
        logger.info(
            f"🔬 FIJI SERVER: ⚡ BATCH UPDATE: Adding {len(images)} new images to existing hyperstack '{window_key}'"
        )
        _add_slices_to_existing_hyperstack(
            server,
            overlays,
            existing_imp,
            images,
            window_key,
            coordinates,
            display_config,
            component_names_metadata or ViewerComponentNameMetadata.empty(),
            work_unit_completed=work_unit_completed,
        )
        return

    logger.info(
        f"🔬 FIJI SERVER: ✨ NEW HYPERSTACK: Creating '{window_key}' with {len(images)} images"
    )
    _build_new_hyperstack(
        server,
        overlays,
        images,
        window_key,
        coordinates,
        display_config,
        is_new=True,
        component_names_metadata=component_names_metadata,
        work_unit_completed=work_unit_completed,
    )

def _add_slices_to_existing_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    existing_imp,
    new_images: list[FijiImagePayload],
    window_key: str,
    coordinates: FijiHyperstackCoordinates,
    display_config: FijiDisplaySettings,
    component_names_metadata: ViewerComponentNameMetadata,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Incrementally replace slices in an existing hyperstack or rebuild on dimension growth."""
    window = server.windows.state(window_key)
    existing_images = window.image_list()
    existing_lookup = {
        coordinates.key(item.metadata): item for item in existing_images
    }

    stack = existing_imp.getStack()
    stack_width = stack.getWidth()
    stack_height = stack.getHeight()
    old_nChannels = existing_imp.getNChannels()

    existing_coordinates = FijiHyperstackCoordinates.collect(
        coordinates.components(), existing_images
    )

    new_coords_added = []
    for item in new_images:
        coord = coordinates.key(item.metadata)
        if coord not in existing_lookup:
            new_coords_added.append(coord)
        existing_lookup[coord] = item

    dimensions_changed = any(
        not existing_coordinates.contains_axis_values(coord)
        for coord in new_coords_added
    )
    spatial_dimensions_changed = False
    if not dimensions_changed:
        for item in new_images:
            np_data = extract_2d_plane(item.data)
            height, width = np_data.shape[-2:]
            if height > stack_height or width > stack_width:
                spatial_dimensions_changed = True
                break

    if not dimensions_changed and not spatial_dimensions_changed:
        logger.info(
            f"🔬 FIJI SERVER: ⚡ INCREMENTAL: Replacing {len(new_images)} slices in '{window_key}' (no rebuild, no recalc)"
        )
        new_pixel_data = {}
        stack_builder = FijiImageStackBuilder.from_images(
            tuple(existing_lookup.values()),
            coordinates=coordinates,
            width=stack_width,
            height=stack_height,
        )
        for item in new_images:
            np_data = pad_plane_to_shape(
                extract_2d_plane(item.data),
                stack_height,
                stack_width,
            )
            coord = coordinates.key(item.metadata)
            new_pixel_data[coordinates.stack_index(coord)] = np_data

        pending_plane_count = 0
        for slice_idx, np_data in new_pixel_data.items():
            processor = stack_builder.processor_for_padded_plane(np_data)
            stack.setPixels(processor.getPixels(), slice_idx)
            pending_plane_count += 1
            if pending_plane_count == FijiImageStackBuilder.PLANES_PER_WORK_UNIT:
                if work_unit_completed is not None:
                    work_unit_completed()
                pending_plane_count = 0
        if pending_plane_count and work_unit_completed is not None:
            work_unit_completed()

        window.replace_images(list(existing_lookup.values()))
        existing_imp.updateAndRepaintWindow()
        logger.info(
            f"🔬 FIJI SERVER: ✅ Incremental update complete for '{window_key}'"
        )
        return

    all_images = list(existing_lookup.values())
    logger.info(
        f"🔬 FIJI SERVER: 🔄 REBUILDING: Merging {len(new_images)} new images into "
        f"'{window_key}' (total: {len(all_images)} images, existing had {len(existing_images)}, "
        f"spatial_changed={spatial_dimensions_changed}, coord_changed={dimensions_changed})"
    )

    display_ranges: FijiDisplayRanges = []
    if old_nChannels > 0:
        for c in range(1, old_nChannels + 1):
            try:
                existing_imp.setC(c)
                display_ranges.append(
                    (
                        existing_imp.getDisplayRangeMin(),
                        existing_imp.getDisplayRangeMax(),
                    )
                )
            except Exception as e:
                logger.warning(
                    f"Failed to get display range for channel {c}: {e}"
                )
                display_ranges.append((0, 255))

    existing_imp.close()
    _build_new_hyperstack(
        server,
        overlays,
        all_images,
        window_key,
        coordinates,
        display_config,
        is_new=False,
        preserved_display_ranges=display_ranges,
        component_names_metadata=component_names_metadata,
        work_unit_completed=work_unit_completed,
    )

def _convert_to_hyperstack(
    imp,
    coordinates: FijiHyperstackCoordinates,
    window_key: str,
):
    """Convert ImagePlus to HyperStack/CompositeImage with proper dimensions."""
    import scyjava as sj

    nChannels, nSlices, nFrames = coordinates.dimensions()
    imp.setDimensions(nChannels, nSlices, nFrames)

    if coordinates.requires_hyperstack_conversion():
        HyperStackConverter = sj.jimport("ij.plugin.HyperStackConverter")
        imp = HyperStackConverter.toHyperStack(
            imp, nChannels, nSlices, nFrames, "xyczt", "Composite"
        )
        imp.setTitle(window_key)

    if nChannels > 1:
        CompositeImage = sj.jimport("ij.CompositeImage")
        if not isinstance(imp, CompositeImage):
            comp = CompositeImage(imp, CompositeImage.COMPOSITE)
            comp.setTitle(window_key)
            imp = comp

    return imp

def _build_new_hyperstack(
    server: object,
    overlays: FijiDimensionOverlayController,
    all_images: list[FijiImagePayload],
    window_key: str,
    coordinates: FijiHyperstackCoordinates,
    display_config: FijiDisplaySettings,
    is_new: bool,
    preserved_display_ranges: FijiDisplayRanges | None = None,
    component_names_metadata: ViewerComponentNameMetadata | None = None,
    work_unit_completed: Callable[[], None] | None = None,
) -> None:
    """Build a new hyperstack from scratch."""
    import scyjava as sj

    nChannels, nSlices, nFrames = coordinates.dimensions()
    logger.info(
        f"🔬 FIJI SERVER: Building hyperstack '{window_key}': {nChannels}C x {nSlices}Z x {nFrames}T"
    )

    if not all_images:
        logger.error(f"🔬 FIJI SERVER: No images provided for '{window_key}'")
        return

    height, width = fiji_target_spatial_shape(all_images)
    logger.info(
        f"🔬 FIJI SERVER: Target stack shape for '{window_key}' is {height}x{width}"
    )

    logger.info(
        f"🔬 FIJI SERVER: Calculating global min/max from {len(all_images)} images"
    )
    min_intensity, max_intensity = fiji_image_intensity_range(all_images)
    logger.info(
        "🔬 FIJI SERVER: Global min/max: %s - %s",
        min_intensity,
        max_intensity,
    )

    stack = FijiImageStackBuilder.from_images(
        all_images,
        coordinates=coordinates,
        width=width,
        height=height,
    ).build(work_unit_completed=work_unit_completed)

    ImagePlus = sj.jimport("ij.ImagePlus")
    imp = ImagePlus(window_key, stack)
    imp.setDisplayRange(min_intensity, max_intensity)
    imp = _convert_to_hyperstack(imp, coordinates, window_key)

    logger.info(
        f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
    )

    resolved_metadata = (
        component_names_metadata or ViewerComponentNameMetadata.empty()
    )
    overlays.set_dimension_labels(imp, coordinates, resolved_metadata)

    title_suffix = coordinates.single_channel_title_suffix(resolved_metadata)
    if title_suffix:
        logger.info(
            f"🏷️  FIJI SERVER: Adding channel name to window title: {title_suffix}"
        )
        imp.setTitle(f"{window_key}{title_suffix}")

    server.windows.state(window_key).store_hyperstack(imp, all_images)
    imp.show()

    if is_new:
        display_auto_contrast = display_config.auto_contrast
        display_ranges = None
    else:
        display_auto_contrast = False
        display_ranges = preserved_display_ranges

    overlays.apply_display_settings(
        imp,
        window_key,
        display_config.lut,
        display_auto_contrast,
        nChannels,
        preserved_ranges=display_ranges,
        skip_auto_contrast=(not is_new) and (preserved_display_ranges is not None),
    )

    logger.info(
        f"🔬 FIJI SERVER: Displayed hyperstack '{window_key}' with {stack.getSize()} slices"
    )
    logger.info(
        f"🏷️  FIJI SERVER: Creating dimension label overlay for {window_key}"
    )
    overlays.create_dimension_label_overlay(
        window_key,
        imp,
        coordinates,
        resolved_metadata,
    )

    for image in all_images:
        server.send_ack(image.transfer, status=_ACK_SUCCESS)

logger = logging.getLogger(__name__)

class FijiViewerServer(ViewerServerPort, ApplicationViewerServerABC):
    """
    ZMQ server for Fiji viewer that receives images from clients.

    Inherits from ZMQServer ABC to get ping/pong, port management, etc.
    Uses REP socket to receive images from pipeline clients.
    Displays images via PyImageJ.
    """

    _server_type = FijiViewer.wire_value

    DEBOUNCE_DELAY_MS = 500
    MAX_DEBOUNCE_WAIT_MS = 2000

    def __init__(self, launch_config: FijiViewerServerLaunchConfig):
        """Initialize Fiji viewer server."""
        self.launch_config = launch_config
        super().__init__(
            launch_config.port,
            viewer_type=FijiViewer.wire_value,
            host=launch_config.process_launch.listen_host,
            log_file_path=launch_config.log_file_path,
            data_socket_type=zmq.REP,
            transport_mode=launch_config.transport_mode,
            config=launch_config.resolved_zmq_config,
        )
        self.application = OpenHCS.endpoint_application()
        self.ij = None
        self._shutdown_requested = False
        self.windows = FijiWindowRegistry()
        self.batch_processor = FijiBatchDispatcher(self)
        self._overlays = FijiDimensionOverlayController(
            windows=self.windows,
            hyperstack_lock=self.batch_processor.hyperstack_lock,
            ij_gateway=lambda: self.ij,
        )

    def _wait_for_swing_ui_ready(self, timeout: float = 5.0) -> bool:
        """Wait for Java Swing UI to be fully initialized."""
        import scyjava as sj

        start_time = time.time()
        while time.time() - start_time < timeout:
            try:
                UIManager = sj.jimport("javax.swing.UIManager")
                look_and_feel = UIManager.getLookAndFeel()
                if look_and_feel is not None:
                    ui_defaults = UIManager.getDefaults()
                    list_ui = ui_defaults.get("ListUI")
                    if list_ui is not None:
                        logger.info(
                            "🔬 FIJI SERVER: Java Swing UI is ready (UIDefaults populated)"
                        )
                        return True
                    logger.debug(
                        "🔬 FIJI SERVER: Waiting for UIDefaults to populate..."
                    )
            except Exception as e:
                logger.debug(f"🔬 FIJI SERVER: Waiting for Swing UI: {e}")
            time.sleep(0.1)

        logger.warning("🔬 FIJI SERVER: Timeout waiting for Swing UI initialization")
        return False

    def start(self):
        """Start server and initialize PyImageJ."""
        try:
            import imagej
            import scyjava as sj

            logger.info("🔬 FIJI SERVER: Initializing PyImageJ...")

            if not self.launch_config.display_enabled:
                self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                    imagej,
                    sj,
                    mode="headless",
                )
                logger.info("🔬 FIJI SERVER: PyImageJ initialized in headless mode")
            else:
                try:
                    self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                        imagej,
                        sj,
                        mode="interactive",
                    )
                    self.ij.ui().showUI()
                    logger.info(
                        "🔬 FIJI SERVER: PyImageJ initialized in interactive mode with UI shown"
                    )
                    if not self._wait_for_swing_ui_ready(timeout=5.0):
                        logger.warning(
                            "🔬 FIJI SERVER: Swing UI may not be fully initialized, proceeding anyway"
                        )
                except OSError as e:
                    if any(
                        str(arg) == "Cannot enable interactive mode" for arg in e.args
                    ):
                        logger.warning(
                            "🔬 FIJI SERVER: Interactive mode failed (likely macOS), using headless mode"
                        )
                        self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                            imagej,
                            sj,
                            mode="headless",
                        )
                        logger.info(
                            "🔬 FIJI SERVER: PyImageJ initialized in headless mode"
                        )
                    else:
                        raise
        except ImportError:
            raise ImportError(
                "PyImageJ not available. Install with: pip install 'openhcs[viz]'"
            )

        super().start()

    def stop(self) -> None:
        """Stop transport resources, then close the process-owned ImageJ JVM."""
        gateway = self.ij
        self.ij = None
        try:
            super().stop()
        finally:
            if gateway is not None:
                import scyjava as sj

                FIJI_IMAGEJ_RUNTIME.shutdown(gateway, sj)

    control_actions = FijiControlAction
    viewer_display_name = "Fiji"

    @property
    def process_launch(self) -> ViewerProcessLaunchConfig:
        return self.launch_config.process_launch

    def shut_down_after_reply(self) -> None:
        logger.info("🔬 FIJI SERVER: shutdown requested, closing after acknowledgement")
        self._shutdown_requested = True

    def clear_stream_state(self) -> None:
        logger.info(
            "🔬 FIJI SERVER: Clearing dimension values (had %d windows)",
            self.windows.count_with_dimensions(),
        )
        self.batch_processor.settlement.reset()
        self.windows.clear_dimensions_and_labels()

    def settle_progress(self) -> ViewerSettleProgress:
        return self.batch_processor.settlement.progress()

    def settle_failure_message(self) -> str | None:
        return self.batch_processor.settlement.failure_message()

    def handle_data_message(self, message: Mapping[str, FijiWireValue]):
        """Handle incoming image data - called by process_messages()."""

    def display_image(self, image_data, metadata: dict) -> None:
        """Display a single image payload (no-op; Fiji uses batch processing)."""
        return

    def _build_single_hyperstack(
        self,
        window_key: str,
        images: list[FijiImagePayload],
        display_config: FijiDisplaySettings,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Build or update one ImageJ hyperstack from streamed image payloads."""
        build_single_hyperstack(
            self,
            self._overlays,
            window_key,
            images,
            display_config,
            coordinates,
            component_names_metadata=component_names_metadata,
            work_unit_completed=work_unit_completed,
        )

    def request_shutdown(self):
        """Request graceful shutdown."""
        self._shutdown_requested = True
        self.stop()



logger = logging.getLogger(__name__)
_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value


@dataclass(frozen=True)
class FijiImagePayloadHandler(FijiPayloadHandler):
    """Build or update Fiji hyperstacks from image payloads."""

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.IMAGE

    def handle(self, request: FijiPayloadHandlerRequest) -> None:
        image_data_list: list[FijiImagePayload] = []
        for item in request.items:
            image_payload = item.image_payload()
            if image_payload is not None:
                image_data_list.append(image_payload)
            else:
                item.for_item_handle(image_data_list, request)

        if not image_data_list:
            return

        request.server._build_single_hyperstack(
            request.window_key,
            image_data_list,
            request.viewer_display_config,
            request.coordinates,
            request,
            work_unit_completed=request.work_unit_completed,
        )


@dataclass(frozen=True)
class FijiRoiPayloadHandler(FijiPayloadHandler):
    """Add ROI payloads to ImageJ's ROI manager in hyperstack coordinates."""

    ROIS_PER_WORK_UNIT: ClassVar[int] = 128

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.ROIS

    def handle(self, request: FijiPayloadHandlerRequest) -> None:

        import scyjava as sj

        roi_manager = get_fiji_roi_manager()
        group_id = request.server.windows.state(request.window_key).group_id(
            request.server.windows
        )
        total_rois_added = 0

        for roi_item in request.items:
            rois_encoded = roi_item.rois
            if not rois_encoded:
                request.server.send_ack(roi_item.transfer, status=_ACK_SUCCESS)
                continue

            metadata = roi_item.metadata
            file_path = roi_item.path

            logger.info(f"🔬 FIJI SERVER: ROI metadata: {metadata}")
            logger.info(f"🔬 FIJI SERVER: Channel axis: {request.coordinates.c}")
            logger.info(
                f"🔬 FIJI SERVER: Slice axis: {request.coordinates.z}"
            )
            logger.info(f"🔬 FIJI SERVER: Frame axis: {request.coordinates.t}")

            c_value, z_value, t_value = request.coordinates.imagej_position(metadata)

            logger.info(
                f"🔬 FIJI SERVER: ROI '{file_path}' position: C={c_value}, Z={z_value}, T={t_value}"
            )

            base_name = Path(file_path).stem

            for roi_offset in range(0, len(rois_encoded), self.ROIS_PER_WORK_UNIT):
                encoded_work_unit = rois_encoded[
                    roi_offset : roi_offset + self.ROIS_PER_WORK_UNIT
                ]
                java_rois = FijiROIConverter.transmission_to_java_rois(
                    list(encoded_work_unit),
                    sj,
                )
                for work_unit_index, java_roi in enumerate(java_rois):
                    roi_idx = roi_offset + work_unit_index
                    java_roi.setName(f"{base_name}_{roi_idx:04d}")
                    java_roi.setPosition(c_value, z_value, t_value)
                    java_roi.setGroup(group_id)
                    total_rois_added += 1
                add_fiji_rois(roi_manager, java_rois)
                request.notify_work_unit_completed()

            request.server.send_ack(roi_item.transfer, status=_ACK_SUCCESS)

        if not roi_manager.isVisible():
            show_fiji_roi_manager(roi_manager)

        logger.info(
            f"🔬 FIJI SERVER: Added {total_rois_added} ROIs to group {group_id} ('{request.window_key}') with shared coordinate space"
        )


def fiji_viewer_server_process(
    port: int,
    viewer_title: str,
    display_config: FijiDisplaySettings | None,
    log_file_path: str = None,
    display_enabled: bool = True,
    transport_mode: TransportMode = TransportMode.IPC,
    zmq_config: ZMQConfig | None = None,
    listen_host: str = "127.0.0.1",
):
    """
    Fiji viewer server process function.

    Runs in separate process to manage Fiji instance and handle incoming image data.

    Args:
        port: ZMQ port to listen on
        viewer_title: Title for the Fiji viewer window
        display_config: FijiDisplaySettings instance
        log_file_path: Path to log file (for client discovery via ping/pong)
        transport_mode: ZMQ transport mode (IPC or TCP)
        zmq_config: ZMQ configuration object (optional, uses default if None)
        listen_host: Explicit TCP bind interface; defaults to local-only
    """
    server = None
    try:
        import zmq

        server = FijiViewerServer(
            FijiViewerServerLaunchConfig(
                port=port,
                fiji_viewer_title=viewer_title,
                fiji_display_config=display_config,
                log_file_path=log_file_path,
                display_enabled=display_enabled,
                transport_mode=transport_mode,
                zmq_config=zmq_config,
                process_launch=ViewerProcessLaunchConfig(listen_host=listen_host),
            )
        )

        # Start the server (binds sockets, initializes PyImageJ)
        server.start()

        logger.info(
            "🔬 FIJI SERVER: Server started on port %s, control port %s",
            server.port,
            server.control_port,
        )
        logger.info("🔬 FIJI SERVER: Waiting for images...")

        # Message processing loop
        # REP socket requires sending reply after each receive (synchronous request/reply)
        while not server._shutdown_requested:
            # Process control messages (ping/pong handled by ABC)
            server.process_messages()

            # Process data messages (images) if ready
            if server._ready:
                # REP socket is synchronous - process one message at a time
                # Worker blocks until we send reply, ensuring no shared memory race conditions

                # CRITICAL: ZMQ REP sockets require strict recv->send->recv->send alternation
                # If recv() succeeds but send() doesn't happen, the socket enters an invalid
                # state and refuses all future recv() calls, causing the server to hang.

                # Step 1: Try to receive a message (non-blocking)
                try:
                    message = server.data_socket.recv(zmq.NOBLOCK)
                except zmq.Again:
                    # No messages available - this is normal
                    pass
                else:
                    # Step 2: We received a message, so we MUST send a response
                    try:
                        # Process the message and get acknowledgment
                        ack_response = server.batch_processor.process_image_message(
                            message
                        )
                    except Exception as e:
                        # ANY error during processing - send error response to maintain socket state
                        logger.error(
                            f"🔬 FIJI SERVER: Error processing image message: {e}",
                            exc_info=True,
                        )
                        ack_response = {"status": "error", "message": str(e)}

                    # Step 3: ALWAYS send response (even if it's an error response)
                    try:
                        server.data_socket.send_json(ack_response)
                        logger.info(
                            f"🔬 FIJI SERVER: Sent ack to worker: {ack_response['status']}"
                        )
                    except Exception as e:
                        # If send fails, the socket is likely broken - log and continue
                        logger.error(
                            f"🔬 FIJI SERVER: Failed to send ack on data socket: {e}",
                            exc_info=True,
                        )

            time.sleep(0.001)  # 1ms sleep - faster polling for multiprocessing

        logger.info("🔬 FIJI SERVER: Shutting down...")

    except Exception as e:
        logger.error(f"🔬 FIJI SERVER: Error: {e}")

        traceback.print_exc()
    finally:
        try:
            if server is not None:
                server.stop()
        finally:
            logger.info("🔬 FIJI SERVER: Process terminated")
