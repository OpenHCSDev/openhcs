from __future__ import annotations

import logging
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import ClassVar, TypeAlias

import numpy as np
from polystore.streaming.receivers.core import WindowProjectionPayloadProvider
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import ZMQConfig
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_macro_runtime import (
    FijiMacroExecutionRequest,
    FijiMacroExecutionResponse,
)
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentMetadataPayload,
)
from openhcs.runtime.viewer.viewer_component_domain import (
    ViewerBatchPayloadFields,
    ViewerDisplayBatchContext,
)
from openhcs.runtime.viewer.viewer_component_system import ViewerMappingDisplayConfigInput
from openhcs.runtime.viewer.viewer_control_actions import (
    ViewerControlAction,
    control_reply,
)
from openhcs.runtime.viewer.viewer_control_protocol import ViewerServerLaunchRequest
from openhcs.runtime.viewer.viewer_display import FijiDisplaySettings
from openhcs.runtime.viewer.viewer_payload_summary import FijiPayloadKind
from openhcs.runtime.viewer.viewer_protocol import (
    ViewerBatchContextWireField,
    ViewerBatchWireField,
    ViewerControlResponseField,
)
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG

logger = logging.getLogger(__name__)


FijiWireScalar: TypeAlias = str | int | float | bool | None


FijiWireValue: TypeAlias = FijiWireScalar | np.ndarray | np.dtype | tuple | list | dict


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
class FijiDisplayItemContext(ViewerDisplayBatchContext[FijiDisplaySettings]):
    """Shared Fiji display context for item batches and deferred processing."""


@dataclass(frozen=True)
class FijiBatchProcessingContext(FijiDisplayItemContext):
    """Semantic context carried through PolyStore's debounced batch engine."""

    images_dir: str | None


@dataclass(frozen=True)
class FijiItemBatch(FijiDisplayItemContext):
    """Shared Fiji item batch payload after display/config normalization."""

    items: list[FijiWireItem]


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
