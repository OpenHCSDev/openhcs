from __future__ import annotations

import logging
import threading
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import ClassVar, TypeAlias

import numpy as np
from polystore.streaming import StreamingSharedMemoryAuthority
from polystore.streaming.receivers.core import WindowProjectionPayloadProvider
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import ZMQConfig
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerProtocolStatus, ViewerWireField

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.runtime.fiji.fiji_macro_runtime import (
    FijiMacroExecutionRequest,
    FijiMacroExecutionResponse,
)
from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentMetadataPayload,
)
from openhcs.runtime.viewer.viewer_component_domain import (
    ViewerBatchPayloadFields,
    ViewerComponentValueDomainPayload,
    ViewerDisplayBatchContext,
)
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentMetadataNormalizer
from openhcs.runtime.viewer.viewer_component_system import ViewerMappingDisplayConfigInput
from openhcs.runtime.viewer.viewer_contract_types import (
    SettlementComplete,
    ViewerSettleProgress,
)
from openhcs.runtime.viewer.viewer_control_actions import (
    ViewerControlAction,
    control_reply,
)
from openhcs.runtime.viewer.viewer_control_protocol import (
    SettlementFailed,
    SettlementRunning,
    ViewerServerLaunchRequest,
)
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
class FijiDisplayItemContext(ViewerDisplayBatchContext[FijiDisplaySettings]):
    """Shared Fiji display context for item batches and deferred processing."""


@dataclass(frozen=True)
class FijiBatchProcessingContext(FijiDisplayItemContext):
    """Semantic context carried through PolyStore's debounced batch engine."""

    images_dir: str | None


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
