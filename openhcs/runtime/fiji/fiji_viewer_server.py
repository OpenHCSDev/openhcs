"""
Fiji viewer server for OpenHCS.

ZMQ-based server that receives images from FijiStreamingBackend and displays them
via PyImageJ. Inherits from ZMQServer ABC for ping/pong handshake and dual-channel pattern.
"""

from __future__ import annotations

import logging
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from zmqruntime.messages import ImageTransferIdentity
from typing import ClassVar, TypeAlias

import numpy as np
from polystore.imagej_runtime import FIJI_IMAGEJ_RUNTIME
from polystore.streaming import StreamingSharedMemoryAuthority
from polystore.streaming.receivers.core import (
    DebouncedBatchEngine,
    GroupedWindowItems,
)
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import TransportMode, ZMQConfig

from openhcs.core.config.streaming_config_declarations import FijiViewer
from openhcs.core.config.streaming_config_factory import ViewerProcessLaunchConfig
from openhcs.runtime.fiji.fiji_macro_runtime import (
    FijiMacroExecutionRequest,
    FijiMacroExecutionResponse,
)
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiBatchSettlementState,
    FijiDimensionAxis,
    FijiDimensionComponents,
    FijiFixedLabels,
    FijiHyperstackCoordinates,
    FijiImageItemCollection,
    FijiImagePayload,
    FijiImagePlaneLookup,
    FijiImageStackBuilder,
    FijiPayloadLocalPlaneExpander,
    FijiPlaneGeometry,
    FijiWindowRegistry,
    FijiWireItem,
    FijiWireValue,
)
from openhcs.runtime.viewer.viewer_component_system import (
    ViewerBatchPayloadFields,
    ViewerComponentAxisSemantics,
    ViewerComponentNameMetadata,
    ViewerDisplayBatchContext,
    ViewerMappingDisplayConfigInput,
    ViewerStreamingDataTypeHandler,
    ViewerStreamingDataTypeHandlerMeta,
)
from openhcs.runtime.viewer.viewer_control_actions import (
    ViewerControlAction,
    ViewerServerPort,
    control_reply,
)
from openhcs.runtime.viewer.viewer_display import FijiDisplaySettings, FijiSlots
from openhcs.runtime.viewer.viewer_protocol import (
    FijiPayloadKind,
    OpenHCSViewerServerABC,
    ViewerBatchContextWireField,
    ViewerBatchMessageType,
    ViewerBatchWireField,
    ViewerControlResponseField,
    ViewerServerLaunchRequest,
)
from zmqruntime.viewer_protocol import ViewerProtocolStatus
from openhcs.runtime.viewer.viewer_contract_types import ViewerSettleProgress
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG

logger = logging.getLogger(__name__)
_ACK_ERROR = ViewerProtocolStatus.ERROR.value
_ACK_SUCCESS = ViewerProtocolStatus.SUCCESS.value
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
        except Exception as error:
            logger.exception("Managed Fiji macro execution failed")
            return control_reply(ViewerProtocolStatus.ERROR, message=str(error))
        return control_reply(
            ViewerProtocolStatus.SUCCESS,
            payload=FijiMacroExecutionResponse(outputs),
        )


@dataclass(frozen=True)
class FijiPayloadHandlerRequest(FijiDisplayItemContext):
    """Typed execution request for one Fiji payload handler."""

    server: FijiViewerServer
    window_key: str
    items: list[FijiWireItem]
    coordinates: FijiHyperstackCoordinates
    work_unit_completed: Callable[[], None] | None


class FijiPayloadHandler(
    ViewerStreamingDataTypeHandler[FijiPayloadHandlerRequest],
    metaclass=ViewerStreamingDataTypeHandlerMeta,
):
    """Executable handler for one Fiji streaming payload kind."""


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
class FijiPayloadKindItemBuckets:
    """Mutable buckets for Fiji items keyed by registered handler type."""

    groups: tuple[FijiPayloadKindItemGroup, ...]

    @classmethod
    def for_registered_handlers(cls) -> FijiPayloadKindItemBuckets:
        return cls(
            tuple(
                FijiPayloadKindItemGroup(data_type)
                for data_type in FijiPayloadHandler.registered_data_types()
            )
        )

    def add(self, payload_kind: FijiPayloadKind, item: FijiWireItem) -> None:
        for group in self.groups:
            if group.accepts(payload_kind):
                group.add(item)
                return
        raise ValueError(f"No Fiji handler bucket for payload kind {payload_kind!r}.")

    def nonempty(self) -> tuple[FijiPayloadKindItemGroup, ...]:
        return tuple(group for group in self.groups if group.items)


@dataclass(frozen=True)
class FijiPayloadKindGroups:
    """Fiji items grouped by registered streaming payload kind."""

    buckets: FijiPayloadKindItemBuckets

    @classmethod
    def from_items(cls, items: Sequence[FijiWireItem]) -> FijiPayloadKindGroups:
        buckets = FijiPayloadKindItemBuckets.for_registered_handlers()
        for item in items:
            payload_kind = item.payload_kind
            if payload_kind is None:
                logger.warning(
                    "🔬 FIJI SERVER: Unknown data type string: %s",
                    item.payload_kind_text,
                )
                continue
            buckets.add(payload_kind, item)
        return cls(buckets)

    def dispatch(
        self,
        server: FijiViewerServer,
        request: FijiWindowProcessingRequest,
        coordinates: FijiHyperstackCoordinates,
        *,
        work_unit_completed: Callable[[], None] | None,
    ) -> None:
        for group in self.buckets.nonempty():
            FijiPayloadHandler.for_data_type(group.payload_stream_data_type).handle(
                FijiPayloadHandlerRequest(
                    server=server,
                    window_key=request.window_key,
                    items=group.items,
                    viewer_display_config=request.viewer_display_config,
                    coordinates=coordinates,
                    store=request.store,
                    declared_axes=request.declared_axes,
                    entries=request.entries,
                    layout=request.layout,
                    work_unit_completed=work_unit_completed,
                )
            )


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


@dataclass(slots=True)
class FijiBatchDispatcher:
    """Own Fiji batch ingestion, debouncing, and window dispatch."""

    server: FijiViewerServer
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

    def copy_items_from_shared_memory(
        self,
        items: list[FijiWireItem],
    ) -> list[FijiWireItem]:
        """Copy shared-memory item payloads before acknowledging the sender."""
        return FijiSharedMemoryItemCopier(
            lambda transfer, error: self.server.send_ack(
                transfer,
                status=_ACK_ERROR,
                error=error,
            )
        ).copy(items)

    def queue(
        self,
        items: list[FijiWireItem],
        batch_context: FijiBatchProcessingContext,
    ) -> None:
        """Queue copied items for debounced batch processing."""
        self.settlement.queue_items(len(items))
        self.engine.enqueue(
            items=items,
            context={"batch_context": batch_context},
        )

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
            route = self.settlement.begin_pending_update(len(items))
            try:
                batch_context = context.get("batch_context")
                if not isinstance(batch_context, FijiBatchProcessingContext):
                    raise TypeError(
                        "Fiji debounced batch context missing "
                        "FijiBatchProcessingContext."
                    )
                self.process_items(items, batch_context, route)
            except Exception as error:
                self.settlement.fail_active_update(route, error)
                raise
            self.settlement.complete_active_update(route)

    def process_image_message(self, message: bytes) -> dict:
        """Parse, copy, and queue one incoming Fiji batch message."""
        import json

        try:
            data = json.loads(message.decode("utf-8"))
            batch_message = FijiBatchWireParser(data).batch_message()

            logger.info(
                "📨 FIJI SERVER: Received batch message with %d items",
                len(batch_message.items),
            )

            if not batch_message.items:
                return {
                    "status": ViewerProtocolStatus.SUCCESS.value,
                    "message": "Empty batch",
                }

            copied_items = self.copy_items_from_shared_memory(batch_message.items)
            self.queue(
                copied_items,
                batch_message.processing_context(),
            )

            return {
                "status": ViewerProtocolStatus.SUCCESS.value,
                "message": "Data copied, queued for processing",
            }

        except Exception as e:
            logger.error(
                f"📨 FIJI SERVER: Error processing message: {e}", exc_info=True
            )
            return {"status": "error", "message": str(e)}

    def process_items(
        self,
        items: list[FijiWireItem],
        batch_context: FijiBatchProcessingContext,
        settlement_route: str | None = None,
    ) -> None:
        """Project a copied batch into Fiji window groups and dispatch handlers."""
        if not items:
            return

        projection = FijiWindowItemProjection.from_items(
            items,
            batch_context,
        )
        projection.log_summary()

        work_unit_completed = (
            None
            if settlement_route is None
            else lambda: self.settlement.complete_active_work_unit(settlement_route)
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

    def process_wire_items(
        self,
        *,
        items: Sequence[FijiWireValue],
        display_config: Mapping[str, FijiWireValue],
        images_dir: str | None,
        component_names_metadata: Mapping[str, FijiWireValue],
        component_value_domain: Mapping[str, Sequence[FijiWireValue]],
    ) -> None:
        """Convert raw receiver batch fields into nominal Fiji processing context."""
        batch_message = FijiBatchWireParser(
            {
                ViewerBatchWireField.TYPE.value: ViewerBatchMessageType.BATCH.value,
                ViewerBatchWireField.IMAGES.value: items,
                ViewerBatchWireField.DISPLAY_CONFIG.value: display_config,
                ViewerBatchContextWireField.IMAGES_DIR.value: images_dir,
                ViewerBatchWireField.COMPONENT_NAMES_METADATA.value: component_names_metadata,
                ViewerBatchWireField.COMPONENT_VALUE_DOMAIN.value: component_value_domain,
            }
        ).batch_message()
        self.process_items(
            batch_message.items,
            batch_message.processing_context(),
        )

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
        coordinate_resolution = self.server.windows.resolve_coordinates(
            request.window_key,
            request.coordinate_components.collect(request.items),
        )
        coordinates = coordinate_resolution.coordinates

        if coordinate_resolution.has_stored_dimensions:
            stored = coordinate_resolution.stored
            if coordinate_resolution.expanded_dimensions():
                logger.info(
                    f"🔬 FIJI SERVER: Expanded dimensions for window '{request.window_key}': "
                    f"{len(stored.c)}→{len(coordinates.c.values)}C, "
                    f"{len(stored.z)}→{len(coordinates.z.values)}Z, "
                    f"{len(stored.t)}→{len(coordinates.t.values)}T"
                )
            else:
                logger.info(
                    f"🔬 FIJI SERVER: Reusing stored dimension values for window '{request.window_key}'"
                )
        else:
            logger.info(
                f"🔬 FIJI SERVER: First batch for window '{request.window_key}': "
                f"{len(coordinates.c.values)}C x "
                f"{len(coordinates.z.values)}Z x "
                f"{len(coordinates.t.values)}T"
            )

        self.server.windows.store_fixed_labels(request.window_key, request.fixed_labels)
        self.server.windows.store_dimensions(request.window_key, coordinates)

        FijiPayloadKindGroups.from_items(request.items).dispatch(
            self.server,
            request,
            coordinates,
            work_unit_completed=work_unit_completed,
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


class FijiViewerServer(ViewerServerPort, OpenHCSViewerServerABC):
    """
    ZMQ server for Fiji viewer that receives images from clients.

    Inherits from ZMQServer ABC to get ping/pong, port management, etc.
    Uses SUB socket to receive images from pipeline clients.
    Displays images via PyImageJ.
    """

    _server_type = FijiViewer.wire_value

    # Debouncing configuration
    DEBOUNCE_DELAY_MS = 500  # Collect items for 500ms before processing
    MAX_DEBOUNCE_WAIT_MS = (
        2000  # Maximum wait time before forcing batch processing (2s)
    )

    def __init__(self, launch_config: FijiViewerServerLaunchConfig):
        """
        Initialize Fiji viewer server.

        Args:
            launch_config: Nominal server launch configuration.
        """
        import zmq

        self.launch_config = launch_config

        # Initialize with REP socket for receiving images (synchronous request/reply)
        # REP socket forces workers to wait for acknowledgment before closing shared memory
        super().__init__(
            launch_config.port,
            viewer_type=FijiViewer.wire_value,
            host=launch_config.process_launch.listen_host,
            log_file_path=launch_config.log_file_path,
            data_socket_type=zmq.REP,
            transport_mode=launch_config.transport_mode,
            config=launch_config.resolved_zmq_config,
        )
        # Advertise the endpoint application identity on every heartbeat so
        # clients can reject stale viewer endpoints before dispatch.
        self.application = OPENHCS_ENDPOINT_APPLICATION
        self.ij = None  # PyImageJ instance
        self._shutdown_requested = False
        self.windows = FijiWindowRegistry()
        self.batch_processor = FijiBatchDispatcher(self)

    def _wait_for_swing_ui_ready(self, timeout: float = 5.0) -> bool:
        """Wait for Java Swing UI to be fully initialized.

        This is critical for IPC mode where messages arrive very fast.
        RoiManager and other Swing components require the EDT to be ready.

        Args:
            timeout: Maximum time to wait in seconds

        Returns:
            True if UI is ready, False if timeout
        """
        import time

        import scyjava as sj

        start_time = time.time()
        while time.time() - start_time < timeout:
            try:
                # Try to access UIManager and verify UIDefaults are populated
                # This is critical because RoiManager needs JList UI components
                UIManager = sj.jimport("javax.swing.UIManager")
                look_and_feel = UIManager.getLookAndFeel()

                if look_and_feel is not None:
                    # Additional check: verify UIDefaults has JList UI class
                    # This is what RoiManager needs (it contains a JList)
                    ui_defaults = UIManager.getDefaults()
                    list_ui = ui_defaults.get("ListUI")

                    if list_ui is not None:
                        logger.info(
                            "🔬 FIJI SERVER: Java Swing UI is ready (UIDefaults populated)"
                        )
                        return True
                    else:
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
        # Initialize PyImageJ before publishing transport endpoints. A bound
        # control socket means this process can service control requests.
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
                # Try interactive mode first, fall back to headless mode on macOS
                try:
                    self.ij = FIJI_IMAGEJ_RUNTIME.initialize(
                        imagej,
                        sj,
                        mode="interactive",
                    )
                    # Show Fiji UI so users can interact with images and menus
                    self.ij.ui().showUI()
                    logger.info(
                        "🔬 FIJI SERVER: PyImageJ initialized in interactive mode with UI shown"
                    )

                    # Wait for Java Swing UI to be fully initialized
                    # This is critical for IPC mode where messages arrive very fast
                    # RoiManager creation requires the Swing event dispatch thread to be ready
                    if not self._wait_for_swing_ui_ready(timeout=5.0):
                        logger.warning(
                            "🔬 FIJI SERVER: Swing UI may not be fully initialized, proceeding anyway"
                        )

                except OSError as e:
                    if FijiInteractiveModeFailure(e).is_supported_headless_fallback():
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

    def _add_slices_to_existing_hyperstack(
        self,
        existing_imp,
        new_images: list[FijiImagePayload],
        window_key: str,
        coordinates: FijiHyperstackCoordinates,
        display_config: FijiDisplaySettings,
        component_names_metadata: ViewerComponentNameMetadata,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        """
        Incrementally add new slices to an existing hyperstack WITHOUT rebuilding.

        This avoids the expensive min/max recalculation that happens when rebuilding.
        """
        # Get existing metadata
        existing_images = self.windows.images(window_key)
        existing_collection = FijiImageItemCollection.from_images(existing_images)
        new_collection = FijiImageItemCollection.from_images(new_images)

        # Build lookup of existing images by coordinates
        # CRITICAL: Use same key construction as new images to avoid false positives
        existing_lookup = existing_collection.coordinate_payload_lookup(coordinates)

        # Get existing stack and dimensions
        stack = existing_imp.getStack()
        stack_width = stack.getWidth()
        stack_height = stack.getHeight()
        old_nChannels = existing_imp.getNChannels()

        # Collect dimension values from existing images
        existing_coordinates = FijiHyperstackCoordinateComponents(
            c=coordinates.c.components,
            z=coordinates.z.components,
            t=coordinates.t.components,
        ).collect_images(existing_images)

        # Process new images and check whether the coordinate domain changed.
        new_coords_added = []
        for item in new_collection.items:
            coord = coordinates.key(item.metadata)

            # Check if this is a new coordinate or replacement
            if coord not in existing_lookup:
                new_coords_added.append(coord)

            # Update lookup (new images override existing at same coordinates)
            existing_lookup[coord] = item

        # Check if dimensions actually changed
        # NEW LOGIC: Check if any coordinate has a dimension value not in existing dimension values
        # This is more accurate than checking if coordinates exist in existing_lookup
        dimensions_changed = False
        spatial_dimensions_changed = False
        for coord in new_coords_added:
            if not existing_coordinates.contains_axis_values(coord):
                dimensions_changed = True
                break

        if not dimensions_changed:
            for item in new_collection.items:
                np_data = FijiPlaneGeometry.extract_2d_plane(item.data)
                height, width = np_data.shape[-2:]
                if height > stack_height or width > stack_width:
                    spatial_dimensions_changed = True
                    break

        if not dimensions_changed and not spatial_dimensions_changed:
            # OPTIMIZATION: Only slice replacements - do INCREMENTAL UPDATE
            # Replace only changed slices in existing ImageStack WITHOUT rebuilding
            # This avoids recalculating contrast for ALL images
            logger.info(
                f"🔬 FIJI SERVER: ⚡ INCREMENTAL: Replacing {len(new_images)} slices in '{window_key}' (no rebuild, no recalc)"
            )

            # Map of new pixel data to replace
            new_pixel_data = {}
            stack_builder = FijiImageStackBuilder(
                image_lookup=FijiImagePlaneLookup.from_images(
                    tuple(existing_lookup.values()),
                    coordinates,
                ),
                coordinates=coordinates,
                width=stack_width,
                height=stack_height,
            )
            for item in new_collection.items:
                np_data = FijiPlaneGeometry.extract_2d_plane(item.data)
                np_data = FijiPlaneGeometry.pad_to_shape(
                    np_data,
                    stack_height,
                    stack_width,
                )

                coord = coordinates.key(item.metadata)
                slice_idx = coordinates.stack_index(coord)

                new_pixel_data[slice_idx] = np_data

            # CRITICAL: Replace ALL changed slices in ONE call to avoid repeated min/max recalc
            # This is the key to avoiding fibonacci performance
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

            # Update metadata
            self.windows.replace_images(window_key, list(existing_lookup.values()))

            # CRITICAL: Do NOT apply auto-contrast during incremental updates!
            # Only repaint window - auto-contrast will be applied on FINAL batch
            # This avoids O(n) auto-contrast for every single slice
            imp = existing_imp
            imp.updateAndRepaintWindow()

            logger.info(
                f"🔬 FIJI SERVER: ✅ Incremental update complete for '{window_key}'"
            )
        else:
            # Dimensions changed - need FULL REBUILD
            # ImageJ hyperstacks have fixed dimensions (C/Z/T and spatial width/height)
            # Preserve display ranges to avoid expensive min/max recalculation
            all_images = list(existing_lookup.values())
            logger.info(
                f"🔬 FIJI SERVER: 🔄 REBUILDING: Merging {len(new_images)} new images into "
                f"'{window_key}' (total: {len(all_images)} images, existing had {len(existing_images)}, "
                f"spatial_changed={spatial_dimensions_changed}, coord_changed={dimensions_changed})"
            )

            # Store display range before rebuilding
            display_ranges = []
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
                        # Use default range if we can't get it
                        display_ranges.append((0, 255))

            # Close old hyperstack
            existing_imp.close()

            # Build new hyperstack with all images (old + new)
            # Pass is_new=False and preserved_display_ranges to avoid recalculation.
            self._build_new_hyperstack(
                all_images,
                window_key,
                coordinates,
                display_config,
                is_new=False,
                preserved_display_ranges=display_ranges,
                component_names_metadata=component_names_metadata,
                work_unit_completed=work_unit_completed,
            )

    def _build_single_hyperstack(
        self,
        window_key: str,
        images: list[FijiImagePayload],
        display_config: FijiDisplaySettings,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        """
        Build or update a single ImageJ hyperstack from images.

        If a hyperstack already exists for this window_key, merge new images into it.
        Otherwise, create a new hyperstack.

        Args:
            window_key: Unique key for this window
            images: List of image data dicts (new images to add)
            display_config: Fiji display configuration
            coordinates: Shared ImageJ C/Z/T coordinate domain
            component_names_metadata: Optional component value labels for display
        """
        existing_imp = self.windows.open_hyperstack(window_key)
        is_new_hyperstack = existing_imp is None

        if not is_new_hyperstack:
            # INCREMENTAL UPDATE: Add only new slices to existing hyperstack
            logger.info(
                f"🔬 FIJI SERVER: ⚡ BATCH UPDATE: Adding {len(images)} new images to existing hyperstack '{window_key}'"
            )
            self._add_slices_to_existing_hyperstack(
                existing_imp,
                images,
                window_key,
                coordinates,
                display_config,
                component_names_metadata or ViewerComponentNameMetadata.empty(),
                work_unit_completed=work_unit_completed,
            )
            return

        # NEW HYPERSTACK: Build from scratch
        logger.info(
            f"🔬 FIJI SERVER: ✨ NEW HYPERSTACK: Creating '{window_key}' with {len(images)} images"
        )
        self._build_new_hyperstack(
            images,
            window_key,
            coordinates,
            display_config,
            is_new=True,
            component_names_metadata=component_names_metadata,
            work_unit_completed=work_unit_completed,
        )

    def _convert_to_hyperstack(self, imp, nChannels, nSlices, nFrames, window_key):
        """Convert ImagePlus to HyperStack with proper dimensions.

        Returns:
            ImagePlus or CompositeImage
        """
        import scyjava as sj

        # Set hyperstack dimensions
        imp.setDimensions(nChannels, nSlices, nFrames)

        # Convert to HyperStack to enable proper Z/T slider behavior
        if nSlices > 1 or nFrames > 1 or nChannels > 1:
            HyperStackConverter = sj.jimport("ij.plugin.HyperStackConverter")
            imp = HyperStackConverter.toHyperStack(
                imp, nChannels, nSlices, nFrames, "xyczt", "Composite"
            )
            imp.setTitle(window_key)

        # Convert to CompositeImage if multiple channels
        if nChannels > 1:
            CompositeImage = sj.jimport("ij.CompositeImage")
            if not isinstance(imp, CompositeImage):
                comp = CompositeImage(imp, CompositeImage.COMPOSITE)
                comp.setTitle(window_key)
                imp = comp

        return imp

    def _apply_display_settings(
        self,
        imp,
        window_key: str,
        lut_name,
        auto_contrast,
        nChannels,
        preserved_ranges=None,
        skip_auto_contrast=False,
    ):
        """Apply LUT and display settings to ImagePlus.

        Args:
            imp: ImagePlus to modify
            window_key: Hyperstack window key (for logging)
            lut_name: LUT name to apply
            auto_contrast: Whether to apply auto-contrast
            nChannels: Number of channels
            preserved_ranges: Optional list of (min, max) tuples per channel
            skip_auto_contrast: If True, skip auto-contrast even if auto_contrast=True
                                Used during loading to avoid O(n) recalc on every slice
        """
        if preserved_ranges:
            # Restore preserved display ranges
            for c in range(1, min(nChannels, len(preserved_ranges)) + 1):
                min_val, max_val = preserved_ranges[c - 1]
                imp.setC(c)
                imp.setDisplayRange(min_val, max_val)
        else:
            # Apply LUT and auto-contrast for new hyperstacks
            if lut_name not in ["Grays", "grays"] and nChannels == 1:
                try:
                    self.ij.IJ.run(imp, lut_name, "")
                except Exception as e:
                    logger.warning(
                        f"🔬 FIJI SERVER: Failed to apply LUT {lut_name}: {e}"
                    )

            # CRITICAL: Skip auto-contrast during incremental updates to avoid O(n) recalc on every slice
            # Only apply on final batch when skip_auto_contrast=False
            if auto_contrast and not skip_auto_contrast:
                try:
                    self.ij.IJ.run(imp, "Enhance Contrast", "saturated=0.35")
                    logger.info(
                        f"🔬 FIJI SERVER: ✅ Applied auto-contrast to '{window_key}' "
                        f"(nChannels={nChannels})"
                    )
                except Exception as e:
                    logger.warning(
                        f"🔬 FIJI SERVER: Failed to apply auto-contrast: {e}"
                    )

    def _create_dimension_label_overlay(
        self,
        window_key: str,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ):
        """
        Create a text overlay showing current dimension labels (like napari's text_overlay).

        This creates an actual on-screen text overlay that updates when dimensions change,
        matching napari's behavior.

        Args:
            window_key: Window key for fixed window-component labels
            imp: ImagePlus instance
            coordinates: Shared ImageJ C/Z/T coordinate domain
            component_names_metadata: Dict mapping component names to {id: name} dicts
        """
        import scyjava as sj

        try:
            logger.info("🏷️  FIJI SERVER: Creating dimension label overlay")

            label_text = coordinates.label_text_for_position(
                imp=imp,
                component_names_metadata=component_names_metadata,
                fixed_labels=self.windows.fixed_labels(window_key),
            )
            if label_text is None:
                logger.info(
                    "🏷️  FIJI SERVER: No dimensions to label (no channels/slices/frames)"
                )
                return
            logger.info(f"🏷️  FIJI SERVER: Creating overlay with text: '{label_text}'")

            # Create text overlay using ImageJ Overlay API
            TextRoi = sj.jimport("ij.gui.TextRoi")
            Overlay = sj.jimport("ij.gui.Overlay")
            Font = sj.jimport("java.awt.Font")
            Color = sj.jimport("java.awt.Color")

            # Position text in top-left corner
            x = 10
            y = 20

            # Create text ROI with white fill color
            text_roi = TextRoi(x, y, label_text)
            text_roi.setFont(Font("SansSerif", Font.BOLD, 16))

            # Set fill color to white (this is what shows)
            text_roi.setFillColor(Color.WHITE)
            # Set stroke (outline) color to black for contrast
            text_roi.setStrokeColor(Color.BLACK)
            text_roi.setStrokeWidth(2.0)

            # Create or get overlay
            overlay = imp.getOverlay()
            if overlay is None:
                overlay = Overlay()

            # Clear any existing overlays first
            overlay.clear()

            # Add text ROI to overlay
            overlay.add(text_roi)
            imp.setOverlay(overlay)

            logger.info(
                "🏷️  FIJI SERVER: Text overlay created successfully with white text"
            )

            # Add listener to update overlay when hyperstack position changes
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
    ):
        """
        Add a listener to update the text overlay when hyperstack position changes.

        Uses AdjustmentListener on the StackWindow scrollbars to detect dimension changes.
        Based on ImageJ source: ij.gui.StackWindow implements AdjustmentListener for its scrollbars.
        """
        import jpype
        import scyjava as sj

        try:

            def build_label_text():
                return coordinates.label_text_for_position(
                    imp=imp,
                    component_names_metadata=component_names_metadata,
                    fixed_labels=self.windows.fixed_labels(window_key),
                )

            # Helper function to update overlay text
            def update_overlay():
                try:
                    label_text = build_label_text()
                    if label_text is None:
                        logger.info("🔄 FIJI SERVER: No overlay labels to update")
                        return
                    logger.info(
                        f"🔄 FIJI SERVER: Updating overlay text to: '{label_text}'"
                    )

                    TextRoi = sj.jimport("ij.gui.TextRoi")
                    Overlay = sj.jimport("ij.gui.Overlay")
                    Font = sj.jimport("java.awt.Font")
                    Color = sj.jimport("java.awt.Color")

                    text_roi = TextRoi(10, 20, label_text)
                    text_roi.setFont(Font("SansSerif", Font.BOLD, 16))
                    text_roi.setFillColor(Color.WHITE)
                    text_roi.setStrokeColor(Color.BLACK)
                    text_roi.setStrokeWidth(2.0)

                    overlay = Overlay()
                    overlay.add(text_roi)
                    imp.setOverlay(overlay)
                    # Force canvas repaint - this triggers the overlay redraw
                    canvas = imp.getCanvas()
                    if canvas is not None:
                        canvas.repaint()
                    logger.info("🔄 FIJI SERVER: Overlay updated successfully")
                except Exception as e:
                    logger.error(
                        f"🔄 FIJI SERVER: Error updating overlay: {e}", exc_info=True
                    )

            # Get the StackWindow and add AdjustmentListener to its scrollbars
            window = imp.getWindow()
            if window is not None:
                try:
                    # Define listener class using jpype @JImplements decorator
                    @jpype.JImplements("java.awt.event.AdjustmentListener")
                    class DimensionScrollbarListener:
                        @jpype.JOverride
                        def adjustmentValueChanged(self, event):
                            # Called when user scrolls through C/Z/T dimensions
                            update_overlay()

                    listener = DimensionScrollbarListener()

                    # StackWindow has cSelector, zSelector, tSelector scrollbars
                    # ImageJ only creates scrollbars when that dimension > 1
                    # JPype Java fields must be accessed directly.
                    added = []

                    logger.info(
                        f"🏷️  FIJI SERVER: Window type: {type(window).__name__}"
                    )
                    logger.info(
                        f"🏷️  FIJI SERVER: Hyperstack: {imp.getNChannels()}C x {imp.getNSlices()}Z x {imp.getNFrames()}T"
                    )

                    # Scrollbars are AWT components, not fields
                    # Find all ScrollbarWithLabel components and attach listeners
                    import scyjava as sj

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

                            # ScrollbarWithLabel is the hyperstack dimension scrollbar
                            if isinstance(comp, ScrollbarWithLabel):
                                try:
                                    # Just attach listener to all scrollbars
                                    # The update_overlay() function will read current position from imp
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

                    # Add WindowListener to detect when user closes the window
                    # Capture closure variables explicitly
                    captured_window_key = window_key
                    captured_windows = self.windows
                    captured_lock = self.batch_processor.hyperstack_lock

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
            else:
                logger.warning("🏷️  FIJI SERVER: No window found, cannot add listeners")

        except Exception as e:
            logger.error(
                f"🏷️  FIJI SERVER: Failed to add dimension change listener: {e}",
                exc_info=True,
            )

    def _set_dimension_labels(
        self,
        imp,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata,
    ):
        """
        Set dimension labels on ImagePlus using component metadata.

        Sets both:
        1. ImageJ property metadata (for channel selector UI)
        2. Text overlay (for on-screen display like napari)

        Args:
            imp: ImagePlus instance
            coordinates: Shared ImageJ C/Z/T coordinate domain
            component_names_metadata: Dict mapping component names to {id: name} dicts
        """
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

            # Set channel labels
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

                    # Verify the property was set
                    verified_label = imp.getProperty(f"Label{idx}")
                    logger.info(
                        f"🏷️  FIJI SERVER: Verified channel {idx} label: '{verified_label}'"
                    )

            # Note: ImageJ doesn't have built-in properties for slice/frame labels like it does for channels
            # Those would require custom overlays or other visualization methods

        except Exception as e:
            logger.warning(f"Failed to set dimension labels: {e}", exc_info=True)

    def _build_new_hyperstack(
        self,
        all_images: list[FijiImagePayload],
        window_key: str,
        coordinates: FijiHyperstackCoordinates,
        display_config: FijiDisplaySettings,
        is_new: bool,
        preserved_display_ranges: FijiDisplayRanges = None,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ):
        """Build a new hyperstack from scratch."""
        import scyjava as sj

        nChannels, nSlices, nFrames = coordinates.dimensions()

        logger.info(
            f"🔬 FIJI SERVER: Building hyperstack '{window_key}': {nChannels}C x {nSlices}Z x {nFrames}T"
        )

        if not all_images:
            logger.error(f"🔬 FIJI SERVER: No images provided for '{window_key}'")
            return

        # Get target spatial dimensions (mixed shapes allowed by zero-padding smaller planes)
        height, width = FijiPlaneGeometry.target_spatial_shape(all_images)
        logger.info(
            f"🔬 FIJI SERVER: Target stack shape for '{window_key}' is {height}x{width}"
        )

        # Build image lookup
        image_lookup = FijiImagePlaneLookup.from_images(all_images, coordinates)

        # CRITICAL: Calculate global min/max ONCE from all images BEFORE creating stack
        # This avoids O(n) calculation per slice during stack creation
        logger.info(
            f"🔬 FIJI SERVER: Calculating global min/max from {len(all_images)} images"
        )
        intensity_range = FijiImageIntensityRange.from_images(all_images)
        logger.info(
            "🔬 FIJI SERVER: Global min/max: %s - %s",
            intensity_range.minimum,
            intensity_range.maximum,
        )

        # Create ImageStack
        stack = FijiImageStackBuilder(
            image_lookup=image_lookup,
            coordinates=coordinates,
            width=width,
            height=height,
        ).build(work_unit_completed=work_unit_completed)

        # Create ImagePlus
        ImagePlus = sj.jimport("ij.ImagePlus")
        imp = ImagePlus(window_key, stack)

        # Set display range using pre-calculated global min/max
        # This prevents ImageJ from scanning all pixels again
        imp.setDisplayRange(intensity_range.minimum, intensity_range.maximum)

        # Convert to hyperstack
        imp = self._convert_to_hyperstack(imp, nChannels, nSlices, nFrames, window_key)

        # Set dimension labels from metadata (e.g., channel names like "DAPI", "GFP")
        logger.info(
            f"🏷️  FIJI SERVER: component_names_metadata = {component_names_metadata}"
        )

        # Note: Text overlay will be created AFTER imp.show() so the window exists for listeners

        title_suffix = ""
        component_names_metadata = (
            component_names_metadata or ViewerComponentNameMetadata.empty()
        )
        self._set_dimension_labels(
            imp,
            coordinates,
            component_names_metadata,
        )

        if component_names_metadata:
            logger.info(f"🏷️  FIJI SERVER: Setting dimension labels for {window_key}")

            # For single-channel images, add channel name to window title since no slider appears
            if (
                nChannels == 1
                and coordinates.c.components
                and coordinates.c.values
            ):
                first_comp = coordinates.c.components[0]
                first_value_tuple = coordinates.c.values[0]
                channel_name = component_names_metadata.display_name(
                    first_comp,
                    first_value_tuple[0],
                )
                if channel_name is not None:
                    title_suffix = f" [{channel_name}]"
                    logger.info(
                        f"🏷️  FIJI SERVER: Adding channel name to window title: {title_suffix}"
                    )
        else:
            logger.info(
                f"🏷️  FIJI SERVER: No component_names_metadata available for {window_key}"
            )

        # Update window title with suffix if present
        if title_suffix:
            imp.setTitle(f"{window_key}{title_suffix}")

        # Store BEFORE showing to prevent race condition where next batch arrives
        # before hyperstack is registered, causing duplicate window creation
        self.windows.store_hyperstack(window_key, imp, all_images)

        # Show after storing (imp.show() may be async on Swing thread)
        imp.show()

        if is_new:
            display_auto_contrast = display_config.auto_contrast
            display_ranges = None
        else:
            display_auto_contrast = False
            display_ranges = preserved_display_ranges

        # Apply display settings after the window is shown.
        # This keeps auto-contrast off the per-slice update path.
        self._apply_display_settings(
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

        # NOW create text overlay AFTER window exists (so listeners can be attached)
        logger.info(
            f"🏷️  FIJI SERVER: Creating dimension label overlay for {window_key}"
        )
        self._create_dimension_label_overlay(
            window_key,
            imp,
            coordinates,
            component_names_metadata,
        )

        # Send acknowledgments
        for image in all_images:
            self.send_ack(image.transfer, status=_ACK_SUCCESS)

    def request_shutdown(self):
        """Request graceful shutdown."""
        self._shutdown_requested = True
        self.stop()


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
            elif item.shared_memory is not None:
                loaded = request.server.load_images_from_shared_memory(
                    [item.payload],
                    error_callback=request.server.send_ack,
                )
                image_data_list.extend(
                    payload
                    for loaded_item in loaded
                    if (
                        payload := FijiWireItem.from_payload(
                            loaded_item
                        ).image_payload()
                    )
                    is not None
                )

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
class FijiRoiPayloadHandler(FijiPayloadHandler):
    """Add ROI payloads to ImageJ's ROI manager in hyperstack coordinates."""

    ROIS_PER_WORK_UNIT: ClassVar[int] = 128

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.ROIS
    roi_manager_provider: FijiRoiManagerProvider = field(
        default_factory=FijiRoiManagerProvider
    )

    def handle(self, request: FijiPayloadHandlerRequest) -> None:
        from pathlib import Path

        import scyjava as sj
        from polystore.roi_converters import FijiROIConverter

        roi_manager = self.roi_manager_provider.manager()
        group_id = request.server.windows.group_id(request.window_key)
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
                self.roi_manager_provider.add_rois(roi_manager, java_rois)
                if request.work_unit_completed is not None:
                    request.work_unit_completed()

            request.server.send_ack(roi_item.transfer, status=_ACK_SUCCESS)

        if not roi_manager.isVisible():
            self.roi_manager_provider.show(roi_manager)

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
        import traceback

        traceback.print_exc()
    finally:
        try:
            if server is not None:
                server.stop()
        finally:
            logger.info("🔬 FIJI SERVER: Process terminated")
