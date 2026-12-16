"""
Napari-based real-time visualization module.

This module provides the NapariStreamVisualizer class for real-time
visualization of tensors during pipeline execution.
"""
from __future__ import annotations

from arraypipe.axes.viewer_batch_payloads import (
    ViewerComponentAxisSemantics,
    ViewerComponentAxisSemanticsFactory,
)
from arraypipe.axes.viewer_component_coordinates import ComponentMap
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from arraypipe.runtime.viewer.viewer_control_actions import (
    MessageTypeRegistryMixin,
    ViewerServerPort,
)
from arraypipe.runtime.viewer.viewer_control_protocol import ApplicationViewerServerABC
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerBatchWireField,
)

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG

import json
import logging
import queue
import threading
from abc import abstractmethod
from collections.abc import Callable, Mapping
from contextlib import AbstractContextManager
from dataclasses import dataclass
from functools import partial

import numpy as np
import zmq
from metaclass_registry import AutoRegisterMeta
from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from qtpy.QtCore import QTimer
from zmqruntime.config import TransportMode
from zmqruntime.transport import remove_ipc_socket
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.napari_roi_manager import QRoiManager
from openhcs.runtime.napari.napari_control_action_base import (
    NapariAcceptedControlRequest,
    NapariControlAction,
)
from openhcs.runtime.napari.napari_display_coordinator import (
    NapariComponentAwareDisplayCoordinator,
)
from openhcs.runtime.napari.napari_display_pipeline import (
    NapariLayerDisplayPipeline,
)
from openhcs.runtime.napari.napari_layer_route_state import (
    NapariLayerRouteStateStore,
    NapariPendingLayerUpdate,
)
from openhcs.runtime.napari.napari_result_selection import NapariResultSelectionSurface
from openhcs.runtime.napari.napari_result_selection_controller import (
    NapariResultSelectionController,
    _install_result_selection_toolbar,
)
from openhcs.runtime.napari.napari_server_request import NapariViewerServerRequest
from openhcs.runtime.napari.napari_shape_payloads import PayloadMap
from openhcs.runtime.napari.napari_stream_payloads import (
    load_napari_payload_data,
    NapariImagePayload,
)
from openhcs.runtime.napari.napari_transport_pumps import (
    NapariControlTransportPump,
    NapariDataTransportPump,
)
from openhcs.runtime.napari.napari_viewer_models import (
    _ACK_ERROR,
    _ACK_SUCCESS,
    DEFAULT_DIRECT_IMAGE_PATH,
    NapariBatchPayload,
    NapariLayerDisplayWork,
    NapariStreamMessageReply,
    NapariWireValue,
    napari_array_summary,
)
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings
from arraypipe.runtime.viewer.viewer_route_component_tracker import ViewerRouteComponentValueTracker
from openhcs.runtime.viewer.viewer_families import NapariViewer
from openhcs.runtime.napari.napari_streaming_handlers import (
    DEFAULT_LAYER_BATCH_DEBOUNCE_DELAY_MS,
    LayerData,
    NapariComponentGroupStore,
    NapariNativeWindowPresentation,
    NapariStreamLayerItem,
)
from polystore.streaming.receivers.napari import NapariBatchProcessor
from openhcs.application import OpenHCS

# Optional napari import - this module should only be imported if napari is available
try:
    import napari
except ImportError:
    napari = None

if napari is None:
    raise ImportError(
        "napari is required for NapariStreamVisualizer. "
        "Install it with: pip install 'openhcs[viz]' or pip install napari"
    )


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariAcceptedStreamBatch:
    """Immutable transport-to-Qt handoff for one accepted stream batch."""

    payload: NapariBatchPayload
    items: tuple[tuple[NapariImagePayload, LayerData], ...]

    def dispatch_to(self, server: NapariViewerServer) -> None:
        """Apply copied payloads to viewer state on the Qt thread."""

        if self.payload.store:
            server.component_name_metadata.merge(self.payload)
            logger.info(
                "🔬 NAPARI PROCESS: Updated component metadata: %s",
                list(self.payload),
            )

        for payload, data in self.items:
            settlement = server.layer_route_state.request_settlement(requested=False)
            with settlement.intake_item():
                server._process_loaded_image(payload, data)


class NapariStreamMessageHandler(MessageTypeRegistryMixin, metaclass=AutoRegisterMeta):
    """Registered handler for one Napari stream message type."""

    @classmethod
    def for_message_type(
        cls,
        message_type: ViewerBatchMessageType,
    ) -> NapariStreamMessageHandler:
        if message_type not in cls.__registry__:
            raise ValueError(
                f"Napari stream messages must be registered message types, got {message_type!r}."
            )
        return cls.__registry__[message_type]()

    @abstractmethod
    def accept(
        self,
        server: NapariViewerServer,
        data: Mapping[str, NapariWireValue],
    ) -> NapariAcceptedStreamBatch:
        """Copy one decoded stream message into receiver-owned memory."""


class NapariViewerServer(
    ViewerServerPort,
    ApplicationViewerServerABC,
):
    """
    ZMQ server for Napari viewer that receives images from clients.

    Inherits from ZMQServer ABC to get ping/pong, port management, etc.
    Uses a REP socket so each streamed payload retains acknowledgement semantics.
    """

    _server_type = NapariViewer.wire_value

    control_actions = NapariControlAction
    viewer_display_name = "Napari"

    @property
    def has_viewer(self) -> bool:
        return self.viewer is not None

    def shut_down_after_reply(self) -> None:
        logger.info("🔬 NAPARI SERVER: shutdown requested, closing viewer")
        self.request_shutdown()
        if self.viewer is not None:
            QTimer.singleShot(100, self.viewer.close)

    def settle_progress(self) -> ViewerSettleProgress:
        return self.display_pipeline.settlement_progress()

    def settle_progress_on_transport_thread(self) -> ViewerSettleProgress:
        with self.layer_route_state.mutation_boundary():
            return self.layer_route_state.request_settlement().progress()

    def settle_failure_message(self) -> str | None:
        return self.layer_route_state.update_failure_message()

    def settle_unavailable_message(self) -> str | None:
        if self.transport_failure is not None:
            return f"Viewer transport failed before settlement: {self.transport_failure}"
        if self.viewer is None:
            return "Napari viewer is not available."
        return None

    def __init__(self, request: NapariViewerServerRequest):
        """
        Initialize Napari viewer server.

        Args:
            request: Typed Napari server construction request.
        """
        # Initialize with REP socket for receiving images (synchronous request/reply)
        # REP socket forces workers to wait for acknowledgment before closing shared memory
        super().__init__(
            request.port,
            viewer_type=NapariViewer.wire_value,
            host=request.process_launch.listen_host,
            log_file_path=request.log_file_path,
            data_socket_type=zmq.REP,
            transport_mode=request.transport_mode,
            config=OPENHCS_ZMQ_CONFIG,
        )
        # Advertise the endpoint application identity on every heartbeat so
        # clients can reject stale viewer endpoints before dispatch.
        self.application = OpenHCS.endpoint_application()
        self.napari_window_title = request.viewer_title
        self.replace_layers = request.replace_layers
        self.process_launch = request.process_launch
        self.viewer = None
        self.result_selection_surface: NapariResultSelectionSurface | None = None
        self.layer_route_state = NapariLayerRouteStateStore.empty()
        self.component_groups = NapariComponentGroupStore()
        self.component_name_metadata = ViewerComponentNameMetadata.empty()

        self.component_values = ViewerRouteComponentValueTracker()
        # Debouncing + locking for layer updates to prevent race conditions
        self.layer_update_lock = threading.Lock()  # Prevent concurrent updates
        self.layer_batch_debounce_delay_ms = DEFAULT_LAYER_BATCH_DEBOUNCE_DELAY_MS
        self._batch_processors: dict[str, NapariBatchProcessor] = {}
        self._batch_processors_lock = threading.Lock()
        self.display_pipeline = NapariLayerDisplayPipeline(self)
        self.result_selection_controller = NapariResultSelectionController(self)
        self.accepted_stream_batches: queue.Queue[NapariAcceptedStreamBatch] = (
            queue.Queue()
        )
        self.accepted_control_requests: queue.Queue[NapariAcceptedControlRequest] = (
            queue.Queue()
        )
        self.data_transport_pump = NapariDataTransportPump(self)
        self.control_transport_pump = NapariControlTransportPump(self)
        self.transport_failure: Exception | None = None

        # Ack socket handled by StreamingVisualizerServer

    def raise_result_selection_surface(self) -> None:
        """Make the authoritative ROI table and Napari window prominent."""

        surface = self.require_result_selection_surface()
        surface.dock.show()
        surface.dock.raise_()
        NapariNativeWindowPresentation(surface.dock.window()).focus()

    def bind_result_selection_layer(self, layer: object) -> None:
        """Bind native selection behavior to one authoritative streamed layer."""

        self.result_selection_controller.for_layer(layer).bind()
        surface = self.require_result_selection_surface()
        surface.manager.connect_layer(layer)
        surface.dock.show()

    def require_result_selection_surface(self) -> NapariResultSelectionSurface:
        """Mount and return the one first-party native ROI selection surface."""

        if self.viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        if self.result_selection_surface is None:

            manager = QRoiManager(self.viewer)
            dock = self.viewer.window.add_dock_widget(
                manager,
                name="OpenHCS ROI Manager",
                area="bottom",
                add_vertical_stretch=False,
            )
            self.result_selection_surface = NapariResultSelectionSurface(
                dock=dock,
                manager=manager,
            )
            surface = self.result_selection_surface
            dock.destroyed.connect(partial(self._result_selection_dock_destroyed, surface))
            manager.about_to_destroy.connect(partial(self._result_selection_manager_retiring, surface))
            manager.destroyed.connect(partial(self._result_selection_manager_destroyed, surface))
            _install_result_selection_toolbar(surface, self.result_selection_controller)
        return self.result_selection_surface

    def _result_selection_dock_destroyed(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Retire this mount, including Napari's detached inner widget."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        surface.manager.close()
        surface.manager.deleteLater()

    def _result_selection_manager_retiring(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Detach the mount before its inner QWidget's deferred destruction."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        self.viewer.window.remove_dock_widget(surface.dock)

    def _result_selection_manager_destroyed(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Retire immediate native deletion without touching the dying widget."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        # The dock still lives. Give Qt ownership of this callback so window
        # teardown cancels it, and detach only after QWidget destruction returns.
        timer = QTimer(surface.dock)
        timer.setSingleShot(True)
        timer.timeout.connect(partial(self.viewer.window.remove_dock_widget, surface.dock))
        timer.start(0)

    def start(self) -> None:
        """Bind each ZMQ endpoint in its dedicated socket-owner thread."""

        with self._lock:
            if self._running:
                return
            self._running = True

        try:
            self.control_transport_pump.start()
            self.data_transport_pump.start()
        except Exception:
            self.stop()
            raise
        logger.info(
            "ZMQ Server started on %s (REP), control %s",
            self.data_transport_url(),
            self.control_transport_url(),
        )

    def stop(self) -> None:
        """Stop each socket from the same thread that created it."""

        with self._lock:
            self._running = False
        self.data_transport_pump.stop()
        self.control_transport_pump.stop()
        with self._lock:
            if self.transport_mode is TransportMode.IPC:
                remove_ipc_socket(self.port, self.config)
                remove_ipc_socket(self.control_port, self.config)
        logger.info("ZMQ Server stopped")

    def record_transport_failure(self, error: Exception) -> None:
        """Retain a terminal intake failure for control-plane diagnostics."""

        self.transport_failure = error

    def require_viewer(self):
        """Resolve native availability at its original lifecycle owner."""
        if self.viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        return self.viewer

    def request_shutdown(self) -> None:
        """Stop accepting display work and cancel every deferred layer update."""

        super().request_shutdown()
        pending_updates = self.layer_route_state.drain_pending_updates()
        self.display_pipeline.clear_display_work()
        if pending_updates:
            logger.info(
                "🔬 NAPARI SERVER: Cancelled %d pending layer update(s) for shutdown",
                len(pending_updates),
            )

    def display_layer_batch(
        self,
        *,
        layer_key: str,
        items: list[NapariStreamLayerItem],
        display_payload: NapariPendingLayerUpdate,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> NapariLayerDisplayWork:
        """Display one debounced batch through the composed display pipeline."""
        return self.display_pipeline.display_layer_batch(
            layer_key=layer_key,
            items=items,
            display_payload=display_payload,
            component_names_metadata=component_names_metadata,
        )

    def clear_stream_state(self) -> None:
        """Cancel intake work without orphaning inspectable mounted payloads.

        A pipeline execution is not a native-layer removal. Mounted raw and
        previous-result routes retain the data and domains that their controls
        inspect; unmounted intake belongs only to the cancelled stream cycle.
        """
        self.layer_route_state.reset_settlement()
        pending_updates = self.layer_route_state.drain_pending_updates()
        self.display_pipeline.clear_display_work()
        if pending_updates:
            logger.info(
                "🔬 NAPARI SERVER: Cancelled %d pending layer update(s) before "
                "clearing stream state",
                len(pending_updates),
            )
        coordinator = NapariComponentAwareDisplayCoordinator(self)
        if self.viewer is not None:
            coordinator.reconcile_deleted_layers()
        retained_routes = frozenset(self.layer_route_state.layers)
        for route_key in tuple(
            self.layer_route_state.layer_titles.keys()
            | self.component_groups.groups.keys()
        ):
            if route_key not in retained_routes:
                coordinator.purge_route(route_key)
        self.component_values.retain_routes(retained_routes)
        self.display_pipeline.reconcile_mounted_axis_projections(rematerialize=True)
        if not retained_routes:
            self.component_name_metadata.clear()
        self.layer_route_state.clear_update_errors()
        with self._batch_processors_lock:
            self._batch_processors.clear()

    def get_or_create_batch_processor(self, layer_key: str) -> NapariBatchProcessor:
        with self._batch_processors_lock:
            if layer_key not in self._batch_processors:
                self._batch_processors[layer_key] = NapariBatchProcessor(
                    napari_server=self,
                )
                logger.info(
                    "NapariViewerServer: Created batch processor for layer '%s'",
                    layer_key,
                )
            return self._batch_processors[layer_key]

    def purge_batch_processor(self, layer_key: str) -> None:
        with self._batch_processors_lock:
            self._batch_processors.pop(layer_key, None)

    def display_image(self, image_data: np.ndarray, metadata: ComponentMap) -> None:
        """Display a single image payload (best-effort helper)."""
        image_info = {
            ViewerWireField.PATH.value: DEFAULT_DIRECT_IMAGE_PATH,
            ViewerWireField.DATA.value: image_data,
            ViewerWireField.SHAPE.value: image_data.shape,
            ViewerWireField.DTYPE.value: image_data.dtype,
            ViewerWireField.METADATA.value: metadata,
            ViewerWireField.PRODUCER_IDENTITY.value: StreamProducerIdentity.fixed_output(
                FixedStreamProducerIdentityKind.DIRECT,
                "direct_image",
            ).to_payload(),
        }
        self._process_single_image(
            image_info,
            ViewerComponentAxisSemanticsFactory.empty(),
            NapariDisplaySettings(),
        )

    def accept_stream_message(self, message: bytes) -> NapariStreamMessageReply:
        """Copy one wire batch and enqueue it before acknowledging ownership."""

        msg_type: ViewerBatchMessageType | None = None
        try:
            data = json.loads(message.decode("utf-8"))
            msg_type = ViewerBatchMessageType(
                str(
                    PayloadMap(data, "Napari message").required(
                        ViewerBatchWireField.TYPE
                    )
                )
            )
            accepted_batch = NapariStreamMessageHandler.for_message_type(
                msg_type
            ).accept(self, data)
            # Record certifies ownership, not display completion. Invalidate a
            # prior terminal settlement before acknowledging this new work.
            with self.layer_route_state.mutation_boundary():
                self.layer_route_state.reset_settlement(accepting_stream=True)
                self.layer_route_state.request_settlement(requested=False)
                self.accepted_stream_batches.put(accepted_batch)
            return NapariStreamMessageReply.success(msg_type)
        except Exception as error:
            logger.error(
                "🔬 NAPARI PROCESS: Failed to accept stream message: %s",
                error,
                exc_info=True,
            )
            return NapariStreamMessageReply.failure(msg_type, str(error))

    def process_accepted_stream_messages(self) -> int:
        """Drain receiver-owned batches into viewer state on the Qt thread."""

        processed_count = 0
        while True:
            try:
                accepted_batch = self.accepted_stream_batches.get_nowait()
            except queue.Empty:
                return processed_count
            try:
                accepted_batch.dispatch_to(self)
            except Exception as error:
                self.layer_route_state.record_unrouted_update_error(error)
                logger.exception("Failed to project accepted Napari batch metadata")
            processed_count += 1

    def process_messages(self) -> None:
        """Drain control actions whose registered owners require the Qt thread."""

        # The transport only admits the cycle. This Qt service binds route
        # updates and stops their timers after the accepted intake barrier.
        progress = self.layer_route_state.existing_settlement_progress(requested_only=True)
        if progress is not None:
            progress.phase.advance_settlement_progress(self.display_pipeline)
        while True:
            try:
                request = self.accepted_control_requests.get_nowait()
            except queue.Empty:
                return
            request.dispatch_to(self)

    def _accept_single_image(
        self,
        image_info: Mapping[str, NapariWireValue],
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> tuple[NapariImagePayload, LayerData]:
        """Materialize one payload without reading or mutating Qt state."""

        payload = NapariImagePayload.from_payload(
            image_info,
            layer_axis_projection_semantics,
            display_config,
        )
        loaded_data = load_napari_payload_data(payload)
        return payload, loaded_data

    def _process_single_image(
        self,
        image_info: Mapping[str, NapariWireValue],
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> None:
        """Materialize and display one direct payload on the Qt thread."""

        self._process_loaded_image(
            *self._accept_single_image(
                image_info,
                layer_axis_projection_semantics,
                display_config,
            )
        )

    def _process_loaded_image(
        self,
        payload: NapariImagePayload,
        data: LayerData,
    ) -> None:
        """Route one receiver-owned payload into deferred Napari display."""

        payload_address = payload.address
        logger.info(
            f"🔍 NAPARI PROCESS: Received {payload_address.stream_layer_data_type} with metadata: {payload_address.components} (path: {payload_address.path})"
        )

        try:
            if isinstance(data, np.ndarray):
                logger.info(
                    "🔬 STREAM RECEIVE: path=%s components=%s %s",
                    payload_address.path,
                    payload_address.components,
                    napari_array_summary(data),
                )
            NapariComponentAwareDisplayCoordinator(self).display(
                data=data,
                stream_layer_context=payload,
            )
            self.send_ack(payload.transfer, status=_ACK_SUCCESS)

        except Exception as e:
            self.layer_route_state.record_unrouted_update_error(e)
            logger.error(
                f"🔬 NAPARI PROCESS: Failed to process {payload_address.stream_layer_data_type} {payload_address.path}: {e}",
                exc_info=True,
            )
            self.send_ack(payload.transfer, status=_ACK_ERROR, error=str(e))

    def has_pending_stream_batches(self) -> bool:
        return not self.accepted_stream_batches.empty()

    def preserve_result_selection(self, route_key: str) -> AbstractContextManager[None]:
        return self.result_selection_controller.preserve_selection(route_key)

    def connect_active_layer_selection_observers(
        self,
        surface: NapariResultSelectionSurface,
        *callbacks: Callable[[], None],
    ) -> None:
        """Connect active-layer selection observers when the viewer is available."""
        if self.viewer is not None:
            for callback in callbacks:
                surface.connect_event(
                    self.viewer.layers.selection.events.active, callback
                )

    def require_available(self) -> NapariViewerServer:
        """Return this server when its managed Napari viewer is still available."""
        if self.viewer is None:
            raise RuntimeError("The managed OpenHCS viewer is no longer available.")
        return self

    def require_2d_native_yx_viewer(self) -> napari.Viewer:
        """Return the active native 2D YX Napari viewer or raise when incompatible."""
        if self.viewer is None or self.viewer.dims.ndisplay != 2:
            raise ValueError("Measurement requires an available 2D viewer.")
        if set(self.viewer.dims.displayed) != set(
            range(self.viewer.dims.ndim - 2, self.viewer.dims.ndim)
        ):
            raise ValueError(
                "Measurement requires the native YX spatial display axes."
            )
        return self.viewer
