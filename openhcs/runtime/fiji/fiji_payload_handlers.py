from __future__ import annotations

import logging
import time
from dataclasses import dataclass, field
from typing import ClassVar

from arraypipe.config.streaming_config_factory import ViewerProcessLaunchConfig
from polystore.streaming_constants import StreamingDataType
from zmqruntime.config import TransportMode, ZMQConfig
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_batch_dispatch import (
    FijiPayloadHandler,
    FijiPayloadHandlerRequest,
)
from openhcs.runtime.fiji.fiji_batch_settlement import FijiRoiManagerProvider
from openhcs.runtime.fiji.fiji_viewer_server import FijiViewerServer
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiImagePayload,
    FijiViewerServerLaunchConfig,
)
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings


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
    roi_manager_provider: FijiRoiManagerProvider = field(
        default_factory=FijiRoiManagerProvider
    )

    def handle(self, request: FijiPayloadHandlerRequest) -> None:
        from pathlib import Path

        import scyjava as sj
        from polystore.roi_converters import FijiROIConverter

        roi_manager = self.roi_manager_provider.manager()
        group_id = request.server.windows.state_for(request.window_key).group_id(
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
                self.roi_manager_provider.add_rois(roi_manager, java_rois)
                request.notify_work_unit_completed()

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
