from __future__ import annotations

import pickle
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping

import zmq
from arraypipe.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from arraypipe.runtime.viewer.viewer_control_protocol import (
    ApplicationViewerControlMessageType,
    ViewerControlMessageRequest,
    ViewerRuntimeEndpoint,
)
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlMessageType,
    ViewerControlResponseField,
)
from python_introspect import JsonObject
from zmqruntime.client import EndpointShutdownMode, EndpointShutdownResult, ZMQClient

from openhcs.agent.dto.viewer import (
    ViewerWindowCloseRequest,
    ViewerWindowImageIntensityRequest,
    ViewerWindowIntensityWindowRequest,
    ViewerWindowLayerIsolationRequest,
    ViewerWindowNavigationRequest,
    ViewerWindowPayloadRequest,
    ViewerWindowPolylineMeasurementRequest,
    ViewerWindowPresentationRequest,
    ViewerWindowRegionMeasurementRequest,
    ViewerWindowSnapshotRequest,
    ViewerWindowStateRequest,
)
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG


class ViewerWindowGatewayABC(ABC):
    """Transport boundary for interacting with running viewer windows."""

    @abstractmethod
    def snapshot_window(self, request: ViewerWindowSnapshotRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def window_state(self, request: ViewerWindowStateRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def window_payloads(self, request: ViewerWindowPayloadRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def image_intensity(self, request: ViewerWindowImageIntensityRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def presentation_control(self, request: ViewerWindowPresentationRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def navigate_window(self, request: ViewerWindowNavigationRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def isolate_layers(self, request: ViewerWindowLayerIsolationRequest) -> JsonObject:
        raise NotImplementedError

    @abstractmethod
    def close_window(self, request: ViewerWindowCloseRequest) -> EndpointShutdownResult:
        """Close the exact viewer endpoint and prove process termination."""

    def measure_polyline(
        self, request: ViewerWindowPolylineMeasurementRequest
    ) -> JsonObject:
        raise NotImplementedError

    def measure_region(
        self, request: ViewerWindowRegionMeasurementRequest
    ) -> JsonObject:
        raise NotImplementedError

    def apply_intensity_window(
        self,
        request: ViewerWindowIntensityWindowRequest,
    ) -> JsonObject:
        raise NotImplementedError


class ZMQViewerWindowGateway(ViewerWindowGatewayABC):
    """Viewer gateway backed by the existing ZMQ control socket."""

    def __init__(
        self, context_factory: Callable[[], zmq.Context] = zmq.Context
    ) -> None:
        self._context_factory = context_factory

    def snapshot_window(self, request: ViewerWindowSnapshotRequest) -> JsonObject:
        request = request.start_operation()
        message = {
            ViewerControlResponseField.TYPE.value: ViewerControlMessageType.SCREENSHOT.value,
            ViewerControlResponseField.PAYLOAD.value: request,
        }
        return self._send_control_message(request, message)

    def window_state(self, request: ViewerWindowStateRequest) -> JsonObject:
        message: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: ViewerControlMessageType.STATE.value,
            ViewerControlResponseField.PAYLOAD.value: request.state_controls,
        }
        return self._send_control_message(request, message)

    def window_payloads(self, request: ViewerWindowPayloadRequest) -> JsonObject:
        message: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: ViewerControlMessageType.PAYLOADS.value,
            ViewerControlResponseField.PAYLOAD.value: request.payload_projection,
        }
        return self._send_control_message(request, message)

    def image_intensity(self, request: ViewerWindowImageIntensityRequest) -> JsonObject:
        return self._send_control_message(
            request,
            {
                ViewerControlResponseField.TYPE.value: ViewerControlMessageType.IMAGE_INTENSITY.value,
                ViewerControlResponseField.PAYLOAD.value: request.intensity,
            },
        )

    def presentation_control(self, request: ViewerWindowPresentationRequest) -> JsonObject:
        request = request.start_operation()
        return self._send_control_message(
            request,
            {
                ViewerControlResponseField.TYPE.value: request.message_type,
                ViewerControlResponseField.PAYLOAD.value: request.control_payload,
            },
        )

    def navigate_window(self, request: ViewerWindowNavigationRequest) -> JsonObject:
        message: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: ViewerControlMessageType.NAVIGATE.value,
            ViewerControlResponseField.PAYLOAD.value: request.navigation,
        }
        return self._send_control_message(request, message)

    def isolate_layers(self, request: ViewerWindowLayerIsolationRequest) -> JsonObject:
        message: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: (
                ViewerControlMessageType.ISOLATE_LAYERS.value
            ),
            ViewerControlResponseField.PAYLOAD.value: request.isolation,
        }
        return self._send_control_message(request, message)

    def close_window(self, request: ViewerWindowCloseRequest) -> EndpointShutdownResult:
        return ZMQClient.shutdown_endpoint_on_port(
            port=request.connection.require_port("Viewer close"),
            mode=EndpointShutdownMode.FORCE,
            timeout=request.timeout_ms / 1000.0,
            transport_mode=request.connection.transport_mode,
            host=request.connection.host,
            config=OPENHCS_ZMQ_CONFIG,
        )

    def apply_intensity_window(
        self,
        request: ViewerWindowIntensityWindowRequest,
    ) -> JsonObject:
        message: dict[str, object] = {
            ViewerControlResponseField.TYPE: (
                ViewerControlMessageType.APPLY_INTENSITY_WINDOW.value
            ),
            ViewerControlResponseField.PAYLOAD.value: request.intensity_window,
        }
        return self._send_control_message(request, message)

    def measure_polyline(
        self, request: ViewerWindowPolylineMeasurementRequest
    ) -> JsonObject:
        return self._send_control_message(
            request,
            {
                ViewerControlResponseField.TYPE.value: ApplicationViewerControlMessageType.MEASURE_POLYLINE.value,
                ViewerControlResponseField.PAYLOAD.value: request.measurement,
            },
        )

    def measure_region(
        self, request: ViewerWindowRegionMeasurementRequest
    ) -> JsonObject:
        return self._send_control_message(
            request,
            {
                ViewerControlResponseField.TYPE.value: ApplicationViewerControlMessageType.MEASURE_REGION.value,
                ViewerControlResponseField.PAYLOAD.value: request.measurement,
            },
        )

    def _send_control_message(
        self,
        request: ViewerWindowControlRequest,
        message: Mapping[str, object],
    ) -> JsonObject:
        deadline = request.control_deadline()
        connection = request.connection
        control_url = connection.zmq_control_url(OPENHCS_ZMQ_CONFIG)
        context = self._context_factory()
        socket = context.socket(zmq.REQ)
        socket.setsockopt(zmq.LINGER, 0)
        socket.setsockopt(zmq.RCVTIMEO, request.timeout_ms)
        socket.setsockopt(zmq.SNDTIMEO, request.timeout_ms)
        poller = zmq.Poller()
        try:
            socket.connect(control_url)
            wire_request = ViewerControlMessageRequest(
                endpoint=ViewerRuntimeEndpoint(
                    transport=connection.transport_endpoint(OPENHCS_ZMQ_CONFIG),
                    config=OPENHCS_ZMQ_CONFIG,
                ),
                message_type=message[ViewerControlResponseField.TYPE.value],
                payload=message.get(ViewerControlResponseField.PAYLOAD.value),
                operation_deadline=deadline,
            )
            socket.send(pickle.dumps(wire_request.to_wire_mapping()), flags=zmq.DONTWAIT)
            poller.register(socket, zmq.POLLIN)
            events = dict(poller.poll(deadline.remaining_milliseconds()))
            if events.get(socket) != zmq.POLLIN:
                raise TimeoutError(
                    "Viewer control request timed out after "
                    f"{request.timeout_ms}ms waiting for {control_url}."
                )
            response = pickle.loads(socket.recv(flags=zmq.DONTWAIT))
            deadline.remaining_seconds()
        finally:
            socket.close(linger=0)
            context.destroy(linger=0)
        if not isinstance(response, Mapping):
            raise TypeError(
                f"Viewer control response must be a mapping, got {type(response).__name__}."
            )
        return dict(response)
