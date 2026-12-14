"""Dedicated ZMQ socket transport pumps for NapariViewerServer."""

from __future__ import annotations

import logging
import pickle
import queue
import threading
from abc import ABC, abstractmethod
from collections.abc import Mapping
from typing import ClassVar

import zmq
from arraypipe.runtime.viewer.viewer_protocol import ViewerControlResponseField
from zmqruntime.messages import ControlMessageType

from openhcs.runtime.napari.napari_control_action_base import (
    NapariAcceptedControlRequest,
    NapariControlAction,
)
from openhcs.runtime.napari.napari_viewer_models import NapariStreamMessageReply


logger = logging.getLogger(__name__)


class NapariTransportServerHost(ABC):
    """Nominal host contract consumed by dedicated Napari ZMQ transport pumps."""

    port: int
    control_port: int
    accepted_control_requests: queue.Queue[NapariAcceptedControlRequest]

    @abstractmethod
    def is_running(self) -> bool: ...

    @abstractmethod
    def record_transport_failure(self, error: Exception) -> None: ...

    @abstractmethod
    def bind_data_socket(self, context: zmq.Context) -> zmq.Socket: ...

    @abstractmethod
    def bind_control_socket(self, context: zmq.Context) -> zmq.Socket: ...

    @abstractmethod
    def data_transport_url(self) -> str: ...

    @abstractmethod
    def control_transport_url(self) -> str: ...

    @abstractmethod
    def accept_stream_message(self, message: bytes) -> NapariStreamMessageReply: ...

    @abstractmethod
    def serialize_control_response(self, response: object) -> bytes: ...

    @abstractmethod
    def control_error_response(self, error: Exception) -> object: ...

    @abstractmethod
    def control_response_payload(self, message: Mapping[str, object]) -> bytes: ...


class _NapariTransportPump(ABC):
    """Dedicated ZMQ socket owner thread serving one Napari endpoint."""

    _transport_role: ClassVar[str]

    def __init__(self, server: NapariTransportServerHost) -> None:
        self.server = server
        self._stop_event = threading.Event()
        self._ready_event = threading.Event()
        self._thread: threading.Thread | None = None
        self._startup_error: Exception | None = None

    @abstractmethod
    def _port(self) -> int:
        """Return the endpoint port bound by this transport pump."""

    @abstractmethod
    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        """Bind and return the ZMQ socket owned by this transport thread."""

    @abstractmethod
    def _transport_url(self) -> str:
        """Return the diagnostic transport URL for this endpoint."""

    @abstractmethod
    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        """Receive one inbound message and send its reply on this socket."""

    def start(self) -> None:
        """Bind and serve this endpoint from its dedicated owner thread."""

        role = self._transport_role
        port = self._port()
        if self._thread is not None:
            raise RuntimeError(f"Napari {role} transport pump is already started.")
        self._stop_event.clear()
        self._ready_event.clear()
        self._startup_error = None
        self._thread = threading.Thread(
            target=self._serve,
            name=f"napari-{role}-transport-{port}",
            daemon=True,
        )
        self._thread.start()
        if not self._ready_event.wait(timeout=10.0):
            raise TimeoutError(
                f"Napari {role} transport failed to bind port {port}."
            )
        if self._startup_error is not None:
            raise RuntimeError(
                f"Napari {role} transport failed to start on port {port}."
            ) from self._startup_error

    def stop(self) -> None:
        """Stop intake and wait for the socket-owning thread to release it."""

        self._stop_event.set()
        thread = self._thread
        if thread is not None and thread is not threading.current_thread():
            thread.join(timeout=5.0)
            if thread.is_alive():
                logger.warning(
                    "Napari %s transport thread on port %s did not stop promptly",
                    self._transport_role,
                    self._port(),
                )
        self._thread = None

    def _serve(self) -> None:
        role_title = self._transport_role.capitalize()
        context = zmq.Context()
        socket = None
        try:
            socket = self._bind_socket(context)
            poller = zmq.Poller()
            poller.register(socket, zmq.POLLIN)
            self._ready_event.set()
            logger.info(
                "🔬 NAPARI PROCESS: %s transport pump bound %s",
                role_title,
                self._transport_url(),
            )
            while not self._stop_event.is_set() and self.server.is_running():
                if socket not in dict(poller.poll(timeout=50)):
                    continue
                self._handle_socket_message(socket)
        except Exception as error:
            if not self._ready_event.is_set():
                self._startup_error = error
                self._ready_event.set()
            elif not self._stop_event.is_set():
                logger.exception(
                    "🔬 NAPARI PROCESS: %s transport pump failed",
                    role_title,
                )
                self.server.record_transport_failure(error)
        finally:
            if socket is not None:
                socket.close(linger=0)
            context.term()


class NapariDataTransportPump(_NapariTransportPump):
    """Socket-owning stream intake that never waits for Qt rendering."""

    _transport_role: ClassVar[str] = "data"

    def _port(self) -> int:
        return self.server.port

    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        return self.server.bind_data_socket(context)

    def _transport_url(self) -> str:
        return self.server.data_transport_url()

    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        message = socket.recv()
        reply = self.server.accept_stream_message(message)
        socket.send_json(reply.to_wire_mapping())


class NapariControlTransportPump(_NapariTransportPump):
    """Socket owner that keeps typed settlement observable while Qt renders."""

    _transport_role: ClassVar[str] = "control"

    def _port(self) -> int:
        return self.server.control_port

    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        return self.server.bind_control_socket(context)

    def _transport_url(self) -> str:
        return self.server.control_transport_url()

    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        payload = self._response_payload(socket.recv())
        socket.send(payload)

    def _response_payload(self, request_payload: bytes) -> bytes:
        """Dispatch a control request to its declared thread owner."""

        try:
            message = pickle.loads(request_payload)
            if not isinstance(message, Mapping):
                raise TypeError("Napari control request must decode to a mapping.")
        except (pickle.PickleError, EOFError, LookupError, TypeError, ValueError) as error:
            return self.server.serialize_control_response(
                self.server.control_error_response(error)
            )

        msg_type = message.get(ViewerControlResponseField.TYPE.value)
        if msg_type == ControlMessageType.PING.value:
            return self.server.control_response_payload(message)
        try:
            action = NapariControlAction.for_message_type(
                msg_type if isinstance(msg_type, str) else None
            )
            request = NapariAcceptedControlRequest.from_wire_mapping(message)
            action.validate_request(request)
            transport_response = action.transport_thread_response(self.server, request.message)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return self.server.serialize_control_response(
                self.server.control_error_response(error)
            )
        if transport_response is not None:
            return self.server.serialize_control_response(transport_response)

        self.server.accepted_control_requests.put(request)
        return request.observe(self.server, self._stop_event)
