from __future__ import annotations

import time
from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import cast

import zmq
from zmqruntime.config import TransportMode, ZMQConfig
from zmqruntime.messages import (
    ControlRequestHeader,
    EndpointApplicationCompatibility,
    PongResponse,
)
from zmqruntime.streaming import StreamingVisualizerServer
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.transport import resolve_transport_mode
from zmqruntime.viewer_protocol import (
    ViewerControlResponseField,
    ViewerTransportEndpoint,
)

from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from openhcs.core.config.streaming_config_factory import ViewerProcessLaunchConfig
from openhcs.core.execution.viewer_contract_types import (
    ViewerControlResponse,
    ViewerSettlePhase,
)
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION

_VIEWER_CONTROL_TRANSPORT_ERRORS: tuple[type[Exception], ...] = (
    zmq.ZMQError,
    OSError,
    TimeoutError,
    RuntimeError,
    ValueError,
    TypeError,
    KeyError,
)


class SettlementRunning(ViewerSettlePhase):
    name = "running"

    @classmethod
    def handle_begin_next(cls, owner):
        owner.require_no_active_route()
        route_key, update = owner.updates[owner.completed_update_count]
        owner.active_route = route_key
        owner.active_route_work_unit_count = 0
        owner.active_route_work_unit_active = False
        return (route_key, update)

    @classmethod
    def require_not_running_for_retirement(cls, *, requested: bool) -> None:
        if requested:
            raise RuntimeError("Cannot retire layers during active settlement.")

    @classmethod
    def require_not_running_for_pending_update(cls) -> None:
        raise RuntimeError(
            "Cannot queue a Napari layer update while settlement is active."
        )

    @classmethod
    def advance_settlement_progress(cls, display_pipeline) -> None:
        display_pipeline.settlement_progress()


class SettlementFailed(ViewerSettlePhase):
    name = "failed"
    failed = True


class ViewerControlField(str, Enum):
    """Application-specific viewer control response payload fields."""

    SNAPSHOT = "snapshot"
    VIEWER = "viewer"
    RESOURCE = "resource"
    WIDTH = "width"
    HEIGHT = "height"
    LAYERS = "layers"
    LAYER_COUNT = "layer_count"
    ACTIVE_DIMENSION_LABEL_ROUTE = "active_dimension_label_route"
    VIEWER_NDIM = "viewer_ndim"
    CURRENT_STEP = "current_step"
    AXIS_LABELS = "axis_labels"
    NATIVE_VIEWPORT = "native_viewport"
    NATIVE_IMAGE_COLOR = "native_image_color"
    NATIVE_WINDOW = "native_window"
    NATIVE_DIMENSIONS = "native_dimensions"
    RETIREMENT = "retirement"
    COMPONENT_GROUP_COUNT = "component_group_count"
    COMPONENT_ITEM_COUNT = "component_item_count"
    PROCESS_LAUNCH = "process_launch"


class OpenHCSViewerControlMessageType(str, Enum):
    """OpenHCS-owned viewer control messages beyond the transport protocol."""

    PROCESS_LAUNCH = "process_launch"
    MEASURE_POLYLINE = "measure_polyline"
    MEASURE_REGION = "measure_region"
    IMAGE_COLOR = "image_color"
    WINDOW_PRESENTATION = "window_presentation"
    RETIRE_LAYERS = "retire_layers"


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerServerLaunchRequest:
    """Shared launch request fields for OpenHCS viewer server processes."""

    port: int
    log_file_path: str | None = None
    transport_mode: TransportMode = TransportMode.IPC
    process_launch: ViewerProcessLaunchConfig = field(
        default_factory=ViewerProcessLaunchConfig
    )


class OpenHCSViewerServerABC(StreamingVisualizerServer):
    """Viewer server whose heartbeat derives OpenHCS application identity."""

    def _create_pong_response(self) -> PongResponse:
        return replace(
            super()._create_pong_response(),
            application=OPENHCS_ENDPOINT_APPLICATION,
        )


@dataclass(frozen=True, slots=True)
class NapariViewerServerRequest(ViewerServerLaunchRequest):
    """Nominal launch request consumed by the Napari viewer server."""

    viewer_title: str
    replace_layers: bool = False


@dataclass(frozen=True, slots=True)
class ViewerRuntimeEndpoint:
    """OpenHCS viewer endpoint projected onto zmqruntime primitives."""

    transport: ViewerTransportEndpoint
    config: ZMQConfig

    @property
    def mode(self) -> TransportMode:
        return resolve_transport_mode(self.transport.transport_mode)

    @property
    def control_port(self) -> int:
        return self.transport.control_port(self.config)

    def data_url(self) -> str:
        return self.transport.data_url(self.config)

    def control_url(self) -> str:
        return self.transport.control_url(self.config)

    def in_use(self) -> bool:
        """Return whether either endpoint in this data/control pair is bound."""

        return bool(self.transport.occupied_ports(self.config))

    def remove_stale_addresses(self) -> tuple[int, ...]:
        """Remove pair addresses proven stale by the transport declaration."""

        return tuple(sorted(self.transport.cleanup_stale_addresses(self.config)))

    def wait_until_released(
        self,
        *,
        timeout: float,
        poll_interval: float = 0.1,
    ) -> bool:
        deadline = time.monotonic() + timeout
        while self.in_use() and time.monotonic() < deadline:
            time.sleep(poll_interval)
        return not self.in_use()

    def ping(
        self,
        *,
        timeout_ms: int,
        require_ready: bool,
    ) -> bool:
        from zmqruntime.transport import ping_control_port

        return ping_control_port(
            self.transport.port,
            self.mode,
            host=self.transport.host,
            config=self.config,
            timeout_ms=timeout_ms,
            require_ready=require_ready,
        )

    def heartbeat(self, *, timeout_ms: int) -> PongResponse | None:
        """Return the endpoint heartbeat without discarding its identity."""

        return self.transport.ping(
            self.config,
            timeout_ms=timeout_ms,
        )

    def application_compatibility(
        self,
        *,
        timeout_ms: int,
        require_ready: bool = True,
    ) -> EndpointApplicationCompatibility:
        """Compare a reachable viewer with the local OpenHCS declaration."""

        heartbeat = self.heartbeat(timeout_ms=timeout_ms)
        if heartbeat is None:
            raise RuntimeError(
                f"Viewer endpoint on port {self.transport.port} did not answer its "
                "compatibility handshake."
            )
        if require_ready and not heartbeat.ready:
            raise RuntimeError(
                f"Viewer endpoint on port {self.transport.port} is not ready."
            )

        return OPENHCS_ENDPOINT_APPLICATION.compatibility_with(heartbeat.application)

    def wait_ready(self, *, timeout: float, require_ready: bool = True) -> bool:
        from zmqruntime.transport import wait_for_server_ready

        return wait_for_server_ready(
            self.transport.port,
            self.mode,
            host=self.transport.host,
            config=self.config,
            timeout=timeout,
            require_ready=require_ready,
        )

    def force_release_addresses(self) -> None:
        """Release both local viewer addresses through their transport owner."""

        self.transport.force_release_local_addresses(self.config)


class ViewerControlPingMode(Enum):
    """Viewer control-port ping policy modes."""

    QUICK = ("quick", 200, False)
    EXISTING_VIEWER = ("existing_viewer", 500, True)

    def __new__(
        cls,
        value: str,
        timeout_ms: int,
        require_ready: bool,
    ) -> ViewerControlPingMode:
        member = object.__new__(cls)
        member._value_ = value
        member.timeout_ms = timeout_ms
        member.require_ready = require_ready
        return member

    def policy(self) -> ViewerControlPingPolicy:
        return ViewerControlPingPolicy(
            timeout_ms=self.timeout_ms,
            require_ready=self.require_ready,
        )


@dataclass(frozen=True, slots=True)
class ViewerControlPingPolicy:
    """Timeout/readiness coordinates for one control ping mode."""

    timeout_ms: int
    require_ready: bool


@dataclass(frozen=True, slots=True)
class ViewerControlPingRequest:
    """Typed control-port ping request for viewer readiness checks."""

    endpoint: ViewerRuntimeEndpoint
    timeout_ms: int = 500
    require_ready: bool = True

    @classmethod
    def from_mode(
        cls,
        *,
        mode: ViewerControlPingMode,
        endpoint: ViewerRuntimeEndpoint,
    ) -> ViewerControlPingRequest:
        policy = mode.policy()
        return cls(
            endpoint=endpoint,
            timeout_ms=policy.timeout_ms,
            require_ready=policy.require_ready,
        )


@dataclass(frozen=True, slots=True)
class ViewerControlMessageRequest:
    """Typed REQ/REP control-message request shared by viewer visualizers."""

    endpoint: ViewerRuntimeEndpoint
    message_type: str
    payload: object | None = None
    timeout: float = 2.0
    operation_deadline: OperationDeadline | None = None

    def __post_init__(self) -> None:
        if not self.message_type:
            raise ValueError("Viewer control message_type must be a non-empty string.")
        if self.timeout <= 0:
            raise ValueError("Viewer control timeout must be positive.")

    def to_wire_mapping(self, *, deadline: OperationDeadline | None = None) -> dict[str, object]:
        """Project this typed request to primitive wire fields at send."""

        request: dict[str, object] = {
            ViewerControlResponseField.TYPE.value: self.message_type
        }
        if self.payload is not None:
            # Full snapshot/retirement carriers contain a sender-local clock.
            # Their enclosing budget is accepted once from the envelope below.
            request[ViewerControlResponseField.PAYLOAD.value] = (
                ViewerWindowControlRequest.strip_wire_deadline(self.payload)
            )
        deadline = deadline or self.operation_deadline or OperationDeadline.after_milliseconds(
            max(1, int(self.timeout * 1000)), operation="viewer control request",
        )
        return ControlRequestHeader.with_observation_budget(request, deadline)

    def send(self) -> ViewerControlResponse:
        import pickle

        import zmq

        context = None
        socket = None
        try:
            deadline = self.operation_deadline or OperationDeadline.after_milliseconds(
                max(1, int(self.timeout * 1000)), operation="viewer control request",
            )
            context = zmq.Context()
            socket = context.socket(zmq.REQ)
            socket.setsockopt(zmq.LINGER, 0)
            socket.setsockopt(zmq.SNDTIMEO, deadline.remaining_milliseconds())
            socket.connect(self.endpoint.control_url())
            socket.send(pickle.dumps(self.to_wire_mapping(deadline=deadline)))
            socket.setsockopt(zmq.RCVTIMEO, deadline.remaining_milliseconds())
            payload = pickle.loads(socket.recv())
            deadline.remaining_seconds()
            if not isinstance(payload, Mapping):
                raise TypeError(
                    "Viewer control response must be a mapping, "
                    f"got {type(payload).__name__}."
                )
            return ViewerControlResponse(cast(Mapping[str, object], payload))
        finally:
            if socket is not None:
                socket.close()
            if context is not None:
                context.term()
