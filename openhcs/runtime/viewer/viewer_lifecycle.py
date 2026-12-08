from __future__ import annotations

import logging
import subprocess
import time
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from enum import Enum
from pathlib import Path
from typing import ClassVar, cast

import zmq
from metaclass_registry import AutoRegisterMeta
from zmqruntime.client import EndpointProcessGroup, endpoint_process
from zmqruntime.config import TransportMode, ZMQConfig
from zmqruntime.messages import (
    ControlMessageType,
    ControlRequestHeader,
    EndpointApplicationCompatibility,
    EndpointApplicationCompatibilityError,
    PongResponse,
)
from zmqruntime.streaming import StreamingVisualizerServer, VisualizerProcessManager
from zmqruntime.timeouts import OperationDeadline
from zmqruntime.transport import resolve_transport_mode
from zmqruntime.viewer_protocol import (
    ViewerControlMessageType,
    ViewerControlResponseField,
    ViewerTransportEndpoint,
)

from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest
from openhcs.core.config.streaming_config_declarations import ViewerFamily
from openhcs.core.config.streaming_config_factory import (
    StreamingViewerRuntimeConfig,
    ViewerProcessLaunchConfig,
)
from openhcs.core.execution.execution_visualizer import ExecutionVisualizerABC
from openhcs.runtime.viewer.viewer_contract_types import (
    ViewerControlResponse,
    ViewerPersistenceMode,
    ViewerSettlePhase,
    ViewerSettleProgress,
)
from openhcs.runtime.viewer.viewer_controls import ViewerStateControlOptions
from openhcs.runtime.viewer.viewer_launch import (
    DetachedViewerLaunchRequest,
    DetachedViewerPythonArguments,
    DetachedViewerServerEntrypointSpec,
    ViewerLaunchContext,
)
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION

logger = logging.getLogger(__name__)


_VIEWER_CONTROL_TRANSPORT_ERRORS: tuple[type[Exception], ...] = (
    zmq.ZMQError,
    OSError,
    TimeoutError,
    RuntimeError,
    ValueError,
    TypeError,
    KeyError,
)


_EXECUTION_OWNED_VIEWER_PROCESSES = EndpointProcessGroup()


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


def viewer_lifecycle_registry_key(
    name: str,
    cls: type,
) -> str:
    """Derive the lifecycle registry key from the declared detached entrypoint."""
    del name
    try:
        entrypoint = cast(
            DetachedViewerServerEntrypointSpec,
            cls.detached_server_entrypoint,
        )
    except AttributeError as exc:
        raise TypeError(
            f"{cls.__name__} must declare detached_server_entrypoint to register "
            "as a managed viewer lifecycle."
        ) from exc
    return entrypoint.viewer_family.wire_value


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


class ViewerLifecycle(ABC):
    """Who holds a managed viewer right now; each holder is a subclass."""

    @classmethod
    @abstractmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        """Whether the viewer still runs; stops the viewer when it does not."""

    @classmethod
    def launch_detached_if_stopped(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Start the detached viewer only when currently stopped."""
        logger.warning("%s viewer is already running.", viewer.viewer_process_label)

    @classmethod
    def _rollback_unregistered_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Clean up an unregistered viewer after failed bootstrap."""
        if viewer.has_process:
            viewer.force_stop()
            return
        viewer.lifecycle = ViewerStopped

    @classmethod
    def rollback_failed_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        """Discard only resources owned by an incomplete bootstrap attempt."""

        from zmqruntime import ViewerStateManager

        manager = ViewerStateManager.get_instance()
        port = viewer.required_port
        if manager.get_viewer(viewer.viewer_family.wire_value, port) is viewer:
            manager.release_viewer(
                viewer.viewer_family.wire_value, port, stop=True, force=True,
            )
            return
        cls._rollback_unregistered_bootstrap(viewer)


class ViewerStopped(ViewerLifecycle):
    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        return False

    @classmethod
    def launch_detached_if_stopped(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.launch_and_adopt_detached_viewer()


class ViewerConnectedExternal(ViewerLifecycle):
    """Connected to a viewer some other process launched."""

    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        if viewer.check_connected_viewer():
            return True
        logging.getLogger(type(viewer).__module__).debug(
            "%s viewer on port %s is no longer responsive",
            viewer.viewer_process_label,
            viewer.port,
        )
        viewer.lifecycle = ViewerStopped
        return False

    @classmethod
    def rollback_failed_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.cleanup_viewer_client()
        viewer.lifecycle = ViewerStopped


class ViewerOwnedProcess(ViewerLifecycle):
    """Running a viewer process this manager launched."""

    @classmethod
    def _rollback_unregistered_bootstrap(cls, viewer: ManagedViewerLifecycleMixin) -> None:
        viewer.force_stop()

    @classmethod
    def is_running(cls, viewer: ManagedViewerLifecycleMixin) -> bool:
        log = logging.getLogger(type(viewer).__module__)
        try:
            alive = viewer.process_alive()
        except (OSError, RuntimeError, ValueError) as error:
            log.warning(
                "Error checking %s process status: %s",
                viewer.viewer_process_label,
                error,
            )
            viewer.lifecycle = ViewerStopped
            return False
        if not alive:
            log.debug(
                "%s process on port %s is no longer alive",
                viewer.viewer_process_label,
                viewer.port,
            )
            viewer.lifecycle = ViewerStopped
        return alive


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


class ManagedViewerLifecycleMixin(
    VisualizerProcessManager,
    ExecutionVisualizerABC,
    metaclass=AutoRegisterMeta,
):
    """Shared liveness property for viewer process managers."""

    __registry_key__ = "viewer_registry_key"
    __key_extractor__ = staticmethod(viewer_lifecycle_registry_key)
    __skip_if_no_key__ = True

    __registry__: ClassVar[dict[str, type[ManagedViewerLifecycleMixin]]]
    viewer_registry_key: ClassVar[str | None] = None
    viewer_process_label: ClassVar[str] = "viewer"
    detached_server_entrypoint: ClassVar[DetachedViewerServerEntrypointSpec]

    @classmethod
    def for_viewer_family(
        cls,
        viewer_family: type[ViewerFamily],
    ) -> type[ManagedViewerLifecycleMixin]:
        """Return the registered managed visualizer class for ``viewer_family``."""
        wire_value = viewer_family.wire_value
        if wire_value not in cls.__registry__:
            raise ValueError(
                f"No managed viewer visualizer registered for {viewer_family.__name__}."
            )
        return cls.__registry__[wire_value]

    def __init__(
        self,
        *,
        runtime_config: StreamingViewerRuntimeConfig,
    ) -> None:
        if runtime_config.viewer_family is not self.viewer_family:
            raise ValueError(
                f"{type(self).__name__} owns {self.viewer_family.__name__}, but "
                f"received runtime config for {runtime_config.viewer_family.__name__}."
            )
        super().__init__(port=runtime_config.transport_endpoint.port)
        self.persistent: bool = runtime_config.persistent
        self.display_enabled: bool = runtime_config.display_enabled
        self.scope_accent_color = runtime_config.scope_accent_color
        self.process_launch = runtime_config.process_launch
        self._launch_context = ViewerLaunchContext.inherited_graphical_session()
        self.runtime_endpoint = ViewerRuntimeEndpoint(
            transport=runtime_config.transport_endpoint,
            config=runtime_config.transport_config,
        )
        self.lifecycle: type[ViewerLifecycle] = ViewerStopped

    @property
    def has_process(self) -> bool:
        """This manager holds a launched viewer process."""
        return self.process is not None

    def process_alive(self) -> bool:
        """Whether this manager's launched viewer process is still alive."""
        if self.process is None:
            return False
        return endpoint_process(self.process).is_alive()

    @property
    def required_port(self) -> int:
        port = self.port
        if port is None:
            raise RuntimeError("OpenHCS streaming viewers require a configured port.")
        return port

    @property
    def persistence_mode(self) -> ViewerPersistenceMode:
        return ViewerPersistenceMode.from_flag(self.persistent)

    @property
    def persistence_label(self) -> str:
        return self.persistence_mode.value

    @property
    def viewer_family(self) -> type[ViewerFamily]:
        """The viewer the detached entrypoint launches."""

        return self.detached_server_entrypoint.viewer_family

    @property
    def viewer_title(self) -> str:
        return self.viewer_family.title

    def start_viewer(self) -> None:
        """Start the viewer process."""

        self.start_viewer_now()

    def start_viewer_now(self) -> None:
        """Start the detached viewer process and wait for it to spawn."""

        with self._lock:
            self.prepare_fresh_viewer_start()
            self.lifecycle.launch_detached_if_stopped(self)

    def launch_and_adopt_detached_viewer(self) -> None:
        """Spawn and adopt a detached viewer process while holding ``self._lock``."""

        port = self.required_port
        logger.info(
            "🔬 VISUALIZER: Starting %s %s viewer (detached) on port %s",
            self.persistence_label,
            self.viewer_process_label,
            port,
        )
        self.process = self.launch_detached_viewer()
        if self.owned_viewer_process_is_alive():
            self.lifecycle = ViewerOwnedProcess
            logger.info(
                "🔬 VISUALIZER: %s viewer process started (PID: %s)",
                self.viewer_process_label,
                self.process_pid_label,
            )
        else:
            logger.error(
                "🔬 VISUALIZER: Failed to start %s viewer process",
                self.viewer_process_label,
            )

    def log_settled_progress(self, progress: ViewerSettleProgress) -> None:
        """Log completion of viewer layer settlement."""
        logger.info(
            "%s viewer settled %d/%d layer updates",
            self.viewer_process_label,
            progress.completed_update_count,
            progress.total_update_count,
        )

    def stop_viewer(self) -> None:
        """Stop the viewer process unless it is persistent."""

        with self._lock:
            if self.persistent:
                logger.info(
                    "🔬 VISUALIZER: Keeping persistent %s viewer alive",
                    self.viewer_process_label,
                )
                return
            logger.info(
                "🔬 VISUALIZER: Stopping non-persistent %s viewer",
                self.viewer_process_label,
            )
            if self.process and self.terminate_owned_viewer_process():
                logger.warning(
                    "🔬 VISUALIZER: Force killing %s viewer process",
                    self.viewer_process_label,
                )
            self.lifecycle = ViewerStopped

    def stop(self, timeout: float = 5.0) -> None:
        self.stop_viewer()

    @abstractmethod
    def detached_server_arguments(
        self,
        *,
        log_file: Path,
    ) -> DetachedViewerPythonArguments:
        """Return entrypoint arguments for this concrete viewer server."""

    def check_connected_viewer(self) -> bool:
        """Return whether an externally-owned viewer is still responsive."""
        request = ViewerControlPingRequest.from_mode(
            mode=ViewerControlPingMode.QUICK,
            endpoint=self.runtime_endpoint,
        )
        return request.endpoint.ping(
            timeout_ms=request.timeout_ms,
            require_ready=request.require_ready,
        )

    def request_bound_viewer_shutdown(self, timeout: float = 1.0) -> bool:
        """Ask the viewer currently bound to this endpoint to terminate."""
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=ControlMessageType.FORCE_SHUTDOWN.value,
            timeout=timeout,
        ).send()
        return response.dispatch_outcome(
            on_success=lambda: True,
            on_failure=lambda: False,
        )

    def prepare_fresh_viewer_start(self) -> None:
        """Ensure this viewer endpoint is not backed by a previous run."""
        if not self.runtime_endpoint.in_use():
            return

        if self.check_connected_viewer():
            if not self.request_bound_viewer_shutdown():
                raise RuntimeError(
                    f"{self.viewer_process_label} viewer on port {self.required_port} "
                    "did not acknowledge shutdown before a fresh start."
                )
            if self.runtime_endpoint.wait_until_released(timeout=3.0):
                return

        self.runtime_endpoint.force_release_addresses()
        if not self.runtime_endpoint.wait_until_released(timeout=2.0):
            raise RuntimeError(
                f"{self.viewer_process_label} viewer on port {self.required_port} "
                "remained bound after forced endpoint release."
            )

    def existing_viewer_is_ready(self) -> bool:
        request = ViewerControlPingRequest.from_mode(
            mode=ViewerControlPingMode.EXISTING_VIEWER,
            endpoint=self.runtime_endpoint,
        )
        try:
            request.endpoint.application_compatibility(
                timeout_ms=request.timeout_ms,
                require_ready=request.require_ready,
            ).require_match()
            if not self.matches_requested_process_launch(self.process_launch):
                logging.getLogger(type(self).__module__).warning(
                    "%s viewer on port %s has a different process-launch "
                    "declaration and cannot be reused.",
                    self.viewer_process_label,
                    self.required_port,
                )
                return False
        except (RuntimeError, EndpointApplicationCompatibilityError) as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer on port %s cannot be reused: %s",
                self.viewer_process_label,
                self.required_port,
                error,
            )
            return False
        return True

    def matches_requested_process_launch(
        self, requested: ViewerProcessLaunchConfig
    ) -> bool:
        """Compare a new request with this lifecycle's actual active launch.

        Owned processes were launched from this immutable declaration. External
        processes report their declaration through the shared control boundary;
        a client does not gain authority over their listening interface.
        """
        owns_process = self.owned_viewer_process_is_alive()
        try:
            active = self.process_launch if owns_process else self.active_process_launch()
            return requested.matches_existing_viewer(active, owns_process=owns_process)
        except (RuntimeError, TypeError, ValueError, KeyError, zmq.ZMQError) as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer process-launch check failed: %s",
                self.viewer_process_label, error,
            )
            return False

    def active_process_launch(self) -> ViewerProcessLaunchConfig:
        """Decode the process-global declaration once at its wire boundary."""
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=OpenHCSViewerControlMessageType.PROCESS_LAUNCH.value,
        ).send()
        response.require_succeeded("Viewer did not admit process-launch inspection.")
        wire_config = response.payload[ViewerControlField.PROCESS_LAUNCH.value]
        if not isinstance(wire_config, Mapping):
            raise TypeError("Viewer process-launch response must contain a mapping.")
        return ViewerProcessLaunchConfig.from_wire_mapping(wire_config)

    def wait_for_ready(self, timeout: float = 10.0) -> bool:
        """Wait for the viewer endpoint to bind and report ready."""
        if not self.runtime_endpoint.wait_ready(
            timeout=timeout,
            require_ready=True,
        ):
            return False
        try:
            self.runtime_endpoint.application_compatibility(
                timeout_ms=max(1, int(timeout * 1000)),
            ).require_match()
        except (RuntimeError, EndpointApplicationCompatibilityError):
            return False
        return True

    def configure_launch_context(
        self,
        launch_context: ViewerLaunchContext,
    ) -> None:
        """Set the typed graphical context before this lifecycle launches."""
        self._launch_context = launch_context

    def detached_launch_request(self) -> DetachedViewerLaunchRequest:
        port = self.required_port
        log_file = self.detached_server_entrypoint.log_file_for(port)
        return self.detached_server_entrypoint.launch_request(
            port=port,
            transport_mode=self.runtime_endpoint.mode,
            arguments=self.detached_server_arguments(log_file=log_file),
            log_file=log_file,
            launch_context=self._launch_context,
            process_launch=self.process_launch,
        )

    def launch_detached_viewer(self) -> subprocess.Popen[bytes]:
        launch_request = self.detached_launch_request()
        process = launch_request.launch()
        if self.persistence_mode.execution_session_owns_process:
            _EXECUTION_OWNED_VIEWER_PROCESSES.own(process)
        logging.getLogger(type(self).__module__).info(
            "%s detached process started (PID: %s), logging to %s",
            self.viewer_process_label,
            process.pid,
            launch_request.log_file,
        )
        return process

    def owned_viewer_process_is_alive(self) -> bool:
        """Return whether this lifecycle's exact spawned process is alive."""

        return self.process is not None and endpoint_process(self.process).is_alive()

    def terminate_owned_viewer_process(
        self,
        *,
        timeout: float = 5.0,
        kill_timeout: float = 2.0,
    ) -> bool:
        """Terminate and release this lifecycle's exact spawned process."""

        process = self.process
        if process is None:
            return False
        try:
            return endpoint_process(process).stop(
                timeout=timeout,
                kill_timeout=kill_timeout,
            )
        finally:
            _EXECUTION_OWNED_VIEWER_PROCESSES.disown(process)
            self.process = None

    def cleanup_viewer_client(self) -> None:
        """Release client-side resources before forced viewer termination."""

    def force_stop(self, timeout: float = 5.0) -> None:
        """Terminate the viewer process regardless of persistence policy."""
        with self._lock:
            self.cleanup_viewer_client()
            if self.process is not None:
                killed = self.terminate_owned_viewer_process(
                    timeout=timeout,
                    kill_timeout=2.0,
                )
                if killed:
                    logging.getLogger(type(self).__module__).warning(
                        "%s viewer required force kill during shutdown",
                        self.viewer_process_label,
                    )
            self.runtime_endpoint.force_release_addresses()
            self.lifecycle = ViewerStopped

    def rollback_failed_bootstrap(self) -> None:
        """Discard only resources owned by an incomplete bootstrap attempt."""

        self.lifecycle.rollback_failed_bootstrap(self)

    def start(self, detached: bool = True) -> subprocess.Popen[bytes]:
        self.start_viewer_now()
        if self.process is None:
            raise RuntimeError(
                f"{self.viewer_process_label} viewer process failed to start."
            )
        return self.process

    @property
    def process_pid_label(self) -> str:
        process = self.process
        if process is None or process.pid is None:
            return "unknown"
        return str(process.pid)

    def send_control_message(self, message_type: str, timeout: float = 2.0) -> bool:
        if not self.is_running:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer cannot send %s - viewer not running",
                self.viewer_process_label,
                message_type,
            )
            return False

        try:
            response = ViewerControlMessageRequest(
                endpoint=self.runtime_endpoint,
                message_type=message_type,
                timeout=timeout,
            ).send()
            def _log_ack() -> bool:
                logging.getLogger(type(self).__module__).info(
                    "%s viewer acknowledged %s",
                    self.viewer_process_label,
                    message_type,
                )
                return True

            def _log_fail() -> bool:
                logging.getLogger(type(self).__module__).warning(
                    "%s viewer failed %s: %s",
                    self.viewer_process_label,
                    message_type,
                    response.payload,
                )
                return False

            return response.dispatch_outcome(
                on_success=_log_ack,
                on_failure=_log_fail,
            )
        except _VIEWER_CONTROL_TRANSPORT_ERRORS as error:
            logging.getLogger(type(self).__module__).warning(
                "%s viewer failed to send %s: %s",
                self.viewer_process_label,
                message_type,
                error,
            )
            return False

    def clear_viewer_state(self) -> bool:
        """Clear accumulated viewer state for a new pipeline run."""

        return self.send_control_message(ViewerControlMessageType.CLEAR_STATE.value)

    def settle_viewer_state(
        self,
        timeout: float = 30.0,
        *,
        progress_callback: Callable[[ViewerSettleProgress], None] | None = None,
    ) -> bool:
        """Wait while the viewer reports forward settlement progress."""

        if timeout <= 0:
            raise ValueError("Viewer settlement no-progress timeout must be positive.")

        logger = logging.getLogger(type(self).__module__)
        last_progress_marker = (-1, -1, -1)
        no_progress_deadline = time.monotonic() + timeout
        while True:
            try:
                response = ViewerControlMessageRequest(
                    endpoint=self.runtime_endpoint,
                    message_type=ViewerControlMessageType.SETTLE.value,
                    timeout=timeout,
                ).send()
                progress = ViewerSettleProgress.from_dict(response.payload)
                if progress_callback is not None:
                    progress_callback(progress)
            except _VIEWER_CONTROL_TRANSPORT_ERRORS as error:
                logger.warning(
                    "%s viewer settlement progress request failed: %s",
                    self.viewer_process_label,
                    error,
                )
                return False

            settlement_ok = response.dispatch_outcome(
                on_success=lambda: not progress.phase.failed,
                on_failure=lambda: False,
            )
            if not settlement_ok:
                logger.warning(
                    "%s viewer settlement failed: %s",
                    self.viewer_process_label,
                    response.payload,
                )
                return False
            if progress.phase.finish_settlement_wait(self, progress):
                return True

            now = time.monotonic()
            progress_marker = progress.progress_marker
            if progress_marker > last_progress_marker:
                last_progress_marker = progress_marker
                no_progress_deadline = now + timeout
                logger.info(
                    "%s viewer settling after %d intake items: %d/%d; active route "
                    "completed %d bounded work unit(s)",
                    self.viewer_process_label,
                    progress.processed_intake_item_count,
                    progress.completed_update_count,
                    progress.total_update_count,
                    progress.active_route_work_unit_count,
                )
            elif progress.work_unit_active:
                no_progress_deadline = now + timeout
            elif now >= no_progress_deadline:
                logger.warning(
                    "%s viewer settlement made no progress for %.1f seconds "
                    "after %d intake items, at %d/%d updates and %d active-route work unit(s)",
                    self.viewer_process_label,
                    timeout,
                    progress.processed_intake_item_count,
                    progress.completed_update_count,
                    progress.total_update_count,
                    progress.active_route_work_unit_count,
                )
                return False
            time.sleep(min(0.05, max(0.0, no_progress_deadline - now)))

    def read_viewer_state(self, timeout: float = 30.0) -> ViewerControlResponse:
        """Return typed state from the settled viewer control endpoint."""

        if not self.is_running:
            raise RuntimeError(
                f"{self.viewer_process_label} viewer on port {self.required_port} "
                "is not running."
            )
        response = ViewerControlMessageRequest(
            endpoint=self.runtime_endpoint,
            message_type=ViewerControlMessageType.STATE.value,
            payload=ViewerStateControlOptions(),
            timeout=timeout,
        ).send()
        return response.require_succeeded(
            f"{self.viewer_process_label} viewer state request failed: "
            f"{response.payload!r}."
        )

    @property
    def is_running(self) -> bool:
        return self.lifecycle.is_running(self)
