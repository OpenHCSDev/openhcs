from __future__ import annotations

import logging
import subprocess
import time
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import ClassVar, cast

import zmq
from metaclass_registry import AutoRegisterMeta
from zmqruntime.client import EndpointProcessGroup, endpoint_process
from zmqruntime.messages import (
    ControlMessageType,
    EndpointApplicationCompatibilityError,
)
from zmqruntime.streaming import VisualizerProcessManager
from zmqruntime.viewer_protocol import ViewerControlMessageType

from openhcs.core.config.streaming_config_declarations import ViewerFamily
from openhcs.core.config.streaming_config_factory import (
    StreamingViewerRuntimeConfig,
    ViewerProcessLaunchConfig,
)
from openhcs.core.execution.execution_visualizer import ExecutionVisualizerABC
from openhcs.runtime.viewer.viewer_contract_types import (
    ViewerControlResponse,
    ViewerPersistenceMode,
    ViewerSettleProgress,
)
from openhcs.runtime.viewer.viewer_control_options import ViewerStateControlOptions
from openhcs.runtime.viewer.viewer_control_protocol import (
    _VIEWER_CONTROL_TRANSPORT_ERRORS,
    OpenHCSViewerControlMessageType,
    ViewerControlField,
    ViewerControlMessageRequest,
    ViewerControlPingMode,
    ViewerControlPingRequest,
    ViewerRuntimeEndpoint,
)
from openhcs.runtime.viewer.viewer_launch import (
    DetachedViewerLaunchRequest,
    DetachedViewerPythonArguments,
    DetachedViewerServerEntrypointSpec,
)
from openhcs.runtime.viewer.viewer_launch_environment import ViewerLaunchContext

logger = logging.getLogger(__name__)


_EXECUTION_OWNED_VIEWER_PROCESSES = EndpointProcessGroup()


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
