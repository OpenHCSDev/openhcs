from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import replace

import zmq
from arraypipe.debug.debug_runtime import DebugCommandType, DebugPausedWorkerStatus
from arraypipe.debug.debug_view_models import DebugViewModel
from arraypipe.runtime.zmq.function_catalog_client import FunctionCatalogExecutionClient
from arraypipe.runtime.zmq.zmq_execution_client import ZMQExecutionClient
from python_introspect import JsonObject, registered_class_from_key
from zmqruntime.config import TransportMode
from zmqruntime.messages import PongResponse

from openhcs.agent.dto.execution import ExecutionConnectionSpec
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG, OpenHCSZMQConfig

RUNTIME_SERVER_KIND_HINT = (
    "Use openhcs_scan_runtime_servers to discover endpoints. Viewer ports should "
    "be queried with viewer tools, and UI bridge ports should be queried with UI "
    "bridge tools."
)


_RUNTIME_GATEWAY_ERRORS: tuple[type[Exception], ...] = (
    zmq.ZMQError,
    OSError,
    TimeoutError,
    RuntimeError,
    ValueError,
    KeyError,
    TypeError,
)


class RuntimeServerWrongKindError(ValueError):
    """Raised when a pong endpoint is not an execution runtime server."""

    def __init__(
        self,
        *,
        server_name: str | None,
        server_type: str | None,
        port: int | None,
    ) -> None:
        self.server_name = server_name
        self.server_type = server_type
        self.port = port
        super().__init__(
            f"Port {port} responded as {server_name or 'unknown server'} "
            f"with server_type={server_type or 'unknown'}, not a ZMQ execution "
            "runtime server."
        )


class RuntimeServerGatewayABC(ABC):
    """Transport boundary for querying OpenHCS runtime servers."""

    @abstractmethod
    def server_info(
        self,
        connection: ExecutionConnectionSpec,
        *,
        timeout_ms: int,
    ) -> PongResponse:
        raise NotImplementedError

    @abstractmethod
    def execution_status(
        self,
        connection: ExecutionConnectionSpec,
        execution_id: str | None = None,
        *,
        timeout_ms: int,
    ) -> JsonObject:
        raise NotImplementedError

    def runtime_debug_inspection(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        *,
        timeout_ms: int,
    ) -> DebugViewModel:
        """Return the exact paused-worker runtime view when supported."""
        raise NotImplementedError

    @abstractmethod
    def send_debug_command(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        command_type: str,
        *,
        timeout_ms: int,
    ) -> DebugPausedWorkerStatus:
        """Send one debug-worker command and return the resulting status."""
        raise NotImplementedError

    @abstractmethod
    def export_debug_artifact(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        artifact_ref: str,
        export_root: str,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
        *,
        timeout_ms: int,
    ) -> str:
        """Export one paused debug worker's artifact and return its ref."""
        raise NotImplementedError

    @abstractmethod
    def scan(
        self,
        *,
        host: str,
        ports: tuple[int, ...],
        transport_mode: TransportMode | None,
        timeout_ms: int,
    ) -> tuple[PongResponse, ...]:
        raise NotImplementedError


class ZMQRuntimeServerGateway(RuntimeServerGatewayABC):
    """Runtime server gateway backed by the existing ZMQ execution client."""

    def __init__(
        self,
        config: OpenHCSZMQConfig = OPENHCS_ZMQ_CONFIG,
    ) -> None:
        self._config = config

    def server_info(
        self,
        connection: ExecutionConnectionSpec,
        *,
        timeout_ms: int,
    ) -> PongResponse:
        port = connection.require_port("Runtime server info")
        responses = self.scan(
            host=connection.host,
            ports=(port,),
            transport_mode=connection.transport_mode,
            timeout_ms=timeout_ms,
        )
        if not responses:
            raise TimeoutError(
                f"No OpenHCS ZMQ endpoint responded on port {port} within {timeout_ms}ms."
            )
        return responses[0]

    def execution_status(
        self,
        connection: ExecutionConnectionSpec,
        execution_id: str | None = None,
        *,
        timeout_ms: int,
    ) -> JsonObject:
        return dict(
            self._client(
                connection,
                timeout_ms=timeout_ms,
            ).get_status(execution_id)
        )

    def runtime_debug_inspection(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        *,
        timeout_ms: int,
    ) -> DebugViewModel:
        return self._client(
            connection,
            timeout_ms=timeout_ms,
        ).get_debug_runtime_inspection(debug_session_id=debug_session_id)

    def send_debug_command(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        command_type: str,
        *,
        timeout_ms: int,
    ) -> DebugPausedWorkerStatus:
        return (
            self._client(
                connection,
                timeout_ms=timeout_ms,
            )
            .send_debug_worker_command(
                debug_session_id=debug_session_id,
                command_type=registered_class_from_key(DebugCommandType, command_type),
            )
            .worker
        )

    def export_debug_artifact(
        self,
        connection: ExecutionConnectionSpec,
        debug_session_id: str,
        artifact_ref: str,
        export_root: str,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
        *,
        timeout_ms: int,
    ) -> str:
        return (
            self._client(
                connection,
                timeout_ms=timeout_ms,
            )
            .export_debug_artifact(
                debug_session_id=debug_session_id,
                artifact_ref=artifact_ref,
                export_root=export_root,
                snapshot_store_ref=snapshot_store_ref,
                snapshot_store_backend=snapshot_store_backend,
            )
            .exported_ref
        )

    def scan(
        self,
        *,
        host: str,
        ports: tuple[int, ...],
        transport_mode: TransportMode | None,
        timeout_ms: int,
    ) -> tuple[PongResponse, ...]:
        return tuple(
            ZMQExecutionClient.scan_servers(
                ports,
                host=host,
                timeout_ms=timeout_ms,
                transport_mode=transport_mode,
                config=self._config,
            )
        )

    def _client(
        self,
        connection: ExecutionConnectionSpec,
        *,
        timeout_ms: int | None = None,
    ) -> ZMQExecutionClient:
        config = (
            self._config
            if timeout_ms is None
            else replace(self._config, control_timeout_ms=timeout_ms)
        )
        return FunctionCatalogExecutionClient.for_connection(connection, config)
