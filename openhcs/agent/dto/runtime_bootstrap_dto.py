from __future__ import annotations

import dataclasses
from collections.abc import Sequence
from dataclasses import dataclass, replace

from python_introspect import JsonObject, validate_annotated_dataclass
from zmqruntime.client import EndpointShutdownMode, EndpointShutdownResult
from zmqruntime.config import PositiveInteger, TransportMode
from zmqruntime.messages import (
    PongResponse,
    ProcessIdentity,
    QueuedExecutionInfo,
    RunningExecutionInfo,
    ServerRole,
    WorkerState,
)
from zmqruntime.startup import EndpointStartupPhase, EndpointStartupStatus

from formbridge.contracts import AgentCliArgumentSpec, AgentError, AgentResultEnvelope
from openhcs.agent.dto import _dto_wire_value
from openhcs.agent.dto.common import SCHEMA_VERSION, FromCliFieldsAgentCliRequest
from openhcs.agent.dto.execution_connection import (
    ExecutionConnectionFields,
    ExecutionConnectionSpec,
)
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.runtime.zmq.zmq_execution_client import ExecutionRuntimeLaunchPlan


@dataclass(frozen=True, slots=True)
class RuntimeServerInfo(ExecutionConnectionFields):
    schema_version: str
    reachable: bool
    ready: bool | None = None
    server: str | None = None
    server_type: str | None = None
    control_port: int | None = None
    active_executions: int | None = None
    running_executions: tuple[RunningExecutionInfo, ...] = ()
    queued_executions: tuple[QueuedExecutionInfo, ...] = ()
    workers: tuple[WorkerState, ...] = ()
    uptime: float | None = None
    log_file_path: str | None = None
    errors: tuple[AgentError, ...] = ()

    @classmethod
    def from_pong(
        cls,
        *,
        connection: ExecutionConnectionSpec,
        pong: PongResponse,
    ) -> RuntimeServerInfo:
        resolved_connection = replace(
            connection,
            port=pong.port,
        )
        return cls(
            schema_version=SCHEMA_VERSION,
            connection=resolved_connection,
            reachable=True,
            ready=pong.ready,
            server=pong.server,
            server_type=pong.server_type,
            control_port=pong.control_port,
            active_executions=pong.active_executions,
            running_executions=pong.running_executions or (),
            queued_executions=pong.queued_executions or (),
            workers=pong.workers or (),
            uptime=pong.uptime,
            log_file_path=pong.log_file_path,
        )


@dataclass(frozen=True, slots=True)
class RuntimeServerScanResult(ExecutionConnectionFields):
    schema_version: str
    ports: tuple[int, ...]
    timeout_ms: int
    servers: tuple[RuntimeServerInfo, ...]


@dataclass(frozen=True, slots=True)
class RuntimeServerScanRequest(FromCliFieldsAgentCliRequest):
    """Scan candidate ports for running OpenHCS execution servers."""

    ports: tuple[int, ...] | None = None
    host: str = "localhost"
    transport_mode: TransportMode | None = None
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.server_scan_timeout_ms

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return (
            AgentCliArgumentSpec(
                field_name="ports",
                positional=True,
                nargs="*",
                help=(
                    "Ports to scan; pass space-separated values or "
                    "comma-separated groups."
                ),
            ),
            AgentCliArgumentSpec(
                field_name="port_groups",
                flags=("--ports",),
                action="append",
                help=(
                    "Alias for positional ports; may be repeated or comma-separated."
                ),
            ),
        )

    @classmethod
    def from_cli_fields(
        cls,
        *,
        ports: Sequence[str] = (),
        port_groups: Sequence[str] | None = None,
        host: str = "localhost",
        transport_mode: str | None = None,
        timeout_ms: int = OPENHCS_ZMQ_CONFIG.server_scan_timeout_ms,
    ) -> RuntimeServerScanRequest:
        parsed_ports = cls.parse_port_values((*ports, *(port_groups or ())))
        return cls.from_fields(
            ports=list(parsed_ports) or None,
            host=host,
            transport_mode=TransportMode.optional_from_text(transport_mode),
            timeout_ms=timeout_ms,
        )

    @classmethod
    def from_fields(
        cls,
        *,
        ports: list[int] | None = None,
        host: str = "localhost",
        transport_mode: TransportMode | None = None,
        timeout_ms: int = OPENHCS_ZMQ_CONFIG.server_scan_timeout_ms,
    ) -> RuntimeServerScanRequest:
        return cls(
            ports=tuple(ports) if ports is not None else None,
            host=host,
            transport_mode=transport_mode,
            timeout_ms=timeout_ms,
        )

    @staticmethod
    def parse_port_values(values: Sequence[str]) -> tuple[int, ...]:
        ports: list[int] = []
        for value in values:
            for part in value.split(","):
                stripped = part.strip()
                if not stripped:
                    continue
                try:
                    ports.append(int(stripped))
                except ValueError as exc:
                    raise ValueError(
                        "Runtime scan ports must be integers separated by "
                        "spaces or commas."
                    ) from exc
        return tuple(ports)

    def as_tool_arguments(self) -> JsonObject:
        return {f.name: _dto_wire_value(getattr(self, f.name)) for f in dataclasses.fields(self)}


@dataclass(frozen=True, slots=True)
class RuntimeBootstrapHandle:
    """Exact spawned child and its pre-admitted native launch artifacts."""

    connection: ExecutionConnectionSpec
    process_identity: ProcessIdentity
    launch_plan: ExecutionRuntimeLaunchPlan


@dataclass(frozen=True, slots=True)
class RuntimeBootstrapObserveRequest:
    handle: RuntimeBootstrapHandle


@dataclass(frozen=True, kw_only=True)
class RuntimeBootstrapState(AgentResultEnvelope):
    handle: RuntimeBootstrapHandle
    progress: EndpointStartupStatus
    ready: bool
    process_alive: bool | None

    @classmethod
    def from_heartbeat(
        cls,
        handle: RuntimeBootstrapHandle,
        *,
        statuses: tuple[EndpointStartupStatus, ...],
        pong: PongResponse,
    ) -> RuntimeBootstrapState:
        """Derive the public state from an exact-owner execution heartbeat."""
        if (
            pong.process_identity != handle.process_identity
            or pong.server_role is not ServerRole.EXECUTION
        ):
            raise RuntimeError(
                "Bootstrap endpoint has a different native owner; no takeover"
            )
        progress = (
            EndpointStartupStatus(
                EndpointStartupPhase.CONNECTED,
                "Exact execution child accepts controls",
            )
            if pong.ready
            else (
                statuses[-1]
                if statuses
                else EndpointStartupStatus(
                    EndpointStartupPhase.STARTING_PROCESS,
                    "No child readiness receipt observed",
                )
            )
        )
        return cls(
            schema_version=SCHEMA_VERSION,
            handle=handle,
            progress=progress,
            ready=pong.ready,
            process_alive=True,
        )

    @classmethod
    def from_journal(
        cls,
        handle: RuntimeBootstrapHandle,
        *,
        process_alive: bool | None,
        statuses: tuple[EndpointStartupStatus, ...],
    ) -> RuntimeBootstrapState:
        """Derive the public state when no heartbeat has been observed."""
        if process_alive is False:
            progress = EndpointStartupStatus(
                EndpointStartupPhase.FAILED,
                "Exact spawned child is terminal; do not replay startup",
            )
        elif statuses:
            progress = statuses[-1]
        else:
            progress = EndpointStartupStatus(
                EndpointStartupPhase.STARTING_PROCESS,
                "No child readiness receipt observed",
            )
        return cls(
            schema_version=SCHEMA_VERSION,
            handle=handle,
            progress=progress,
            ready=False,
            process_alive=process_alive,
        )


@dataclass(frozen=True, slots=True)
class RuntimeBootstrapCloseRequest:
    """One explicit lifecycle request for the retained native bootstrap owner."""

    handle: RuntimeBootstrapHandle
    mode: EndpointShutdownMode = EndpointShutdownMode.FORCE
    timeout_ms: PositiveInteger = OPENHCS_ZMQ_CONFIG.control_timeout_ms

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)
        self.handle.connection.require_port("Owned runtime close")
        if self.timeout_ms > OPENHCS_ZMQ_CONFIG.control_timeout_ms:
            raise ValueError("Owned close must use the existing control budget")


@dataclass(frozen=True, kw_only=True)
class RuntimeBootstrapCloseResult(AgentResultEnvelope):
    handle: RuntimeBootstrapHandle
    outcome: EndpointShutdownResult


def unreachable_runtime_server_info(
    *,
    connection: ExecutionConnectionSpec,
    error: AgentError,
) -> RuntimeServerInfo:
    return RuntimeServerInfo(
        schema_version=SCHEMA_VERSION,
        connection=connection,
        reachable=False,
        errors=(error,),
    )
