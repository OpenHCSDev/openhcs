"""Execution session DTOs for the OpenHCS agent API."""

from __future__ import annotations
import dataclasses

from abc import abstractmethod
from dataclasses import dataclass, field, fields
from functools import wraps
from typing import Self

from python_introspect import JsonObject, JsonValue, validate_annotated_dataclass
from zmqruntime.config import (
    PositiveInteger,
    TransportMode,
)

from openhcs.agent.dto import _dto_wire_value
from formbridge.contracts import (
    AgentCliArgumentSpec,
    AgentCliRequest,
    AgentError,
)
from openhcs.agent.dto.execution_connection import (
    ExecutionConnectionFields,
    ExecutionConnectionSpec,
)
from openhcs.core.debug.debug_view_models import DebugViewModel
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG


class RuntimeServerConnectionToolRequest(AgentCliRequest):
    """Nominal request type for runtime-server tools using connection fields."""

    connection: ExecutionConnectionSpec
    timeout_ms: int

    @classmethod
    def accepts_request_type(cls, request_type: type[AgentCliRequest]) -> bool:
        return issubclass(request_type, cls)

    @classmethod
    def agent_cli_factory(cls):
        """Adapt the shared text CLI boundary to each typed request factory."""

        from_fields = cls.from_fields

        @wraps(from_fields)
        def from_cli_fields(**fields):
            fields["transport_mode"] = TransportMode.optional_from_text(
                fields.get("transport_mode")
            )
            return from_fields(**fields)

        return from_cli_fields

    @classmethod
    @abstractmethod
    def from_fields(
        cls,
        *,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = None,
    ) -> Self:
        raise NotImplementedError

    def as_tool_arguments(self) -> JsonObject:
        payload: JsonObject = {**self.connection.tool_arguments(), "timeout_ms": self.timeout_ms}
        if dataclasses.is_dataclass(self):
            base_names = {"connection", "timeout_ms"}
            for f in dataclasses.fields(self):
                if f.name not in base_names:
                    payload[f.name] = _dto_wire_value(getattr(self, f.name))
        return payload


@dataclass(frozen=True, slots=True)
class RuntimeServerInfoRequest(
    RuntimeServerConnectionToolRequest,
    ExecutionConnectionFields,
):
    """Request a read-only runtime-server snapshot."""

    timeout_ms: int = OPENHCS_ZMQ_CONFIG.server_info_timeout_ms

    @classmethod
    def from_fields(
        cls,
        *,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = OPENHCS_ZMQ_CONFIG.server_info_timeout_ms,
    ) -> RuntimeServerInfoRequest:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            timeout_ms=(
                OPENHCS_ZMQ_CONFIG.server_info_timeout_ms
                if timeout_ms is None
                else timeout_ms
            ),
        )


@dataclass(frozen=True, slots=True)
class RuntimeBootstrapStartRequest(RuntimeServerInfoRequest):
    """Explicit startup at a caller-selected local execution endpoint."""

    timeout_ms: PositiveInteger = OPENHCS_ZMQ_CONFIG.server_info_timeout_ms

    def __post_init__(self) -> None:
        validate_annotated_dataclass(self)
        self.connection.require_port("Explicit runtime bootstrap")
        if (
            self.timeout_ms <= 0
            or self.timeout_ms > OPENHCS_ZMQ_CONFIG.control_timeout_ms
        ):
            raise ValueError(
                "Bootstrap observation must use the existing control budget"
            )


@dataclass(frozen=True, slots=True)
class RuntimeServerExecutionStatusRequest(
    RuntimeServerConnectionToolRequest,
    ExecutionConnectionFields,
):
    """Request bounded execution status from a runtime server."""

    execution_id: str | None = None
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms

    @classmethod
    def from_fields(
        cls,
        *,
        execution_id: str | None = None,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = OPENHCS_ZMQ_CONFIG.control_timeout_ms,
    ) -> RuntimeServerExecutionStatusRequest:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            execution_id=execution_id,
            timeout_ms=(
                OPENHCS_ZMQ_CONFIG.control_timeout_ms
                if timeout_ms is None
                else timeout_ms
            ),
        )



@dataclass(frozen=True, slots=True)
class RuntimeDebugInspectionResult(ExecutionConnectionFields):
    """Renderer-independent values visible in one paused debug worker."""

    schema_version: str
    debug_session_id: str
    view_model: DebugViewModel | None = None
    errors: tuple[AgentError, ...] = ()


@dataclass(frozen=True, slots=True)
class RuntimeDebugInspectionRequest(
    RuntimeServerConnectionToolRequest,
    ExecutionConnectionFields,
):
    """Request the typed runtime-value view for one paused debug session."""

    debug_session_id: str
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return (
            AgentCliArgumentSpec(
                field_name="debug_session_id",
                positional=True,
                help="Exact debug session id reported by the execution server.",
            ),
        )

    @classmethod
    def from_fields(
        cls,
        *,
        debug_session_id: str,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = OPENHCS_ZMQ_CONFIG.control_timeout_ms,
    ) -> RuntimeDebugInspectionRequest:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            debug_session_id=debug_session_id,
            timeout_ms=(
                OPENHCS_ZMQ_CONFIG.control_timeout_ms
                if timeout_ms is None
                else timeout_ms
            ),
        )


@dataclass(frozen=True, slots=True)
class CliFieldSpec:
    """Typed CLI argument metadata attached directly to a request dataclass field."""

    help: str
    positional: bool = False
    flags: tuple[str, ...] = ()

    def to_argument_spec(self, field_name: str) -> AgentCliArgumentSpec:
        return AgentCliArgumentSpec(
            field_name=field_name,
            positional=self.positional,
            flags=self.flags,
            help=self.help,
        )


class FieldMetadataCliArgsMixin:
    """Derive ``agent_cli_argument_specs`` from dataclass field metadata."""

    @classmethod
    def agent_cli_argument_specs(cls) -> tuple[AgentCliArgumentSpec, ...]:
        return tuple(
            spec.to_argument_spec(f.name)
            for f in fields(cls)
            if (spec := f.metadata.get("cli")) is not None
        )


@dataclass(frozen=True, slots=True)
class RuntimeDebugCommandRequest(
    FieldMetadataCliArgsMixin,
    RuntimeServerConnectionToolRequest,
    ExecutionConnectionFields,
):
    """Request one debug-worker command on a paused OpenHCS debug session.

    The command_type value is validated fail-closed by the runtime-server
    service against the DebugCommandType authority; this declaration carries
    the wire value only so the dev client stays on the lightweight debug
    payload module.
    """

    debug_session_id: str = field(
        metadata={
            "cli": CliFieldSpec(
                positional=True,
                help="Exact debug session id reported by the execution server.",
            ),
        }
    )
    command_type: str = field(
        metadata={
            "cli": CliFieldSpec(
                positional=True,
                help=(
                    "DebugWorkerCommandRequest command type: toggle, step, "
                    "run, run_to_pause, restart, choose_source_group, "
                    "random_source_group, or stop."
                ),
            ),
        }
    )
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms

    @classmethod
    def from_fields(
        cls,
        *,
        debug_session_id: str,
        command_type: str,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = OPENHCS_ZMQ_CONFIG.control_timeout_ms,
    ) -> RuntimeDebugCommandRequest:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            debug_session_id=debug_session_id,
            command_type=command_type,
            timeout_ms=(
                OPENHCS_ZMQ_CONFIG.control_timeout_ms
                if timeout_ms is None
                else timeout_ms
            ),
        )


@dataclass(frozen=True, slots=True)
class RuntimeDebugCommandResult(ExecutionConnectionFields):
    """One debug-worker command's resulting paused-worker status."""

    schema_version: str
    debug_session_id: str
    command_type: str
    worker_state: str | None = None
    cursor: JsonValue = None
    errors: tuple[AgentError, ...] = ()


@dataclass(frozen=True, slots=True)
class RuntimeDebugArtifactExportRequest(
    FieldMetadataCliArgsMixin,
    RuntimeServerConnectionToolRequest,
    ExecutionConnectionFields,
):
    """Request server-side export of one paused debug worker's artifact.

    The export_root path is validated against the agent path-policy writable
    roots by the runtime-server service before the control-channel request is
    issued.
    """

    debug_session_id: str = field(
        metadata={
            "cli": CliFieldSpec(
                positional=True,
                help="Exact debug session id reported by the execution server.",
            ),
        }
    )
    artifact_ref: str = field(
        metadata={
            "cli": CliFieldSpec(
                positional=True,
                help="Artifact ref string as reported by runtime-debug-values.",
            ),
        }
    )
    export_root: str = field(
        metadata={
            "cli": CliFieldSpec(
                flags=("--export-root",),
                help="Writable agent root directory receiving the export.",
            ),
        }
    )
    snapshot_store_ref: str | None = field(
        default=None,
        metadata={
            "cli": CliFieldSpec(
                flags=("--snapshot-store-ref",),
                help="Optional snapshot store reference for materialization.",
            ),
        },
    )
    snapshot_store_backend: str | None = field(
        default=None,
        metadata={
            "cli": CliFieldSpec(
                flags=("--snapshot-store-backend",),
                help="Optional snapshot store backend for materialization.",
            ),
        },
    )
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms

    @classmethod
    def from_fields(
        cls,
        *,
        debug_session_id: str,
        artifact_ref: str,
        export_root: str,
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
        host: str = "localhost",
        port: int | None = None,
        transport_mode: TransportMode | None = None,
        persistent: bool = True,
        timeout_ms: int | None = OPENHCS_ZMQ_CONFIG.control_timeout_ms,
    ) -> RuntimeDebugArtifactExportRequest:
        return cls(
            connection=ExecutionConnectionSpec(
                host=host,
                port=port,
                transport_mode=transport_mode,
                persistent=persistent,
            ),
            debug_session_id=debug_session_id,
            artifact_ref=artifact_ref,
            export_root=export_root,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
            timeout_ms=(
                OPENHCS_ZMQ_CONFIG.control_timeout_ms
                if timeout_ms is None
                else timeout_ms
            ),
        )


@dataclass(frozen=True, slots=True)
class RuntimeDebugArtifactExportResult(ExecutionConnectionFields):
    """One debug artifact export's resulting exported reference."""

    schema_version: str
    debug_session_id: str
    artifact_ref: str
    export_root: str
    exported_ref: str | None = None
    errors: tuple[AgentError, ...] = ()
