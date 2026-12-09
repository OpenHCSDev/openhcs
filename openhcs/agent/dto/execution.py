"""Execution session DTOs for the OpenHCS agent API."""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import wraps

from arraypipe.agent.dto.execution_connection import (
    ExecutionConnectionFields,
    ExecutionConnectionSpec,
)
from arraypipe.debug.debug_view_models import DebugViewModel
from python_introspect import (
    JsonValue,
    validate_annotated_dataclass,
)
from zmqruntime.config import (
    PositiveInteger,
    TransportMode,
)

from formbridge.contracts import (
    AGENT_CLI_ARGUMENT_METADATA_KEY,
    AGENT_REQUEST_FACTORY_FLATTENED_METADATA_KEY,
    AgentCliArgumentSpec,
    AgentCliRequest,
    AgentDataclassCliRequest,
    AgentError,
    CliArgument,
)
from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeServerConnectionToolRequest(ExecutionConnectionFields, AgentDataclassCliRequest):
    """Request for a runtime-server tool: its connection's fields plus its own."""

    connection: ExecutionConnectionSpec = field(
        default_factory=ExecutionConnectionSpec,
        metadata={AGENT_REQUEST_FACTORY_FLATTENED_METADATA_KEY: True},
    )
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms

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


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeServerInfoRequest(
    RuntimeServerConnectionToolRequest,
):
    """Request a read-only runtime-server snapshot."""

    timeout_ms: int = OPENHCS_ZMQ_CONFIG.server_info_timeout_ms


@dataclass(frozen=True, slots=True, kw_only=True)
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


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeServerExecutionStatusRequest(
    RuntimeServerConnectionToolRequest,
):
    """Request bounded execution status from a runtime server."""

    execution_id: str | None = None
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms


@dataclass(frozen=True, slots=True)
class RuntimeDebugInspectionResult(ExecutionConnectionFields):
    """Renderer-independent values visible in one paused debug worker."""

    schema_version: str
    debug_session_id: str
    view_model: DebugViewModel | None = None
    errors: tuple[AgentError, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeDebugInspectionRequest(
    RuntimeServerConnectionToolRequest,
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


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeDebugCommandRequest(
    RuntimeServerConnectionToolRequest,
):
    """Request one debug-worker command on a paused OpenHCS debug session.

    The command_type value is validated fail-closed by the runtime-server
    service against the DebugCommandType authority; this declaration carries
    the wire value only so the dev client stays on the lightweight debug
    payload module.
    """

    debug_session_id: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                positional=True,
                help="Exact debug session id reported by the execution server.",
            ),
        }
    )
    command_type: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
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


@dataclass(frozen=True, slots=True)
class RuntimeDebugCommandResult(ExecutionConnectionFields):
    """One debug-worker command's resulting paused-worker status."""

    schema_version: str
    debug_session_id: str
    command_type: str
    worker_state: str | None = None
    cursor: JsonValue = None
    errors: tuple[AgentError, ...] = ()


@dataclass(frozen=True, slots=True, kw_only=True)
class RuntimeDebugArtifactExportRequest(
    RuntimeServerConnectionToolRequest,
):
    """Request server-side export of one paused debug worker's artifact.

    The export_root path is validated against the agent path-policy writable
    roots by the runtime-server service before the control-channel request is
    issued.
    """

    debug_session_id: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                positional=True,
                help="Exact debug session id reported by the execution server.",
            ),
        }
    )
    artifact_ref: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                positional=True,
                help="Artifact ref string as reported by runtime-debug-values.",
            ),
        }
    )
    export_root: str = field(
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--export-root",),
                help="Writable agent root directory receiving the export.",
            ),
        }
    )
    snapshot_store_ref: str | None = field(
        default=None,
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--snapshot-store-ref",),
                help="Optional snapshot store reference for materialization.",
            ),
        },
    )
    snapshot_store_backend: str | None = field(
        default=None,
        metadata={
            AGENT_CLI_ARGUMENT_METADATA_KEY: CliArgument(
                flags=("--snapshot-store-backend",),
                help="Optional snapshot store backend for materialization.",
            ),
        },
    )
    timeout_ms: int = OPENHCS_ZMQ_CONFIG.control_timeout_ms


@dataclass(frozen=True, slots=True)
class RuntimeDebugArtifactExportResult(ExecutionConnectionFields):
    """One debug artifact export's resulting exported reference."""

    schema_version: str
    debug_session_id: str
    artifact_ref: str
    export_root: str
    exported_ref: str | None = None
    errors: tuple[AgentError, ...] = ()
