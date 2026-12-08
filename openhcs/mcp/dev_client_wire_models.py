from __future__ import annotations

import os
from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar, TextIO, cast

from python_introspect import JsonValue

from formbridge.contracts import AgentError
from formbridge.runtime_platform import AgentRuntimePlatform
from openhcs.agent.capability_declarations import (
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
)
from openhcs.agent.dto.mcp import McpFailurePayload
from openhcs.agent.path_policy import AgentPathPolicy
from openhcs.agent.ui_bridge_application import OpenHCSUiBridgeApplication
from openhcs.agent.ui_bridge_environment import UIConfigCacheEnvironment
from openhcs.core.execution.native_threading import native_thread_count_environment_keys
from openhcs.mcp.bootstrap import MCP_VERBOSE_ENVIRONMENT_VARIABLE
from openhcs.runtime.runtime_util.import_authority import OpenHCSRuntimeImportAuthority
from openhcs.utils.environment import OpenHCSProcessEnvironment

DEFAULT_CALL_TIMEOUT_SECONDS = 5.0


DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS = 30.0


MCP_TOOL_TIMEOUT_MARGIN_SECONDS = 5.0


MCP_DEV_TRANSPORT_FAILURE_HINT = (
    "The fresh OpenHCS MCP subprocess did not complete the requested stdio "
    "exchange. The dev client captures a bounded server stderr tail on "
    "transport failures so startup tracebacks remain visible without noisy "
    "successful calls."
)


class McpDevClientPhase(str, Enum):
    """Named phases for fresh-process MCP development diagnostics."""

    START_SERVER = "start_server"
    INITIALIZE = "initialize"
    LIST_TOOLS = "list_tools"
    CALL_TOOL = "call_tool"
    TEARDOWN = "teardown"


class McpWireMethod(str, Enum):
    """MCP JSON-RPC method names used by the dev-client transport."""

    INITIALIZE = "initialize"
    INITIALIZED = "notifications/initialized"
    PROGRESS = "notifications/progress"
    LIST_TOOLS = "tools/list"
    CALL_TOOL = "tools/call"

    @property
    def attaches_progress_token(self) -> bool:
        return self is McpWireMethod.CALL_TOOL

    @classmethod
    def is_progress_method(cls, method_name: object) -> bool:
        return method_name == cls.PROGRESS.value


class McpWireContentType(str, Enum):
    """MCP content block types consumed by the dev client."""

    TEXT = "text"


class McpWireProtocolVersion(str, Enum):
    """MCP protocol versions accepted by the local stdio dev client."""

    V_2024_11_05 = "2024-11-05"
    V_2025_03_26 = "2025-03-26"
    V_2025_06_18 = "2025-06-18"
    LATEST = "2025-11-25"

    @classmethod
    def supported_values(cls) -> frozenset[str]:
        return frozenset(version.value for version in cls)


class McpDevJsonRpcError(RuntimeError):
    """JSON-RPC error returned by the fresh MCP subprocess."""

    def __init__(self, method: McpWireMethod, error: Mapping[str, JsonValue]) -> None:
        self.method = method
        self.error = error
        message = error.get("message")
        code = error.get("code")
        super().__init__(f"{method.value} failed with code {code}: {message}")


class McpDevProtocolError(RuntimeError):
    """Malformed or unsupported MCP wire response."""


@dataclass(frozen=True, slots=True)
class McpDevServerSpec:
    """Command used to launch the active checkout MCP server."""

    python_executable: str
    module_name: str = "openhcs.mcp"
    surface_profile: LocalCapabilitySurfaceProfile = field(
        default_factory=FullLocalCapabilitySurfaceProfile
    )
    mcp_environment_keys: ClassVar[tuple[str, ...]] = (
        MCP_VERBOSE_ENVIRONMENT_VARIABLE,
    )

    def environment(self) -> dict[str, str]:
        """Environment entries inherited by the fresh MCP subprocess."""
        return (
            AgentRuntimePlatform.current().project_child_process_environment(
                os.environ,
                include_graphical_session=True,
                additional_keys=(
                    *self.mcp_environment_keys,
                    *AgentPathPolicy.environment_keys(),
                    *OpenHCSUiBridgeApplication.descriptor_environment_keys(),
                    *UIConfigCacheEnvironment.child_process_environment_keys(),
                    *OpenHCSProcessEnvironment.child_process_environment_keys(),
                    *native_thread_count_environment_keys(),
                ),
            )
        )

    def process_args(self) -> tuple[str, ...]:
        return (
            *OpenHCSRuntimeImportAuthority.current().module_process_arguments(
                self.module_name
            ),
            "--surface",
            self.surface_profile.name,
        )


@dataclass(frozen=True, slots=True)
class McpDevServerIdentity:
    """JSON-facing identity for the fresh MCP subprocess."""

    command: str
    module: str

    @classmethod
    def from_spec(cls, server_spec: McpDevServerSpec) -> McpDevServerIdentity:
        return cls(
            command=server_spec.python_executable,
            module=server_spec.module_name,
        )


@dataclass(frozen=True, slots=True)
class McpDevTransportCause:
    """One exception node from an MCP dev-client transport failure."""

    exception_type: str
    message: str

    @classmethod
    def from_exception(cls, exception: BaseException) -> McpDevTransportCause:
        return cls(
            exception_type=type(exception).__name__,
            message=str(exception),
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class McpDevTransportFailure:
    """Structured dev-client transport failure reported as JSON."""

    code: str
    message: str
    hint: str
    phase: McpDevClientPhase
    exception_type: str
    causes: tuple[McpDevTransportCause, ...]
    server_stderr_tail: str | None = None

    @classmethod
    def from_exception(
        cls,
        phase: McpDevClientPhase,
        exception: BaseException,
        *,
        server_stderr_tail: str | None = None,
    ) -> McpDevTransportFailure:
        causes = tuple(
            McpDevTransportCause.from_exception(cause)
            for cause in _transport_failure_leaf_causes(exception)
        )
        return cls(
            code="mcp_transport_failed",
            phase=phase,
            exception_type=type(exception).__name__,
            message=str(exception),
            causes=causes,
            hint=MCP_DEV_TRANSPORT_FAILURE_HINT,
            server_stderr_tail=server_stderr_tail,
        )


@dataclass(frozen=True, slots=True)
class McpDevPayloadFailure(McpFailurePayload):
    """Rejected response contract, keeping the payload exactly as it was sent."""

    payload: JsonValue = field(metadata={"diagnostic_opaque": True})
    errors: tuple[AgentError, ...]

    def __post_init__(self) -> None:
        if not self.errors:
            raise ValueError("A rejected MCP payload requires its diagnostic cause.")


@dataclass(frozen=True, slots=True)
class McpDevToolMetadata:
    """JSON-facing metadata for one advertised MCP tool."""

    name: str
    description: str | None
    input_schema: JsonValue
    title: str | None = None
    annotations: JsonValue | None = None
    output_schema: JsonValue | None = None
    meta: JsonValue | None = None


def _transport_failure_leaf_causes(
    exception: BaseException,
) -> tuple[BaseException, ...]:
    if isinstance(exception, BaseExceptionGroup):
        return tuple(
            leaf
            for child in exception.exceptions
            for leaf in _transport_failure_leaf_causes(child)
        )
    return (exception,)


@dataclass(frozen=True)
class _JsonRpcIncomingMessage:
    method: JsonValue = None
    id: JsonValue = None
    error: JsonValue = None
    result: JsonValue = None

    @classmethod
    def from_mapping(cls, response: Mapping[str, JsonValue]) -> _JsonRpcIncomingMessage:
        return cls(
            method=response.get("method"),
            id=response.get("id"),
            error=response.get("error"),
            result=response.get("result"),
        )


def captured_server_stderr_tail(
    server_stderr: TextIO,
    max_chars: int = 12_000,
) -> str | None:
    """Return a bounded stderr tail from a captured MCP subprocess stream."""
    try:
        server_stderr.flush()
        server_stderr.seek(0)
        stderr_text = server_stderr.read()
    except (OSError, ValueError):
        return None
    if not stderr_text:
        return None
    return stderr_text[-max_chars:]


@dataclass(frozen=True)
class _McpWireToolRecord:
    name: JsonValue = None
    description: JsonValue = None
    inputSchema: JsonValue = None
    title: JsonValue = None
    annotations: JsonValue = None
    outputSchema: JsonValue = None
    _meta: JsonValue = None

    def to_metadata(self) -> McpDevToolMetadata:
        name = self.name
        if not isinstance(name, str):
            raise McpDevProtocolError("MCP tool metadata did not contain a string name.")
        description = self.description
        if description is not None and not isinstance(description, str):
            raise McpDevProtocolError(
                "MCP tool metadata description was neither a string nor null."
            )
        input_schema = self.inputSchema
        if not isinstance(input_schema, Mapping):
            raise McpDevProtocolError(
                "MCP tool metadata did not contain an object inputSchema."
            )
        title = self.title
        if title is not None and not isinstance(title, str):
            raise McpDevProtocolError("MCP tool metadata title was not a string or null.")
        annotations = self.annotations
        if annotations is not None and not isinstance(annotations, Mapping):
            raise McpDevProtocolError("MCP tool annotations were not an object or null.")
        output_schema = self.outputSchema
        if output_schema is not None and not isinstance(output_schema, Mapping):
            raise McpDevProtocolError("MCP tool outputSchema was not an object or null.")
        meta = self._meta
        if meta is not None and not isinstance(meta, Mapping):
            raise McpDevProtocolError("MCP tool _meta was not an object or null.")
        return McpDevToolMetadata(
            name=name,
            description=description,
            input_schema=cast(JsonValue, input_schema),
            title=title,
            annotations=cast(JsonValue, annotations),
            output_schema=cast(JsonValue, output_schema),
            meta=cast(JsonValue, meta),
        )


def mcp_tool_metadata_from_wire(
    tool: Mapping[str, JsonValue],
) -> McpDevToolMetadata:
    """Project one MCP tools/list record into the dev-client response DTO."""
    return _McpWireToolRecord(
        name=tool.get("name"),
        description=tool.get("description"),
        inputSchema=tool.get("inputSchema"),
        title=tool.get("title"),
        annotations=tool.get("annotations"),
        outputSchema=tool.get("outputSchema"),
        _meta=tool.get("_meta"),
    ).to_metadata()


def mcp_tool_timeout_seconds(
    request_timeout_ms: int,
    *,
    timeout_seconds: float,
) -> float:
    """Keep a client tool call outside its request-owned operation timeout."""

    request_timeout_seconds = request_timeout_ms / 1000.0
    return max(
        timeout_seconds,
        request_timeout_seconds + MCP_TOOL_TIMEOUT_MARGIN_SECONDS,
    )
