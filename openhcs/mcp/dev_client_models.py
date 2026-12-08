from __future__ import annotations

import json
import os
from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, field, fields, is_dataclass, replace
from enum import Enum
from functools import singledispatch
from typing import ClassVar, Self, TextIO, TypeVar, cast, get_args

from python_introspect import JsonObject, JsonValue, dataclass_from_mapping

from formbridge.contracts import AgentError, AgentResultEnvelope
from formbridge.runtime_platform import AgentRuntimePlatform
from openhcs.agent.capabilities import get_agent_capability
from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
)
from openhcs.agent.dto.mcp import McpBoundaryFailure, McpFailurePayload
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


DeclaredPayloadT = TypeVar("DeclaredPayloadT")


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
class McpDevToolResult:
    """JSON-facing result for one MCP tool call."""

    tool: str
    mcp_error: bool
    payloads: tuple[object, ...]

    def decoded_for_rendering(self) -> McpDevToolResult:
        """Decode declared producer contracts once, independent of presentation."""
        try:
            capability = get_agent_capability(self.tool)
        except KeyError:
            return self
        contracts = capability.output_contract_types
        if not contracts:
            return self
        return replace(
            self,
            payloads=tuple(
                self._decode_payload(payload, contracts) for payload in self.payloads
            ),
        )

    @staticmethod
    def _decode_payload(payload, contracts):
        if not isinstance(payload, Mapping):
            # Already decoded: a declared record or a recorded failure.
            return payload
        # Declared contracts reject undeclared fields, so a tool-failure
        # payload never decodes as a success; only then is it read as one.
        rejections: list[AgentError] = []
        for contract in contracts:
            try:
                return dataclass_from_mapping(contract, payload)
            except (TypeError, ValueError) as error:
                rejections.append(
                    AgentError.from_exception("mcp_payload_invalid", error)
                )
        for boundary_contract in get_args(McpBoundaryFailure):
            try:
                return dataclass_from_mapping(boundary_contract, payload)
            except (TypeError, ValueError):
                pass
        # A payload rejected earlier is itself a recorded failure (its JSON
        # form keeps the cause and the payload as sent); decode it as one.
        try:
            return dataclass_from_mapping(McpDevPayloadFailure, payload)
        except (TypeError, ValueError):
            return McpDevPayloadFailure(payload, (*_agent_errors(payload), *rejections))

    def first_decoded_payload(self):
        """A missing or rejected payload is not a successful empty record."""
        if not self.payloads:
            return None
        return McpFailurePayload.reject_failure(self.payloads[0])

    def decoded_payload_as(
        self, output_contract: type[DeclaredPayloadT]
    ) -> DeclaredPayloadT | None:
        """Require the requested nominal member, not an external raw receipt."""
        payload = self.decoded_for_rendering().first_decoded_payload()
        return payload if isinstance(payload, output_contract) else None

    def diagnostic_errors(self) -> tuple[AgentError, ...]:
        errors = tuple(
            error for payload in self.payloads for error in _agent_errors(payload)
        )
        if self.mcp_error and not errors:
            return (AgentError(code="mcp_tool_error", message=f"{self.tool} failed."),)
        if not self.payloads and not errors:
            return (
                AgentError(
                    code="mcp_payload_missing",
                    message=f"{self.tool} returned no payload.",
                ),
            )
        return errors

    @classmethod
    def from_payload(
        cls,
        tool_name: str,
        result: Mapping[str, JsonValue],
    ) -> McpDevToolResult:
        return cls(
            tool=tool_name,
            mcp_error=result.get("isError") is True,
            payloads=_content_payloads(result),
        ).decoded_for_rendering()

    def has_errors(self) -> bool:
        """Return whether the tool or any structured agent payload failed."""
        return bool(self.diagnostic_errors())

    def agent_error_codes(self) -> tuple[str, ...]:
        """Project structured agent error codes without interpreting their domain."""

        return tuple(error.code for error in self.diagnostic_errors())

    def has_only_agent_error_code(self, code: str) -> bool:
        """Return whether every structured failure carries one declared code."""

        error_codes = self.agent_error_codes()
        return (
            not self.mcp_error
            and bool(error_codes)
            and all(error_code == code for error_code in error_codes)
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class McpDevResponse(ABC):
    """Shared JSON-facing envelope for fresh MCP dev-client responses."""

    server: McpDevServerIdentity
    errors: tuple[McpDevTransportFailure, ...] = ()

    def has_errors(self) -> bool:
        return bool(self.errors)

    @classmethod
    def from_transport_failure(
        cls,
        server_spec: McpDevServerSpec,
        phase: McpDevClientPhase,
        exception: Exception,
        *,
        server_stderr_tail: str | None = None,
    ) -> Self:
        return cls(
            server=McpDevServerIdentity.from_spec(server_spec),
            errors=(
                McpDevTransportFailure.from_exception(
                    phase,
                    exception,
                    server_stderr_tail=server_stderr_tail,
                ),
            ),
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class McpDevToolBatchResponse(McpDevResponse):
    """JSON-facing payload for one or more MCP tool calls."""

    results: tuple[McpDevToolResult, ...] = ()

    def has_errors(self) -> bool:
        return super(McpDevToolBatchResponse, self).has_errors() or any(
            result.has_errors() for result in self.results
        )

    @classmethod
    def for_rendering(
        cls,
        response: McpDevToolBatchResponse | JsonObject,
    ) -> McpDevToolBatchResponse:
        """Decode the external framing and selected DTOs once at view ingress."""
        framed = (
            response
            if isinstance(response, cls)
            else dataclass_from_mapping(cls, response)
        )
        return replace(
            framed,
            results=tuple(result.decoded_for_rendering() for result in framed.results),
        )

    def payload_for(self, capability: type[AgentCapabilityDeclaration]):
        result = next(
            (result for result in self.results if result.tool == capability.name), None
        )
        return None if result is None else result.first_decoded_payload()

    def diagnostic_errors(self) -> tuple[AgentError | McpDevTransportFailure, ...]:
        return (
            *self.errors,
            *(error for result in self.results for error in result.diagnostic_errors()),
        )

    @classmethod
    def from_results(
        cls,
        server_spec: McpDevServerSpec,
        results: tuple[McpDevToolResult, ...],
    ) -> McpDevToolBatchResponse:
        return cls(
            server=McpDevServerIdentity.from_spec(server_spec),
            results=results,
        )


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


@dataclass(frozen=True, slots=True, kw_only=True)
class McpDevToolListResponse(McpDevResponse):
    """JSON-facing payload for current-source MCP tool metadata."""

    tool_count: int = 0
    tools: tuple[McpDevToolMetadata, ...] = ()

    @classmethod
    def from_tools(
        cls,
        server_spec: McpDevServerSpec,
        tools: tuple[McpDevToolMetadata, ...],
    ) -> McpDevToolListResponse:
        return cls(
            server=McpDevServerIdentity.from_spec(server_spec),
            tool_count=len(tools),
            tools=tools,
        )


def _payload_from_text(text: str) -> JsonValue:
    try:
        return cast(JsonValue, json.loads(text))
    except json.JSONDecodeError:
        return {"text": text}


def _content_payloads(result: Mapping[str, JsonValue]) -> tuple[JsonValue, ...]:
    structured_content = result.get("structuredContent")
    if isinstance(structured_content, Mapping):
        return (cast(JsonValue, structured_content),)
    payloads: list[JsonValue] = []
    content_blocks = result.get("content")
    if not isinstance(content_blocks, list):
        raise McpDevProtocolError("MCP tool result did not contain a content list.")
    for content in content_blocks:
        if not isinstance(content, Mapping):
            raise McpDevProtocolError(
                "OpenHCS MCP dev client only supports object content blocks; "
                f"received {type(content).__name__}."
            )
        if content.get("type") != McpWireContentType.TEXT.value:
            raise RuntimeError(
                "OpenHCS MCP dev client only supports text tool responses; "
                f"received {content.get('type')!r}."
            )
        text = content.get("text")
        if not isinstance(text, str):
            raise McpDevProtocolError("MCP text content block did not contain text.")
        payloads.append(_payload_from_text(text))
    return tuple(payloads)


@singledispatch
def _agent_errors(value: object) -> tuple[AgentError, ...]:
    """One diagnostic descent mechanism over actual declared and JSON values.

    A record's diagnostics are its declared error lists. A single ``AgentError``
    held as a field (for example an action's ``disabled_error``) describes the
    record's content and is not a failure of the call, matching the JSON branch.
    """
    if is_dataclass(value) and not isinstance(value, type):
        return tuple(
            error
            for declaration in fields(value)
            if not declaration.metadata.get("diagnostic_opaque")
            and not isinstance(
                field_value := getattr(value, declaration.name), AgentError
            )
            for error in _agent_errors(field_value)
        )
    return ()


@_agent_errors.register(AgentError)
def _declared_agent_error(value: AgentError) -> tuple[AgentError, ...]:
    return (value,)


@_agent_errors.register(Mapping)
def _boundary_agent_errors(value: Mapping) -> tuple[AgentError, ...]:
    """JSON extension bags and unmigrated wire payloads remain real mappings."""
    errors = AgentResultEnvelope.error_items_from_serialized_mapping(value)
    projected: list[AgentError] = []
    for error in errors or ():
        try:
            projected.append(dataclass_from_mapping(AgentError, error))
        except (TypeError, ValueError) as exception:
            projected.append(
                AgentError.from_exception("mcp_diagnostic_invalid", exception)
            )
    projected.extend(
        error
        for child in value.values()
        if child is not errors
        for error in _agent_errors(child)
    )
    return tuple(projected)


@_agent_errors.register(list)
@_agent_errors.register(tuple)
def _sequence_agent_errors(value) -> tuple[AgentError, ...]:
    return tuple(error for child in value for error in _agent_errors(child))


def _contains_agent_error(value: object) -> bool:
    return bool(_agent_errors(value))


def _agent_error_codes(value: object) -> tuple[str, ...]:
    return tuple(error.code for error in _agent_errors(value))


def _command_failed(payload: JsonObject) -> bool:
    if _contains_agent_error(payload):
        return True
    results = payload.get("results")
    if isinstance(results, list):
        for result in results:
            if isinstance(result, dict):
                if result.get("mcp_error") is True:
                    return True
                if _contains_agent_error(result):
                    return True
    return False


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
