from __future__ import annotations

import json
from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, fields, is_dataclass, replace
from functools import singledispatch
from typing import Self, TypeVar, cast, get_args

from python_introspect import JsonObject, JsonValue, dataclass_from_mapping

from formbridge.contracts import AgentError, AgentResultEnvelope
from openhcs.agent.capabilities import get_agent_capability
from openhcs.agent.capability_declarations import AgentCapabilityDeclaration
from openhcs.agent.dto.mcp import McpBoundaryFailure, McpFailurePayload
from openhcs.mcp.dev_client_wire_models import (
    McpDevClientPhase,
    McpDevPayloadFailure,
    McpDevProtocolError,
    McpDevServerIdentity,
    McpDevServerSpec,
    McpDevToolMetadata,
    McpDevTransportFailure,
    McpWireContentType,
)


DeclaredPayloadT = TypeVar("DeclaredPayloadT")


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
