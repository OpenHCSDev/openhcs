"""Shared primitives for the MCP dev client."""

from __future__ import annotations

import argparse
import asyncio
import inspect
import json
import os
import subprocess
import time
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from contextlib import AsyncExitStack, asynccontextmanager
from dataclasses import dataclass, field, fields, is_dataclass, replace
from enum import Enum
from functools import singledispatch
from pathlib import Path
from typing import ClassVar, Self, TextIO, TypeVar, cast, get_args, get_type_hints

from metaclass_registry import AutoRegisterMeta
from python_introspect import (
    JsonObject,
    JsonValue,
    dataclass_from_mapping,
    is_enum_type,
    optional_member_type,
    signature_analysis_target,
    to_jsonable,
)
from openhcs.core.util.jsonable import Jsonable
from zmqruntime.config import TransportMode

from openhcs import __version__ as OPENHCS_VERSION
from openhcs.agent.dto.session import DatasetRowState
from openhcs.agent.capabilities import (
    AgentCapabilityDeclaration,
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
    get_agent_capability,
)
from formbridge.contracts import AgentCliRequest, AgentError, AgentResultEnvelope
from openhcs.agent.dto.mcp import McpBoundaryFailure, McpToolErrorResult
from formbridge.bridge.dto import (
    AllFields,
    DefaultDiffFields,
    DirtyFields,
    InheritedFields,
    RawResolvedFields,
    SemanticFields,
    UiBridgeOperationRef,
    UiBridgeOperationStatus,
    UiBridgeOperationWaitRequest,
    UiObjectStateFieldFilter,
    UiStateSurfaceDocument,
    UiStateSurfaceRequest,
)
from openhcs.agent.dto.ui_bridge import (
    UiPlateManagerState,
    UiSelectedPlateWorkflowKind,
    UiSelectedPlateWorkflowRequest,
    UiSelectedPlateWorkflowResult,
)
from openhcs.agent.dto.viewer import VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
from openhcs.agent.path_policy import AgentPathPolicy
from formbridge.runtime_platform import AgentRuntimePlatform
from openhcs.agent.ui_bridge_application import OpenHCSUiBridgeApplication
from openhcs.core.axes.component_filters import ComponentFilters
from openhcs.core.execution.execution_state import (
    ManagerExecutionState,
)
from openhcs.core.execution.native_threading import native_thread_count_environment_keys
from openhcs.core.plate.plate_file_inventory import ALL_PLATE_FILE_KINDS
from openhcs.mcp.bootstrap import (
    MCP_SERVE_TRANSPORT_ARGUMENT,
    MCP_SERVE_TRANSPORT_SOCKET,
    MCP_SOCKET_PATH_ARGUMENT,
    MCP_VERBOSE_ENVIRONMENT_VARIABLE,
)
from openhcs.mcp.control_timeout import (
    McpControlTimeoutPolicy,
    McpUiBridgeTimeoutPolicy,
    McpViewerTimeoutPolicy,
)
from openhcs.agent.ui_bridge_environment import UIConfigCacheEnvironment
from openhcs.mcp.socket import (
    MCP_SOCKET_SESSION_LOG_FILE_NAME,
    mcp_dev_socket_path,
    probe_socket_alive,
    wait_for_socket,
)
from openhcs.runtime.runtime_util.import_authority import OpenHCSRuntimeImportAuthority
from openhcs.utils.environment import BOOL_TRUE_STRINGS, OpenHCSProcessEnvironment
from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.authoring.session.operations import SessionOperation
from openhcs.authoring.session.operations.datasets import DatasetWorkflowOperation

from mcp.types import ProgressNotification

DEFAULT_CALL_TIMEOUT_SECONDS = 5.0
DEFAULT_REGISTRY_DISCOVERY_TIMEOUT_SECONDS = 30.0
MCP_TOOL_TIMEOUT_MARGIN_SECONDS = 5.0
DEFAULT_WORKFLOW_POLL_INTERVAL_SECONDS = 0.5
DEFAULT_WORKFLOW_POLL_TIMEOUT_SECONDS = 30.0
AliasValueT = TypeVar("AliasValueT")
DeclaredPayloadT = TypeVar("DeclaredPayloadT")
MCP_DEV_TRANSPORT_FAILURE_HINT = (
    "The fresh OpenHCS MCP subprocess did not complete the requested stdio "
    "exchange. The dev client captures a bounded server stderr tail on "
    "transport failures so startup tracebacks remain visible without noisy "
    "successful calls."
)


class McpDevCliUsageError(argparse.ArgumentTypeError, ValueError):
    """Local command-line validation failure before an MCP call is made."""


class OptionValuePresence(ABC):
    """Presence family for option_value in resolve_positional_option_alias."""

    def for_option_value_resolve_positional_option_alias(self, positional_value, value_name: str, option_name: str) -> None:
        """Apply option_value presence in resolve_positional_option_alias."""
        pass

    @abstractmethod
    def for_option_value_resolve_positional_option_alias_2(self, positional_value, default):
        ...

    @classmethod
    def from_optional(cls, value: AliasValueT | None) -> OptionValuePresence:
        return AbsentOptionValuePresence() if value is None else HeldOptionValuePresence(value)


@dataclass(frozen=True)
class AbsentOptionValuePresence(OptionValuePresence):
    """Absent `OptionValuePresence` carrying no value."""

    def for_option_value_resolve_positional_option_alias_2(self, positional_value, default):
        if positional_value is not None:
            return positional_value
        return default


@dataclass(frozen=True)
class HeldOptionValuePresence(OptionValuePresence):
    """Held `OptionValuePresence` carrying its present value."""

    value: AliasValueT

    def for_option_value_resolve_positional_option_alias(self, positional_value, value_name: str, option_name: str) -> None:
        if positional_value != self.value:
            raise McpDevCliUsageError(f'Cannot pass both positional {value_name} and {option_name} with different values.')

    def for_option_value_resolve_positional_option_alias_2(self, positional_value, default):
        return self.value


def resolve_positional_option_alias(
    positional_value: AliasValueT | None,
    option_value: OptionValuePresence,
    *,
    default: AliasValueT | None,
    value_name: str,
    option_name: str,
) -> AliasValueT | None:
    """Resolve one CLI convenience pair without duplicating request semantics."""
    if positional_value is not None:
        option_value.for_option_value_resolve_positional_option_alias(positional_value, value_name, option_name)
    return option_value.for_option_value_resolve_positional_option_alias_2(positional_value, default)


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


class WorkflowPollSummaryStatus(ABC, metaclass=AutoRegisterMeta):
    """Machine-readable selected-workflow polling outcome; ``name`` is its spelling."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None

    @classmethod
    def handle_mcp_error(cls) -> bool:
        """Dispatch behavior for mcp_error."""
        return True

    @classmethod
    def handle_poll_workflow_state(cls) -> bool:
        """Dispatch behavior for _poll_workflow_state."""
        return False


class PollCompleted(WorkflowPollSummaryStatus):
    name = "completed"

    @classmethod
    def handle_mcp_error(cls) -> bool:
        return False

    @classmethod
    def handle_poll_workflow_state(cls) -> bool:
        return True


class PollFailed(WorkflowPollSummaryStatus):
    name = "failed"


class PollTimedOut(WorkflowPollSummaryStatus):
    name = "timeout"


class PollSkipped(WorkflowPollSummaryStatus):
    name = "skipped"


class WorkflowPollSkipReason(str, Enum):
    """Machine-readable reason selected-workflow polling did not start."""

    poll_status: type[WorkflowPollSummaryStatus]

    WORKFLOW_NOT_ACCEPTED = (
        "workflow_not_accepted",
        PollSkipped,
    )
    WORKFLOW_TOOL_ERROR = (
        "workflow_tool_error",
        PollSkipped,
    )
    OPERATION_RECEIPT_MISSING = (
        "operation_receipt_missing",
        PollFailed,
    )
    OPERATION_RECEIPT_FAILED = (
        "operation_receipt_failed",
        PollFailed,
    )
    OPERATION_RECEIPT_TIMEOUT = (
        "operation_receipt_timeout",
        PollTimedOut,
    )

    def __new__(
        cls,
        value: str,
        poll_status: type[WorkflowPollSummaryStatus],
    ) -> WorkflowPollSkipReason:
        member = str.__new__(cls, value)
        member._value_ = value
        member.poll_status = poll_status
        return member


@dataclass(frozen=True, slots=True)
class McpDevToolCall:
    """One MCP tool invocation issued against a fresh stdio server."""

    name: str
    arguments: dict[str, JsonValue]

    def require_surface_profile(
        self,
        profile: LocalCapabilitySurfaceProfile,
    ) -> None:
        """Reject a call absent from the selected declaration-derived surface."""

        try:
            capability = get_agent_capability(self.name)
        except KeyError as exc:
            raise McpDevCliUsageError(
                f"{self.name!r} is not a declared current-source OpenHCS capability."
            ) from exc
        if capability.supports_surface_profile(profile):
            return
        supported_profiles = LocalCapabilitySurfaceProfile.names_including(capability)
        surface_options = ", ".join(
            f"--surface {surface_name}" for surface_name in supported_profiles
        )
        raise McpDevCliUsageError(
            f"{self.name!r} is not available on the {profile.name!r} MCP surface. "
            f"Use one of: {surface_options}."
        )


class McpToolArgumentRecord(ABC):
    """Nominal record that can project to MCP tool arguments."""

    @abstractmethod
    def as_tool_arguments(self) -> dict[str, JsonValue]:
        """Return the sparse JSON object passed to an MCP tool."""


class McpToolArguments:
    """Project typed command payloads to MCP tool argument mappings."""

    @staticmethod
    def from_payload(payload: JsonValue) -> dict[str, JsonValue]:
        if not isinstance(payload, dict):
            raise TypeError("MCP tool arguments must project to a JSON object.")
        return payload

    @classmethod
    def from_record(
        cls,
        payload: McpToolArgumentRecord,
    ) -> dict[str, JsonValue]:
        return cls.from_payload(payload.as_tool_arguments())


class TimeoutMsPresence(ABC):
    """Presence family for timeout_ms in McpTimeoutValidatedArguments.validated_timeout_ms."""

    def for_timeout_ms_validated_timeout_ms(self, owner: type[McpTimeoutValidatedArguments]) -> int | None:
        """Apply timeout_ms presence in McpTimeoutValidatedArguments.validated_timeout_ms."""
        pass

    @classmethod
    def from_optional(cls, value: int | None) -> TimeoutMsPresence:
        return AbsentTimeoutMsPresence() if value is None else HeldTimeoutMsPresence(value)


@dataclass(frozen=True)
class AbsentTimeoutMsPresence(TimeoutMsPresence):
    """Absent `TimeoutMsPresence` carrying no value."""


@dataclass(frozen=True)
class HeldTimeoutMsPresence(TimeoutMsPresence):
    """Held `TimeoutMsPresence` carrying its present value."""

    value: int

    def for_timeout_ms_validated_timeout_ms(self, owner: type[McpTimeoutValidatedArguments]) -> int | None:
        try:
            return owner.timeout_policy.resolve(self.value)
        except ValueError as exc:
            raise McpDevCliUsageError(f'{owner.timeout_option_name}: {exc}') from exc


class McpTimeoutValidatedArguments:
    """Shared CLI-side timeout validation for MCP control argument records."""

    timeout_policy: ClassVar[type[McpControlTimeoutPolicy]]
    timeout_option_name: ClassVar[str] = "--timeout-ms"

    @classmethod
    def validated_timeout_ms(cls, timeout_ms: TimeoutMsPresence) -> int | None:
        return timeout_ms.for_timeout_ms_validated_timeout_ms(cls)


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


@dataclass(frozen=True, kw_only=True)
class CodeMessageMixin:
    """Shared code, message, hint declarations."""

    __slots__ = ()

    code: str
    message: str
    hint: str


@dataclass(frozen=True, slots=True, kw_only=True)
class McpDevTransportFailure(CodeMessageMixin):
    """Structured dev-client transport failure reported as JSON."""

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
class McpDevPayloadFailure:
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
        payload = self.payloads[0]
        return (
            None
            if isinstance(payload, (McpDevPayloadFailure, McpToolErrorResult))
            else payload
        )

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


class BaselinePresence(ABC):
    """Presence family for baseline in WorkflowStatePollPolicy.can_evaluate."""

    @abstractmethod
    def for_baseline_can_evaluate(self, result: McpDevToolResult, owner: WorkflowStatePollPolicy) -> bool:
        """Apply baseline presence in WorkflowStatePollPolicy.can_evaluate."""
        ...

    @classmethod
    def from_optional(cls, value: WorkflowPollBaseline | None) -> BaselinePresence:
        return AbsentBaselinePresence() if value is None else HeldBaselinePresence(value)


@dataclass(frozen=True)
class AbsentBaselinePresence(BaselinePresence):
    """Absent `BaselinePresence` carrying no value."""

    def for_baseline_can_evaluate(self, result: McpDevToolResult, owner: WorkflowStatePollPolicy) -> bool:
        return True


@dataclass(frozen=True)
class HeldBaselinePresence(BaselinePresence):
    """Held `BaselinePresence` carrying its present value."""

    value: WorkflowPollBaseline

    def for_baseline_can_evaluate(self, result: McpDevToolResult, owner: WorkflowStatePollPolicy) -> bool:
        return self.value.changed_by(result) or owner.operation.terminal_state_is_idempotent


@dataclass(frozen=True, slots=True)
class WorkflowStatePollPolicy:
    """Terminal-state policy for one selected dataset workflow step."""

    operation: type[DatasetWorkflowOperation]

    @classmethod
    def from_workflow_text(cls, workflow: str) -> WorkflowStatePollPolicy:
        operation = SessionOperation.named(UiSelectedPlateWorkflowKind(workflow).value)
        if not issubclass(operation, DatasetWorkflowOperation):
            raise TypeError(f"{workflow!r} is not a dataset workflow step.")
        return cls(operation=operation)

    def can_evaluate(
        self,
        result: McpDevToolResult,
        baseline: BaselinePresence,
    ) -> bool:
        """Return whether this observation can prove workflow terminality."""

        return (
            baseline.for_baseline_can_evaluate(result, self)
        )


@dataclass(frozen=True, slots=True)
class WorkflowPollSummary(Jsonable):
    """Structured selected-workflow polling summary for agent recovery logic."""

    tool_name: ClassVar[str] = "mcp_dev_selected_workflow_poll"
    workflow: str | None
    status: type[WorkflowPollSummaryStatus]
    poll_requested: bool
    poll_completed: bool
    poll_count: int
    target_scope_ids: tuple[str, ...]
    skip_reason: WorkflowPollSkipReason | None
    action_status: str | None
    transient_poll_error_count: int = 0

    @property
    def mcp_error(self) -> bool:
        return self.status.handle_mcp_error()

    def as_payload(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {
            "poll_status": self.status.name,
            "poll_requested": self.poll_requested,
            "poll_completed": self.poll_completed,
            "poll_count": self.poll_count,
            "target_scope_ids": list(self.target_scope_ids),
        }
        if self.workflow is not None:
            payload["workflow"] = self.workflow
        if self.skip_reason is not None:
            payload["skip_reason"] = self.skip_reason.value
        if self.action_status is not None:
            payload["action_status"] = self.action_status
        if self.transient_poll_error_count:
            payload["transient_poll_error_count"] = self.transient_poll_error_count
        return payload

    def to_jsonable(self) -> JsonValue:
        """The owning summary preserves its existing external CLI projection."""
        return self.as_payload()


@dataclass(frozen=True, slots=True)
class WorkflowPollBaseline:
    """State-surface identity captured before dispatching a UI workflow."""

    revision_token: str | None
    object_state_token: int | None

    @classmethod
    def from_result(
        cls,
        result: McpDevToolResult,
    ) -> WorkflowPollBaseline | None:
        state = plate_manager_state(result)
        if state is None:
            return None
        return cls(
            revision_token=state.current_revision_token,
            object_state_token=state.object_state_token,
        )

    def changed_by(self, result: McpDevToolResult) -> bool:
        state = plate_manager_state(result)
        if state is None:
            return False
        return state.for_state_changed_by(self)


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


@dataclass(frozen=True, slots=True)
class ViewerConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for viewer control tools."""

    timeout_policy = McpViewerTimeoutPolicy

    port: int
    host: str
    transport_mode: TransportMode | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        allow_positional_value_after_port_option: bool = False,
    ) -> ViewerConnectionArguments:
        return cls(
            port=viewer_port_argument(
                args,
                allow_positional_value_after_port_option=(
                    allow_positional_value_after_port_option
                ),
            ),
            host=args.host,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            timeout_ms=cls.validated_timeout_ms(TimeoutMsPresence.from_optional(args.timeout_ms)),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {
            "port": self.port,
            "host": self.host,
        }
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload

    def for_connection_args_calls_from_args(self):
        """Handle connection_args presence for ViewerPayloadsCommandSpec.calls_from_args."""
        return VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT if self.timeout_ms is None else self.timeout_ms

    def for_connection_args_tool_arguments(self):
        """Handle connection_args presence for SnapshotViewerCommandSpec.tool_arguments."""
        return VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT if self.timeout_ms is None else self.timeout_ms

    def for_connection_args_tool_arguments_2(self):
        """Handle connection_args presence for ViewerStateCommandSpec.tool_arguments."""
        return VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT if self.timeout_ms is None else self.timeout_ms

    def for_connection_tool_arguments(self):
        """Handle connection presence for ValidateViewerCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_2(self):
        """Handle connection presence for ViewerRoisCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_3(self):
        """Handle connection presence for SampleViewerImageCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_4(self):
        """Handle connection presence for NavigateViewerCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_5(self):
        """Handle connection presence for IsolateViewerCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_6(self):
        """Handle connection presence for ViewerIntensityWindowCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT

    def for_connection_tool_arguments_7(self):
        """Handle connection presence for SetViewerViewportCommandSpec.tool_arguments."""
        return self.timeout_ms if self.timeout_ms is not None else VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT


@dataclass(frozen=True, slots=True)
class UiConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for UI bridge tools."""

    timeout_policy = McpUiBridgeTimeoutPolicy

    host: str | None
    port: int | None
    transport_mode: TransportMode | None
    auth_token: str | None
    descriptor_file_path: str | None
    bridge_instance_id: str | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        timeout_ms: int | None,
    ) -> UiConnectionArguments:
        return cls(
            host=args.host,
            port=args.port,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            auth_token=args.auth_token,
            descriptor_file_path=args.descriptor_file_path,
            bridge_instance_id=args.bridge_instance_id,
            timeout_ms=cls.validated_timeout_ms(TimeoutMsPresence.from_optional(timeout_ms)),
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {}
        if self.host is not None:
            payload["host"] = self.host
        if self.port is not None:
            payload["port"] = self.port
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.auth_token is not None:
            payload["auth_token"] = self.auth_token
        if self.descriptor_file_path is not None:
            payload["descriptor_file_path"] = self.descriptor_file_path
        if self.bridge_instance_id is not None:
            payload["bridge_instance_id"] = self.bridge_instance_id
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload


@dataclass(frozen=True, slots=True)
class UiToolArguments(McpToolArgumentRecord):
    """Typed top-level arguments for UI bridge tools that only need connection."""

    connection: UiConnectionArguments

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {"connection": self.connection.as_tool_arguments()}


def parse_json_object(argument_text: str) -> dict[str, JsonValue]:
    """Parse a JSON object for MCP tool arguments."""
    try:
        value = cast(JsonValue, json.loads(argument_text))
    except json.JSONDecodeError as exc:
        raise McpDevCliUsageError(
            f"MCP tool arguments must be valid JSON: {exc}"
        ) from exc
    if not isinstance(value, dict):
        raise McpDevCliUsageError("MCP tool arguments must be a JSON object.")
    return value


def request_field_parameter(
    request_type: type,
    field_name: str,
) -> inspect.Parameter:
    """Return one DTO from_fields parameter used by CLI projection."""
    return request_factory_parameter(request_type.from_fields, field_name)


def request_factory_parameter(
    request_factory,
    field_name: str,
) -> inspect.Parameter:
    """Return one DTO factory parameter used by CLI projection."""
    return inspect.signature(request_factory).parameters[field_name]


def request_factory_argument_type(
    request_factory,
    field_name: str,
) -> Callable[[str], object] | None:
    """Return an argparse text decoder from the declared DTO annotation."""

    annotation = get_type_hints(
        inspect.unwrap(signature_analysis_target(request_factory))
    )[field_name]
    annotation = optional_member_type(annotation) or annotation
    if annotation in {str, int, float} or is_enum_type(annotation):
        return cast(type, annotation)
    if is_dataclass(annotation):
        return parse_json_object
    return None


def request_field_argument_type(
    request_type: type,
    field_name: str,
) -> Callable[[str], object] | None:
    """Return a primitive argparse type from a DTO from_fields annotation."""
    return request_factory_argument_type(request_type.from_fields, field_name)


def request_field_bool_default(request_type: type, field_name: str) -> bool:
    """Return a bool argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if type(default) is not bool:
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not a bool")
    return default


def request_field_int_default(request_type: type, field_name: str) -> int:
    """Return an int argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if type(default) is not int:
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not an int")
    return default


def request_field_string_default(request_type: type, field_name: str) -> str:
    """Return a string argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if not isinstance(default, str):
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not a string")
    return default


class RequestedKindPresence(ABC):
    """Presence family for requested_kind in plate_file_stream_kind_argument."""

    @abstractmethod
    def for_requested_kind_plate_file_stream_kind_argument(self, file_paths: Sequence[str], request_type: type) -> str:
        """Apply requested_kind presence in plate_file_stream_kind_argument."""
        ...

    @classmethod
    def from_optional(cls, value: str | None) -> RequestedKindPresence:
        return AbsentRequestedKindPresence() if value is None else HeldRequestedKindPresence(value)


@dataclass(frozen=True)
class AbsentRequestedKindPresence(RequestedKindPresence):
    """Absent `RequestedKindPresence` carrying no value."""

    def for_requested_kind_plate_file_stream_kind_argument(self, file_paths: Sequence[str], request_type: type) -> str:
        if file_paths:
            return ALL_PLATE_FILE_KINDS
        return request_field_string_default(request_type, 'kind')


@dataclass(frozen=True)
class HeldRequestedKindPresence(RequestedKindPresence):
    """Held `RequestedKindPresence` carrying its present value."""

    value: str

    def for_requested_kind_plate_file_stream_kind_argument(self, file_paths: Sequence[str], request_type: type) -> str:
        return self.value


def plate_file_stream_kind_argument(
    request_type: type,
    requested_kind: RequestedKindPresence,
    file_paths: Sequence[str],
) -> str:
    """Resolve the CLI stream-kind default through the request DTO."""
    return requested_kind.for_requested_kind_plate_file_stream_kind_argument(file_paths, request_type)


def add_request_field_option(
    parser: argparse.ArgumentParser,
    request_type: type,
    field_name: str,
    *flags: str,
    **kwargs,
) -> None:
    """Add a CLI option whose default/type comes from a request DTO field."""
    parameter = request_field_parameter(request_type, field_name)
    if "default" not in kwargs and parameter.default is not inspect.Parameter.empty:
        kwargs["default"] = parameter.default
    if "type" not in kwargs and "action" not in kwargs:
        argument_type = request_field_argument_type(request_type, field_name)
        if argument_type is not None:
            kwargs["type"] = argument_type
    parser.add_argument(*flags, **kwargs)


def add_component_filter_option(parser: argparse.ArgumentParser) -> None:
    """Add the repeatable ``--filter axis=value`` option for component filters."""

    parser.add_argument(
        "--filter",
        dest="component_filters",
        action="append",
        default=[],
        metavar="AXIS=VALUE",
        help="Keep files whose AXIS holds VALUE; repeat for more values or axes.",
    )


def component_filter_argument(args: argparse.Namespace) -> dict[str, list[str]]:
    """Read ``--filter`` assignments into the request's component_filters."""


    return ComponentFilters.from_assignments(args.component_filters).as_mapping()


def add_request_factory_option(
    parser: argparse.ArgumentParser,
    request_factory,
    field_name: str,
    *flags: str,
    **kwargs,
) -> None:
    """Add a CLI option whose default/type comes from a request factory field."""
    parameter = request_factory_parameter(request_factory, field_name)
    if "dest" not in kwargs and flags and all(flag.startswith("-") for flag in flags):
        kwargs["dest"] = field_name
    if "default" not in kwargs and parameter.default is not inspect.Parameter.empty:
        kwargs["default"] = parameter.default
    if "type" not in kwargs and "action" not in kwargs:
        argument_type = request_factory_argument_type(request_factory, field_name)
        if argument_type is not None:
            kwargs["type"] = argument_type
    parser.add_argument(*flags, **kwargs)


def parse_cli_json_value(argument_text: str) -> JsonValue:
    """Parse a CLI scalar/container value, falling back to a string literal."""
    try:
        return cast(JsonValue, json.loads(argument_text))
    except json.JSONDecodeError:
        return argument_text


class ArgumentTextPresence(ABC):
    """Presence family for argument_text in parse_optional_json_object."""

    def for_argument_text_parse_optional_json_object(self) -> dict[str, JsonValue] | None:
        """Apply argument_text presence in parse_optional_json_object."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> ArgumentTextPresence:
        return AbsentArgumentTextPresence() if value is None else HeldArgumentTextPresence(value)


@dataclass(frozen=True)
class AbsentArgumentTextPresence(ArgumentTextPresence):
    """Absent `ArgumentTextPresence` carrying no value."""


@dataclass(frozen=True)
class HeldArgumentTextPresence(ArgumentTextPresence):
    """Held `ArgumentTextPresence` carrying its present value."""

    value: str

    def for_argument_text_parse_optional_json_object(self) -> dict[str, JsonValue] | None:
        return parse_json_object(self.value)


def parse_optional_json_object(
    argument_text: ArgumentTextPresence,
) -> dict[str, JsonValue] | None:
    return argument_text.for_argument_text_parse_optional_json_object()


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


async def call_mcp_tool(
    session: McpDevStdioSession,
    call: McpDevToolCall,
    timeout_seconds: float,
) -> McpDevToolResult:
    call.require_surface_profile(session.server_spec.surface_profile)
    result = await session.call_tool(
        call.name,
        call.arguments,
        timeout_seconds=timeout_seconds,
    )
    return McpDevToolResult.from_payload(call.name, result)


def require_json_object_payload(value: JsonValue) -> JsonObject:
    """Require a top-level JSON object after shared agent serialization."""
    if not isinstance(value, Mapping):
        raise TypeError(
            "MCP dev-client responses must serialize to a JSON object; "
            f"received {type(value).__name__}."
        )
    return cast(JsonObject, value)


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


class McpDevStdioSession:
    """Minimal MCP JSON-RPC stdio transport reusable across dev-client commands."""

    stdout_read_chunk_bytes: ClassVar[int] = 64 * 1024
    teardown_timeout_seconds: ClassVar[float] = 2.0

    def __init__(self, server_spec: McpDevServerSpec, server_stderr: TextIO) -> None:
        self.server_spec = server_spec
        self.server_stderr = server_stderr
        self.process: asyncio.subprocess.Process | None = None
        self.request_id = 0
        self._stdout_buffer = bytearray()

    async def __aenter__(self) -> McpDevStdioSession:
        self.process = await asyncio.create_subprocess_exec(
            self.server_spec.python_executable,
            *self.server_spec.process_args(),
            stdin=asyncio.subprocess.PIPE,
            stdout=asyncio.subprocess.PIPE,
            stderr=self.server_stderr,
            env=self.server_spec.environment(),
        )
        return self

    async def __aexit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback,
    ) -> None:
        del exc_type, exc_value, traceback
        process = self.require_process()
        # EOF is the stdio server's normal shutdown request. Give its original
        # resource owners the existing teardown budget before sending a signal.
        # Pipe closure and graceful exit share one deadline, not two waits.
        try:
            async with asyncio.timeout(self.teardown_timeout_seconds):
                if process.stdin is not None:
                    process.stdin.close()
                    try:
                        await process.stdin.wait_closed()
                    except BrokenPipeError:
                        pass
                await process.wait()
        except asyncio.TimeoutError:
            pass
        if process.returncode is None:
            try:
                process.terminate()
            except ProcessLookupError:
                pass
            try:
                await asyncio.wait_for(
                    process.wait(), timeout=self.teardown_timeout_seconds
                )
            except asyncio.TimeoutError:
                process.kill()
                await process.wait()

    def require_process(self) -> asyncio.subprocess.Process:
        if self.process is None:
            raise McpDevProtocolError("MCP stdio process was not started.")
        return self.process

    def next_request_id(self) -> int:
        self.request_id += 1
        return self.request_id

    async def initialize(self, *, timeout_seconds: float) -> None:
        result = await self.request(
            McpWireMethod.INITIALIZE,
            {
                "protocolVersion": McpWireProtocolVersion.LATEST.value,
                "capabilities": {},
                "clientInfo": {
                    "name": "openhcs-mcp-dev-client",
                    "version": OPENHCS_VERSION,
                },
            },
            timeout_seconds=timeout_seconds,
        )
        protocol_version = result.get("protocolVersion")
        if (
            not isinstance(protocol_version, str)
            or protocol_version not in McpWireProtocolVersion.supported_values()
        ):
            raise McpDevProtocolError(
                f"Unsupported MCP protocol version: {protocol_version!r}"
            )
        await self.notification(McpWireMethod.INITIALIZED)

    async def list_tools(
        self,
        *,
        timeout_seconds: float,
    ) -> tuple[Mapping[str, JsonValue], ...]:
        result = await self.request(
            McpWireMethod.LIST_TOOLS,
            None,
            timeout_seconds=timeout_seconds,
        )
        tools = result.get("tools")
        if not isinstance(tools, list):
            raise McpDevProtocolError("MCP tools/list response did not contain tools.")
        tool_records: list[Mapping[str, JsonValue]] = []
        for tool in tools:
            if not isinstance(tool, Mapping):
                raise McpDevProtocolError(
                    "MCP tools/list response contained a non-object tool."
                )
            tool_records.append(tool)
        return tuple(tool_records)

    async def call_tool(
        self,
        name: str,
        arguments: Mapping[str, JsonValue],
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        result = await self.request(
            McpWireMethod.CALL_TOOL,
            {
                "name": name,
                "arguments": arguments,
            },
            timeout_seconds=timeout_seconds,
        )
        return result

    async def request(
        self,
        method: McpWireMethod,
        params: Mapping[str, JsonValue] | None,
        *,
        timeout_seconds: float,
    ) -> Mapping[str, JsonValue]:
        from mcp.types import ProgressNotification

        request_id = self.next_request_id()
        message: dict[str, JsonValue] = {
            "jsonrpc": "2.0",
            "id": request_id,
            "method": method.value,
        }
        if params is not None:
            request_params = dict(params)
            if method.attaches_progress_token:
                request_params["_meta"] = {"progressToken": request_id}
            message["params"] = request_params
        await self.write_message(message)
        loop = asyncio.get_running_loop()
        async with asyncio.timeout(timeout_seconds) as inactivity:
            while True:
                response = await self.read_message(timeout_seconds=timeout_seconds)
                _decoded_response = _JsonRpcIncomingMessage.from_mapping(response)
                if McpWireMethod.is_progress_method(_decoded_response.method):
                    notification = ProgressNotification.model_validate(response)
                    if notification.params.progressToken == request_id:
                        self.record_progress_notification(notification)
                        inactivity.reschedule(loop.time() + timeout_seconds)
                if _decoded_response.id != request_id:
                    continue
                error = _decoded_response.error
                if isinstance(error, Mapping):
                    raise McpDevJsonRpcError(method, error)
                result = _decoded_response.result
                if not isinstance(result, Mapping):
                    raise McpDevProtocolError(
                        f"MCP {method.value} response did not contain an object result."
                    )
                return result

    def record_progress_notification(
        self,
        notification: ProgressNotification,
    ) -> None:
        """Write one standard progress notification to the diagnostic stream."""

        progress = notification.params.progress
        message = notification.params.message
        self.server_stderr.write(
            f"MCP progress: progress={progress!r} message={message!r}\n"
        )
        self.server_stderr.flush()

    async def notification(self, method: McpWireMethod) -> None:
        await self.write_message(
            {
                "jsonrpc": "2.0",
                "method": method.value,
            }
        )

    async def write_message(self, message: Mapping[str, JsonValue]) -> None:
        process = self.require_process()
        if process.stdin is None:
            raise McpDevProtocolError("MCP subprocess stdin is unavailable.")
        payload = json.dumps(message, separators=(",", ":")).encode("utf-8") + b"\n"
        process.stdin.write(payload)
        await process.stdin.drain()

    async def read_message(self, *, timeout_seconds: float) -> Mapping[str, JsonValue]:
        process = self.require_process()
        if process.stdout is None:
            raise McpDevProtocolError("MCP subprocess stdout is unavailable.")
        line = await self._read_json_line(process.stdout, timeout_seconds)
        try:
            message = json.loads(line.decode("utf-8"))
        except json.JSONDecodeError as exc:
            raise McpDevProtocolError("MCP subprocess emitted invalid JSON.") from exc
        if not isinstance(message, Mapping):
            raise McpDevProtocolError("MCP subprocess emitted a non-object message.")
        return cast(Mapping[str, JsonValue], message)

    async def _read_json_line(
        self,
        stdout: asyncio.StreamReader,
        timeout_seconds: float,
    ) -> bytes:
        """Assemble one newline-framed JSON message without a line-size ceiling."""

        deadline = asyncio.get_running_loop().time() + timeout_seconds
        search_start = 0
        while True:
            newline_index = self._stdout_buffer.find(b"\n", search_start)
            if newline_index >= 0:
                line = bytes(self._stdout_buffer[:newline_index])
                del self._stdout_buffer[: newline_index + 1]
                return line

            search_start = len(self._stdout_buffer)
            remaining_seconds = deadline - asyncio.get_running_loop().time()
            if remaining_seconds <= 0:
                raise TimeoutError
            chunk = await asyncio.wait_for(
                stdout.read(self.stdout_read_chunk_bytes),
                timeout=remaining_seconds,
            )
            if not chunk:
                if self._stdout_buffer:
                    raise McpDevProtocolError(
                        "MCP subprocess closed stdout during a JSON message."
                    )
                raise McpDevProtocolError("MCP subprocess closed stdout.")
            self._stdout_buffer.extend(chunk)


class McpDevSocketSession(McpDevStdioSession):
    """MCP JSON-RPC session over a resident server's unix socket.

    The socket transport speaks the identical newline-framed JSON-RPC wire
    format as the stdio transport, so every protocol method above is reused;
    only channel ownership differs (one socket stream pair instead of one
    subprocess pipe pair).
    """

    def __init__(
        self,
        server_spec: McpDevServerSpec,
        server_stderr: TextIO,
        socket_path: Path,
    ) -> None:
        super().__init__(server_spec, server_stderr)
        self.socket_path = socket_path
        self._reader: asyncio.StreamReader | None = None
        self._writer: asyncio.StreamWriter | None = None

    async def __aenter__(self) -> McpDevSocketSession:
        self._reader, self._writer = await asyncio.open_unix_connection(
            str(self.socket_path)
        )
        return self

    async def __aexit__(
        self,
        exc_type: type[BaseException] | None,
        exc_value: BaseException | None,
        traceback,
    ) -> None:
        del exc_type, exc_value, traceback
        if self._writer is not None:
            self._writer.close()
            try:
                await self._writer.wait_closed()
            except (BrokenPipeError, OSError):
                pass
            self._writer = None
            self._reader = None

    def require_process(self) -> asyncio.subprocess.Process:
        raise McpDevProtocolError("Socket sessions do not own a subprocess.")

    async def write_message(self, message: Mapping[str, JsonValue]) -> None:
        if self._writer is None:
            raise McpDevProtocolError("MCP socket session is not connected.")
        payload = json.dumps(message, separators=(",", ":")).encode("utf-8") + b"\n"
        self._writer.write(payload)
        await self._writer.drain()

    async def read_message(self, *, timeout_seconds: float) -> Mapping[str, JsonValue]:
        if self._reader is None:
            raise McpDevProtocolError("MCP socket session is not connected.")
        line = await self._read_json_line(self._reader, timeout_seconds)
        try:
            message = json.loads(line.decode("utf-8"))
        except json.JSONDecodeError as exc:
            raise McpDevProtocolError("MCP socket emitted invalid JSON.") from exc
        if not isinstance(message, Mapping):
            raise McpDevProtocolError("MCP socket emitted a non-object message.")
        return cast(Mapping[str, JsonValue], message)


class McpDevTransportAuthority:
    """Select the dev-client transport: resident socket first, stdio fallback.

    The resident socket is entry-point policy: the interactive CLI enables it
    by default (its per-command processes must not pay server construction per
    call), while library callers and unit tests keep the deterministic
    per-command stdio session unless they explicitly request residency or set
    the daemon environment variable.
    """

    daemon_environment_variable = "OPENHCS_MCP_DEV_DAEMON"
    socket_ready_timeout_seconds = 12.0
    daemon_failure_marker_window_seconds = 300.0

    @classmethod
    def daemon_enabled(cls) -> bool:
        """Return whether the daemon environment variable opts in."""


        return os.getenv(cls.daemon_environment_variable, "").strip().lower() in BOOL_TRUE_STRINGS

    @classmethod
    def spawn_failure_marker_path(cls, socket_path: Path) -> Path:
        return socket_path.with_name(socket_path.name + ".spawn-failed")

    @classmethod
    def record_spawn_failure(cls, socket_path: Path) -> None:
        """Record one failed resident-server bring-up for a cooldown window."""

        marker = cls.spawn_failure_marker_path(socket_path)
        try:
            marker.write_text(str(time.time()), encoding="utf-8")
        except OSError:
            pass

    @classmethod
    def recent_spawn_failure(cls, socket_path: Path) -> bool:
        marker = cls.spawn_failure_marker_path(socket_path)
        try:
            recorded = float(marker.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return False
        return (time.time() - recorded) < cls.daemon_failure_marker_window_seconds

    @classmethod
    def clear_spawn_failure(cls, socket_path: Path) -> None:
        try:
            cls.spawn_failure_marker_path(socket_path).unlink()
        except FileNotFoundError:
            return
        except OSError:
            return

    @classmethod
    def resident_server_launch_arguments(
        cls,
        server_spec: McpDevServerSpec,
        socket_path: Path,
    ) -> tuple[str, ...]:
        """Project one server spec to resident-server process arguments."""


        return (
            *server_spec.process_args(),
            MCP_SERVE_TRANSPORT_ARGUMENT,
            MCP_SERVE_TRANSPORT_SOCKET,
            MCP_SOCKET_PATH_ARGUMENT,
            str(socket_path),
        )

    @classmethod
    def spawn_resident_server(
        cls,
        server_spec: McpDevServerSpec,
        socket_path: Path,
        server_stderr: TextIO,
    ) -> subprocess.Popen:
        """Launch one detached resident server for this checkout/surface.

        The resident process always logs to the shared daemon log file so a
        startup failure stays diagnosable after the client returns.
        """


        socket_path.parent.mkdir(parents=True, exist_ok=True)
        log_file = open(socket_path.parent / MCP_SOCKET_SESSION_LOG_FILE_NAME, "ab")
        try:
            return subprocess.Popen(
                (
                    server_spec.python_executable,
                    *cls.resident_server_launch_arguments(server_spec, socket_path),
                ),
                stdout=log_file,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                env=server_spec.environment(),
                start_new_session=True,
            )
        finally:
            log_file.close()


@asynccontextmanager
async def open_mcp_dev_session(
    server_spec: McpDevServerSpec,
    server_stderr: TextIO,
    *,
    initialize_timeout_seconds: float,
    use_resident_server: bool | None = None,
    stdio_session_factory: Callable[[], McpDevStdioSession] | None = None,
):
    """Yield an initialized MCP dev session, reusing the resident server.

    Transport selection: connect to the resident server's socket when it is
    live, otherwise launch one detached resident server and wait for it. When
    the socket transport is unavailable or disabled, fall back to the
    per-command stdio session without changing any protocol behavior.
    """


    def _default_stdio_session() -> McpDevStdioSession:
        return McpDevStdioSession(server_spec, server_stderr)

    new_stdio_session = stdio_session_factory or _default_stdio_session

    resident_requested = (
        McpDevTransportAuthority.daemon_enabled()
        if use_resident_server is None
        else use_resident_server
    )
    if not resident_requested:
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    socket_path = mcp_dev_socket_path(server_spec.surface_profile.name)

    @asynccontextmanager
    async def _socket_session():
        async with McpDevSocketSession(server_spec, server_stderr, socket_path) as s:
            await s.initialize(timeout_seconds=initialize_timeout_seconds)
            yield s

    if probe_socket_alive(socket_path):
        McpDevTransportAuthority.clear_spawn_failure(socket_path)
        async with AsyncExitStack() as connected_session:
            try:
                session = await connected_session.enter_async_context(_socket_session())
            except (OSError, McpDevProtocolError, McpDevJsonRpcError):
                pass
            else:
                # Only establishment failures can select another transport.
                # Once yielded, a request may have taken effect: propagate its
                # failure without spawning a server or yielding a second time.
                yield session
                return

    if McpDevTransportAuthority.recent_spawn_failure(socket_path):
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    try:
        McpDevTransportAuthority.spawn_resident_server(
            server_spec,
            socket_path,
            server_stderr,
        )
    except OSError:
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    if not wait_for_socket(
        socket_path,
        timeout_seconds=McpDevTransportAuthority.socket_ready_timeout_seconds,
    ):
        McpDevTransportAuthority.record_spawn_failure(socket_path)
        async with new_stdio_session() as session:
            await session.initialize(timeout_seconds=initialize_timeout_seconds)
            yield session
        return

    async with _socket_session() as session:
        yield session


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


async def call_mcp_session(
    session: McpDevStdioSession,
    calls: Sequence[McpDevToolCall],
    *,
    timeout_seconds: float,
) -> McpDevToolBatchResponse:
    """Issue tool calls through an initialized MCP session."""
    results: list[McpDevToolResult] = []
    for call in calls:
        results.append(await call_mcp_tool(session, call, timeout_seconds))
    return McpDevToolBatchResponse.from_results(
        session.server_spec,
        tuple(results),
    )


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


async def list_mcp_session_tools(
    session: McpDevStdioSession,
    *,
    timeout_seconds: float,
) -> McpDevToolListResponse:
    """Return registered tools from an initialized MCP session."""
    result = await session.list_tools(timeout_seconds=timeout_seconds)
    return McpDevToolListResponse.from_tools(
        session.server_spec,
        tuple(mcp_tool_metadata_from_wire(tool) for tool in result),
    )


def viewer_connection_arguments(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=(
                allow_positional_value_after_port_option
            ),
        )
    )


class ValuePresence13(ABC):
    """Presence family for value in parse_axis_indices."""

    def for_value_parse_axis_indices(self) -> tuple[int, ...] | dict[str, int] | None:
        """Apply value presence in parse_axis_indices."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> ValuePresence13:
        return AbsentValuePresence13() if value is None else HeldValuePresence13(value)


@dataclass(frozen=True)
class AbsentValuePresence13(ValuePresence13):
    """Absent `ValuePresence13` carrying no value."""


@dataclass(frozen=True)
class HeldValuePresence13(ValuePresence13):
    """Held `ValuePresence13` carrying its present value."""

    value: str

    def for_value_parse_axis_indices(self) -> tuple[int, ...] | dict[str, int] | None:
        if not self.value.strip():
            return ()
        parts = tuple((part.strip() for part in self.value.replace('/', ',').split(',') if part.strip()))
        if any(('=' in part for part in parts)):
            if not all(('=' in part for part in parts)):
                raise McpDevCliUsageError('Viewer axis indices must be all positional integers or all NAME=INDEX assignments.')
            return parse_navigation_axis_indices(parts)
        try:
            return tuple((int(part.strip()) for part in self.value.split(',') if part.strip()))
        except ValueError as exc:
            raise McpDevCliUsageError('Viewer axis indices must be comma-separated integers.') from exc


def parse_axis_indices(value: ValuePresence13) -> tuple[int, ...] | dict[str, int] | None:
    return value.for_value_parse_axis_indices()


def axis_indices_tool_argument(
    value: str | None,
    axis_index_values: Sequence[str] | None = None,
) -> list[int] | dict[str, int] | None:
    parsed = parse_axis_indices(ValuePresence13.from_optional(value))
    semantic_indices = parse_navigation_axis_indices(axis_index_values)
    if isinstance(parsed, tuple) and semantic_indices:
        raise McpDevCliUsageError(
            "Cannot combine positional --axis-indices with semantic --axis-index assignments."
        )
    if isinstance(parsed, dict):
        parsed = {**parsed, **semantic_indices}
    elif parsed is None and semantic_indices:
        parsed = semantic_indices
    if parsed is None:
        return None
    if isinstance(parsed, dict):
        return parsed
    return list(parsed)


def axis_indices_wire_argument(
    value: str | None,
    axis_index_values: Sequence[str] | None = None,
) -> tuple[int, ...] | dict[str, int] | None:
    parsed = parse_axis_indices(ValuePresence13.from_optional(value))
    semantic_indices = parse_navigation_axis_indices(axis_index_values)
    if isinstance(parsed, tuple) and semantic_indices:
        raise McpDevCliUsageError(
            "Cannot combine positional --axis-indices with semantic --axis-index assignments."
        )
    if isinstance(parsed, dict):
        return {**parsed, **semantic_indices}
    if semantic_indices:
        return semantic_indices
    return parsed


def optional_route_key_argument(
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    if (
        positional_route_key
        and option_route_key
        and positional_route_key != option_route_key
    ):
        raise McpDevCliUsageError(
            "Cannot pass both positional route_key and --route-key with different values."
        )
    return option_route_key or positional_route_key


def parse_required_axis_labels(values: Sequence[str] | None) -> list[str]:
    if not values:
        return []
    labels: list[str] = []
    seen: set[str] = set()
    for value in values:
        for label in value.replace("/", ",").split(","):
            normalized = label.strip()
            if normalized and normalized not in seen:
                labels.append(normalized)
                seen.add(normalized)
    return labels


def extend_required_component_labels(
    values: Sequence[str] | None,
    *,
    require_all_components: bool,
) -> list[str]:
    labels = parse_required_axis_labels(values)
    if not require_all_components:
        return labels
    seen = set(labels)
    for component in AxisFamily.active().axes:
        label = component.name
        if label not in seen:
            labels.append(label)
            seen.add(label)
    return labels


def parse_navigation_axis_indices(values: Sequence[str] | None) -> dict[str, int]:
    if not values:
        return {}
    axis_indices: dict[str, int] = {}
    for value in values:
        assignments = tuple(
            assignment.strip()
            for assignment in value.replace("/", ",").split(",")
            if assignment.strip()
        )
        for assignment in assignments:
            axis_name, separator, index_text = assignment.partition("=")
            if not separator or not axis_name.strip():
                raise McpDevCliUsageError(
                    "Viewer navigation axis indices must use NAME=INDEX, "
                    f"received {value!r}."
                )
            try:
                axis_indices[axis_name.strip()] = int(index_text.strip())
            except ValueError as exc:
                raise McpDevCliUsageError(
                    "Viewer navigation axis indices must use integer INDEX values, "
                    f"received {value!r}."
                ) from exc
    return axis_indices


def add_viewer_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    parser.add_argument("--timeout-ms", type=int)


def add_viewer_port_argument(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("port", nargs="?")
    parser.add_argument(
        "--port",
        dest="port_option",
        type=int,
        help="Viewer control port; alias for the positional port argument.",
    )


class ValuePresence14(ABC):
    """Presence family for value in _optional_int_text."""

    def for_value_optional_int_text(self) -> int | None:
        """Apply value presence in _optional_int_text."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> ValuePresence14:
        return AbsentValuePresence14() if value is None else HeldValuePresence14(value)


@dataclass(frozen=True)
class AbsentValuePresence14(ValuePresence14):
    """Absent `ValuePresence14` carrying no value."""


@dataclass(frozen=True)
class HeldValuePresence14(ValuePresence14):
    """Held `ValuePresence14` carrying its present value."""

    value: str

    def for_value_optional_int_text(self) -> int | None:
        try:
            return int(self.value)
        except ValueError:
            return None


def _optional_int_text(value: ValuePresence14) -> int | None:
    return value.for_value_optional_int_text()


def viewer_positional_value_after_port_option(args: argparse.Namespace) -> str | None:
    positional_value = args.port
    if args.port_option is None or positional_value is None:
        return None
    if _optional_int_text(ValuePresence14.from_optional(positional_value)) is not None:
        return None
    return positional_value


def viewer_port_argument(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> int:
    positional_port = args.port
    option_port = args.port_option
    if positional_port is None and option_port is None:
        raise McpDevCliUsageError("Viewer command requires a port argument or --port.")
    positional_port_value = _optional_int_text(ValuePresence14.from_optional(positional_port))
    if positional_port is not None and positional_port_value is None:
        if allow_positional_value_after_port_option and option_port is not None:
            return option_port
        raise McpDevCliUsageError("Viewer positional port must be an integer.")
    if (
        positional_port_value is not None
        and option_port is not None
        and positional_port_value != option_port
    ):
        raise McpDevCliUsageError(
            "Viewer positional port and --port must match when both are set."
        )
    return option_port if option_port is not None else positional_port_value


def viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    return optional_route_key_argument(
        port_alias_route_key or positional_route_key,
        option_route_key,
    )


def required_viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str:
    route_key = viewer_route_key_argument(args, positional_route_key, option_route_key)
    if route_key is None:
        raise McpDevCliUsageError(
            "Viewer command requires a route key argument or --route-key."
        )
    return route_key


def viewer_visible_route_keys_argument(args: argparse.Namespace) -> list[str]:
    route_keys = list(args.visible_route_keys)
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    if port_alias_route_key is not None:
        route_keys.insert(0, port_alias_route_key)
    if not route_keys:
        raise McpDevCliUsageError(
            "Viewer isolation requires at least one visible route key."
        )
    return route_keys


def add_runtime_connection_options(
    parser: argparse.ArgumentParser,
    *,
    include_port: bool,
) -> None:
    if include_port:
        parser.add_argument("port", type=int)
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    persistence = parser.add_mutually_exclusive_group()
    persistence.add_argument(
        "--persistent",
        dest="persistent",
        action="store_true",
        default=True,
    )
    persistence.add_argument(
        "--non-persistent",
        dest="persistent",
        action="store_false",
    )
    parser.add_argument("--timeout-ms", type=int)


def add_ui_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host")
    parser.add_argument("--port", type=int)
    parser.add_argument("--transport-mode")
    parser.add_argument("--auth-token")
    parser.add_argument("--descriptor-file-path")
    parser.add_argument("--bridge-instance-id")
    parser.add_argument("--timeout-ms", type=int)


def ui_connection_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiConnectionArguments.from_args(args, timeout_ms=timeout_ms)
    )


def ui_tool_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiToolArguments(
            connection=UiConnectionArguments.from_args(
                args,
                timeout_ms=timeout_ms,
            )
        )
    )


def add_code_document_source_options(parser: argparse.ArgumentParser) -> None:
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--source-file",
        help="Read code-document source from this path, or '-' for stdin.",
    )
    source.add_argument(
        "--source-text",
        help="Inline code-document source text.",
    )


def code_document_source_from_args(args: argparse.Namespace) -> str:
    if args.source_text is not None:
        return args.source_text
    return Path(args.source_file).read_text(encoding="utf-8")


def add_object_state_field_filter_options(parser: argparse.ArgumentParser) -> None:
    filter_group = parser.add_mutually_exclusive_group()
    parser.set_defaults(field_filter=AllFields.name)
    filter_group.add_argument(
        "--field-filter",
        choices=tuple(UiObjectStateFieldFilter.__registry__),
        help="Return fields matching one ObjectState semantic filter.",
    )
    filter_group.add_argument(
        "--dirty-only",
        dest="field_filter",
        action="store_const",
        const=DirtyFields.name,
        help="Only return unsaved ObjectState fields marked with * semantics.",
    )
    filter_group.add_argument(
        "--changed-only",
        "--semantic-only",
        dest="field_filter",
        action="store_const",
        const=SemanticFields.name,
        help=(
            "Only return dirty, default-diff, inherited, or raw/resolved-none "
            "semantic fields."
        ),
    )
    filter_group.add_argument(
        "--default-diff-only",
        dest="field_filter",
        action="store_const",
        const=DefaultDiffFields.name,
        help="Only return fields that differ from constructor/default code mode.",
    )
    filter_group.add_argument(
        "--inherited-only",
        dest="field_filter",
        action="store_const",
        const=InheritedFields.name,
        help="Only return inherited/resolved ObjectState fields.",
    )
    filter_group.add_argument(
        "--raw-resolved-only",
        dest="field_filter",
        action="store_const",
        const=RawResolvedFields.name,
        help="Only return fields whose raw None/resolved None state differs.",
    )


def add_pipeline_source_options(parser: argparse.ArgumentParser) -> None:
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--source-file",
        help="Read pycodified pipeline source from this path, or '-' for stdin.",
    )
    source.add_argument(
        "--source-text",
        help="Inline pycodified pipeline source text.",
    )


def pipeline_source_from_args(args: argparse.Namespace) -> str:
    if args.source_text is not None:
        return args.source_text
    return Path(args.source_file).read_text(encoding="utf-8")


def selected_workflow_tool_arguments(
    args: argparse.Namespace,
) -> dict[str, JsonValue]:
    request = UiSelectedPlateWorkflowRequest.from_fields(
        workflow=UiSelectedPlateWorkflowKind(args.workflow),
        require_confirmation=args.require_confirmation,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def ui_request_tool_arguments(
    args: argparse.Namespace,
    request: AgentCliRequest,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    """Add a UI connection envelope to request-owned MCP arguments."""

    arguments = McpToolArguments.from_payload(request.as_tool_arguments())
    arguments["connection"] = ui_connection_arguments(
        args,
        timeout_ms=timeout_ms,
    )
    return arguments


def workflow_operation_receipt_tool_arguments(
    args: argparse.Namespace,
    *,
    operation_id: str,
) -> dict[str, JsonValue]:
    """Project one accepted workflow's declared bridge-receipt request."""

    receipt_request = UiBridgeOperationWaitRequest.from_fields(
        operation_id=operation_id,
        timeout_seconds=min(max(args.poll_timeout_seconds, 0.0), 120.0),
        poll_interval_seconds=min(max(args.poll_interval_seconds, 0.05), 5.0),
    )
    return ui_request_tool_arguments(
        args,
        timeout_ms=args.timeout_ms,
        request=receipt_request,
    )


def state_surface_tool_arguments(
    args: argparse.Namespace,
    *,
    surface_id: str,
    selection_mode: str,
    base_revision_token: str | None = None,
) -> dict[str, JsonValue]:
    request = UiStateSurfaceRequest.from_fields(
        surface_id=surface_id,
        selection_mode=selection_mode,
        base_revision_token=base_revision_token,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def workflow_result_was_accepted(result: McpDevToolResult) -> bool:
    payload = workflow_result_payload(result)
    return payload is not None and payload.action_result.status.accepted


def workflow_result_action_status(result: McpDevToolResult) -> str | None:
    payload = workflow_result_payload(result)
    return None if payload is None else payload.action_result.status.name


def workflow_result_event_sequence(result: McpDevToolResult) -> int:
    """The session event sequence the accepted workflow started at."""
    return workflow_result_payload(result).action_result.event_sequence


def workflow_result_operation_id(result: McpDevToolResult) -> str | None:
    payload = workflow_result_payload(result)
    if payload is None:
        return None
    return payload.action_result.receipt.bridge_operation_id


def workflow_result_payload(
    result: McpDevToolResult,
) -> UiSelectedPlateWorkflowResult | None:
    """Consume the same nominal result already descended at wire ingress."""
    return result.decoded_payload_as(UiSelectedPlateWorkflowResult)


def workflow_poll_skip_reason(result: McpDevToolResult) -> WorkflowPollSkipReason:
    if result.mcp_error:
        return WorkflowPollSkipReason.WORKFLOW_TOOL_ERROR
    return WorkflowPollSkipReason.WORKFLOW_NOT_ACCEPTED


def workflow_result_target_scope_ids(result: McpDevToolResult) -> tuple[str, ...]:
    payload = workflow_result_payload(result)
    return () if payload is None else payload.action_result.target_scope_ids


def ui_bridge_operation_result(
    result: McpDevToolResult,
) -> UiBridgeOperationRef | None:
    """Consume the bridge-operation contract already decoded at ingress."""
    return result.decoded_payload_as(UiBridgeOperationRef)


def workflow_operation_receipt_skip_reason(
    result: McpDevToolResult,
) -> WorkflowPollSkipReason | None:
    """Return why a bridge receipt prevents domain-state polling, if any."""

    operation = ui_bridge_operation_result(result)
    if operation is None or operation.errors:
        return WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED
    try:
        status = UiBridgeOperationStatus.named(operation.status)
    except ValueError:
        return WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED
    return status.select_completion(
        active=WorkflowPollSkipReason.OPERATION_RECEIPT_TIMEOUT,
        succeeded=None,
        failed=WorkflowPollSkipReason.OPERATION_RECEIPT_FAILED,
    )


def state_surface_document(result: McpDevToolResult) -> UiStateSurfaceDocument | None:
    """Retain the declared envelope; only its dynamic document body is JSON."""
    return result.decoded_payload_as(UiStateSurfaceDocument)


def plate_manager_state(result: McpDevToolResult) -> UiPlateManagerState | None:
    """The PlateManager state carried by a state-surface read, decoded once."""
    document = state_surface_document(result)
    if document is None or not document.payload:
        return None
    return dataclass_from_mapping(UiPlateManagerState, document.payload)


def workflow_poll_has_reached_terminal_state(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
    policy: WorkflowStatePollPolicy,
) -> bool:
    if not workflow_poll_manager_is_idle(result):
        return False
    rows = workflow_poll_target_rows(
        result,
        target_scope_ids=target_scope_ids,
    )
    if not rows:
        return False

    return all(policy.operation.terminal_for_row(row) for row in rows)


def workflow_poll_terminal_status(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
    policy: WorkflowStatePollPolicy,
) -> type[WorkflowPollSummaryStatus] | None:
    if not workflow_poll_manager_is_idle(result):
        return None
    rows = workflow_poll_target_rows(
        result,
        target_scope_ids=target_scope_ids,
    )
    if not rows:
        return None
    if any(policy.operation.failed_for_row(row) for row in rows):
        return PollFailed
    if all(policy.operation.terminal_for_row(row) for row in rows):
        return PollCompleted
    return None


def workflow_poll_manager_is_idle(result: McpDevToolResult) -> bool:
    """Return whether the workflow owner has completed batch finalization."""

    state = plate_manager_state(result)
    if state is None:
        return False
    try:
        return not ManagerExecutionState(state.manager_execution_state).busy
    except ValueError:
        return False


def workflow_poll_target_rows(
    result: McpDevToolResult,
    *,
    target_scope_ids: tuple[str, ...],
) -> tuple[DatasetRowState, ...]:
    state = plate_manager_state(result)
    if state is None:
        return ()
    if not target_scope_ids:
        return state.rows
    return tuple(row for row in state.rows if row.scope_id in target_scope_ids)


def workflow_poll_summary_result(
    *,
    workflow: str | None = None,
    status: type[WorkflowPollSummaryStatus] | None = None,
    poll_requested: bool,
    poll_completed: bool,
    poll_count: int,
    target_scope_ids: tuple[str, ...] = (),
    skip_reason: WorkflowPollSkipReason | None = None,
    action_status: str | None = None,
    transient_poll_error_count: int = 0,
) -> McpDevToolResult:
    if status is None:
        status = (
            PollCompleted
            if poll_completed
            else PollTimedOut
        )
    summary = WorkflowPollSummary(
        workflow=workflow,
        status=status,
        poll_requested=poll_requested,
        poll_completed=poll_completed,
        poll_count=poll_count,
        target_scope_ids=target_scope_ids,
        skip_reason=skip_reason,
        action_status=action_status,
        transient_poll_error_count=transient_poll_error_count,
    )
    return McpDevToolResult(
        tool=WorkflowPollSummary.tool_name,
        mcp_error=summary.mcp_error,
        payloads=(summary,),
    )


def mcp_dev_command_key(
    name: str,
    command_spec_type: type,
) -> str | None:
    """Return the declared CLI command key for a dev-client command spec."""
    del name
    declared_command = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "command", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_command, str):
        return declared_command
    declared_capability = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "capability", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_capability, type) and issubclass(
        declared_capability, AgentCapabilityDeclaration
    ):
        return declared_capability.cli_command
    return None
