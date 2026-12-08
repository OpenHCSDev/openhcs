"""Function catalog DTOs for agent-facing OpenHCS discovery."""

from __future__ import annotations

import hashlib
import json
from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, replace
from enum import Enum
from typing import Any, ClassVar, Generic, Self, TypeVar, cast

from zmqruntime.messages import MessageFields, ProcessIdentity, ResponseType
from zmqruntime.startup import EndpointStartupStatus

from openhcs.agent.dto.common import SCHEMA_VERSION
from formbridge.contracts import AgentDataclassCliRequest, AgentResultEnvelope
from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec
from openhcs.agent.dto.function_parameter_dto import (
    FunctionParameterSpec,
    FunctionRuntimeContractSummary,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.core.callable.function_reference import FunctionReference

DEFAULT_FUNCTION_DETAIL_DOC_CHARS = 6_000


@dataclass(frozen=True)
class FunctionIdentity:
    function_id: str


@dataclass(frozen=True)
class ImportPathRef:
    import_path: str


@dataclass(frozen=True, slots=True)
class FunctionCatalogControlRequestABC(ABC):
    """Nominal owner of one function-catalog control request identity."""

    wire_type: ClassVar[str]
    """This request's control message type on the execution-server wire."""

    def __init_subclass__(cls) -> None:
        if "wire_type" not in cls.__dict__:
            raise TypeError(
                f"{cls.__name__} must declare its function-catalog wire_type."
            )

    @classmethod
    def from_control_payload(cls, payload: Mapping[str, Any]) -> Self:
        """Recover this exact request type from its declared wire message."""

        actual_wire_type = str(payload[MessageFields.TYPE])
        if actual_wire_type != cls.wire_type:
            raise ValueError(
                f"Expected function catalog control type {cls.wire_type!r}, "
                f"got {actual_wire_type!r}."
            )
        request = payload[FunctionCatalogControlPayload.request_key]
        if not isinstance(request, cls):
            raise TypeError(
                f"{cls.__name__} control payload requires {cls.__name__}, got "
                f"{type(request).__name__}."
            )
        return request


@dataclass(frozen=True, slots=True)
class FunctionSearchRequest(FunctionCatalogControlRequestABC):
    query: str | None = None
    library: str | None = None
    limit: int = 50
    compact_signatures: bool = True

    wire_type = "openhcs_function_catalog_search"


@dataclass(frozen=True, slots=True)
class FunctionCatalogOperationHandle(AgentDataclassCliRequest):
    """Incarnation authority shared by catalog lifecycle operations."""

    connection: ExecutionConnectionSpec
    server_identity: ProcessIdentity

    def require_current_owner(self) -> None:
        if self.server_identity != ProcessIdentity.current():
            raise RuntimeError(
                "Function catalog operation owner changed; handle is stale."
            )


@dataclass(frozen=True, slots=True)
class FunctionCatalogPreparationHandle(FunctionCatalogOperationHandle):
    """The one preparation owner in this exact execution-server incarnation."""


class FunctionCatalogPreparationOutcome(str, Enum):
    NOT_STARTED = "not_started"
    PENDING = "pending"
    CANCELLING = "cancelling"
    READY = "ready"
    FAILED = "failed"
    CANCELLED = "cancelled"

    @property
    def ready(self) -> bool:
        return self is self.READY

    @property
    def terminal(self) -> bool:
        return self in (self.READY, self.FAILED, self.CANCELLED)

    def require_ready(self, state: FunctionCatalogPreparationState) -> None:
        if self is not self.READY:
            raise FunctionCatalogNotReadyError(state)


@dataclass(frozen=True, kw_only=True)
class FunctionCatalogPreparationState(AgentResultEnvelope):
    handle: FunctionCatalogPreparationHandle
    outcome: FunctionCatalogPreparationOutcome
    progress: EndpointStartupStatus

    def require_ready(self) -> None:
        self.outcome.require_ready(self)

    def require_handle(self, expected: FunctionCatalogPreparationHandle) -> None:
        if self.handle != expected:
            raise RuntimeError(
                "Function catalog preparation response changed owner/connection."
            )


class FunctionCatalogNotReadyError(AgentFacingErrorMixin, RuntimeError):
    agent_error_code = "function_catalog_not_ready"
    agent_error_hint = "Start/observe the same typed catalog preparation handle; no source was dispatched."

    def __init__(self, state: FunctionCatalogPreparationState) -> None:
        self.preparation = state
        super().__init__(
            f"Catalog preparation {state.handle!r} is {state.outcome.value}: {state.progress.message}. No source was dispatched."
        )


@dataclass(frozen=True, slots=True)
class FunctionCatalogPreparationStartRequest(FunctionCatalogControlRequestABC):
    connection: ExecutionConnectionSpec
    wire_type = "openhcs_function_catalog_prepare"


@dataclass(frozen=True, slots=True)
class FunctionCatalogPreparationStatusRequest(FunctionCatalogControlRequestABC):
    handle: FunctionCatalogPreparationHandle
    wire_type = "openhcs_function_catalog_preparation_status"


@dataclass(frozen=True, slots=True)
class FunctionCatalogPreparationCancelRequest(FunctionCatalogControlRequestABC):
    handle: FunctionCatalogPreparationHandle
    wire_type = "openhcs_function_catalog_preparation_cancel"


@dataclass(frozen=True, slots=True)
class FunctionDetailRequest(FunctionIdentity):
    max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS
    compact_signature: bool = True


ControlRequestT = TypeVar(
    "ControlRequestT",
    bound=FunctionCatalogControlRequestABC,
)
ControlResponseT = TypeVar("ControlResponseT")


@dataclass(frozen=True, slots=True)
class FunctionCatalogEntry(FunctionIdentity, ImportPathRef):
    name: str
    module: str
    library: str
    signature: str
    summary: str | None
    backend_tags: tuple[str, ...] = ()

    @property
    def membership_identity(
        self,
    ) -> tuple[str, str, str, str, str, tuple[str, ...]]:
        """Return the endpoint callable identity owned by this declaration."""

        return (
            self.function_id,
            self.import_path,
            self.name,
            self.module,
            self.library,
            self.backend_tags,
        )

    def with_compact_presentation(
        self,
        *,
        signature: str,
        summary_view: Any,
    ) -> FunctionCatalogEntry:
        """Return a search-projection copy with bounded signature and summary."""
        return replace(
            self,
            signature=signature,
            summary=None if self.summary is None else summary_view.bounded(self.summary),
        )


@dataclass(frozen=True, slots=True)
class FunctionDetail:
    schema_version: str
    entry: FunctionCatalogEntry
    parameters: tuple[FunctionParameterSpec, ...]
    doc: str | None
    runtime_contract: FunctionRuntimeContractSummary | None = None
    doc_truncated: bool = False
    doc_chars: int = 0
    max_doc_chars: int | None = None

    def contract_artifact_outputs(self):
        """Handle payload presence for FunctionDetailRenderer.render_payload."""
        return () if self.runtime_contract is None else self.runtime_contract.artifact_outputs


@dataclass(frozen=True, slots=True)
class FailedCustomFunctionSource:
    """A persisted custom-function source the endpoint could not load."""

    name: str
    file_path: str
    error: str
    line_number: int | None


@dataclass(frozen=True, slots=True)
class FunctionCatalogPage:
    schema_version: str
    revision: str
    items: tuple[FunctionCatalogEntry, ...]
    total: int
    limit: int
    query: str | None = None
    library: str | None = None
    failed_custom_sources: tuple[FailedCustomFunctionSource, ...] = ()


@dataclass(frozen=True, slots=True)
class FunctionCatalogControlRequest(FunctionCatalogControlRequestABC):
    """Request the complete catalog owned by one execution endpoint."""

    compact_signatures: bool = True

    wire_type = "openhcs_function_catalog_read"


@dataclass(frozen=True, slots=True, kw_only=True)
class FunctionDetailControlRequest(
    FunctionDetailRequest,
    FunctionCatalogControlRequestABC,
):
    """Request one detail from an exact server catalog revision."""

    catalog_revision: str

    wire_type = "openhcs_function_detail_read"


@dataclass(frozen=True, slots=True)
class FunctionReferenceControlRequest(
    FunctionIdentity,
    FunctionCatalogControlRequestABC,
):
    """Request one compiler reference from an exact server catalog revision."""

    catalog_revision: str

    wire_type = "openhcs_function_reference_read"


@dataclass(frozen=True, slots=True)
class FunctionCatalogControlPayload(Generic[ControlRequestT]):
    """Wire projection of one request declaration and its enum identity."""

    request: ControlRequestT
    request_key: ClassVar[str] = "request"

    @classmethod
    def from_request(cls, request: ControlRequestT) -> Self:
        if not isinstance(request, FunctionCatalogControlRequestABC):
            raise TypeError(
                "Function catalog control payload requires a nominal control "
                f"request, got {type(request).__name__}."
            )
        return cls(request=request)

    def to_dict(self) -> dict[str, Any]:
        return {
            MessageFields.TYPE: self.request.wire_type,
            self.request_key: self.request,
        }


@dataclass(frozen=True, slots=True)
class FunctionCatalogControlResponseBase(Generic[ControlResponseT]):
    """Shared typed transport for one declared successful control response."""

    value: ControlResponseT
    result_key: ClassVar[str] = "result"
    value_type: ClassVar[type]

    def __init_subclass__(cls) -> None:
        for attribute in ("value_type",):
            if attribute not in cls.__dict__:
                raise TypeError(
                    f"{cls.__name__} must declare function-catalog {attribute}."
                )

    def to_control_response(self) -> dict[str, Any]:
        return {
            MessageFields.STATUS: ResponseType.OK.value,
            self.result_key: self.value,
        }

    @classmethod
    def from_control_response(cls, payload: Mapping[str, Any]) -> Self:
        if payload.get(MessageFields.STATUS) != ResponseType.OK.value:
            raise RuntimeError(str(payload.get(MessageFields.ERROR) or payload))
        value = payload[cls.result_key]
        if not isinstance(value, cls.value_type):
            raise TypeError(
                f"Function catalog response {cls.__name__} requires "
                f"{cls.value_type.__name__}, got {type(value).__name__}."
            )
        return cls(value=cast(ControlResponseT, value))


class FunctionCatalogControlResponse(
    FunctionCatalogControlResponseBase[FunctionCatalogPage]
):
    """Typed response carrying one endpoint-owned catalog projection."""

    value_type = FunctionCatalogPage

    @property
    def catalog(self) -> FunctionCatalogPage:
        return self.value


class FunctionCatalogPreparationStateControlResponse(
    FunctionCatalogControlResponseBase[FunctionCatalogPreparationState]
):
    value_type = FunctionCatalogPreparationState


@dataclass(frozen=True, slots=True)
class FunctionCatalogPreparationControlResponse:
    """Typed signal that the endpoint is actively preparing its catalog."""

    status: EndpointStartupStatus
    retry_after_seconds: float = 0.1
    pending_status: ClassVar[str] = "pending"
    """The control reply status while the endpoint prepares its catalog."""

    def to_control_response(self) -> dict[str, Any]:
        return {
            MessageFields.STATUS: self.pending_status,
            FunctionCatalogControlResponseBase.result_key: self,
        }

    @classmethod
    def from_control_response(
        cls,
        payload: Mapping[str, Any],
    ) -> FunctionCatalogPreparationControlResponse | None:
        if payload.get(MessageFields.STATUS) != cls.pending_status:
            return None
        preparation = payload.get(FunctionCatalogControlResponseBase.result_key)
        if not isinstance(preparation, cls):
            raise TypeError(
                "Pending function catalog response requires "
                "FunctionCatalogPreparationControlResponse, got "
                f"{type(preparation).__name__}."
            )
        return preparation


class FunctionDetailControlResponse(FunctionCatalogControlResponseBase[FunctionDetail]):
    """Typed response carrying one revision-consistent function detail."""

    value_type = FunctionDetail


class FunctionReferenceControlResponse(
    FunctionCatalogControlResponseBase[FunctionReference]
):
    """Typed response carrying one server-owned compiler reference."""

    value_type = FunctionReference


def catalog_page(
    *,
    items: tuple[FunctionCatalogEntry, ...],
    catalog_items: tuple[FunctionCatalogEntry, ...],
    total: int,
    limit: int,
    query: str | None,
    library: str | None,
    failed_custom_sources: tuple[FailedCustomFunctionSource, ...] = (),
) -> FunctionCatalogPage:
    return FunctionCatalogPage(
        schema_version=SCHEMA_VERSION,
        revision=function_catalog_revision(catalog_items),
        items=items,
        total=total,
        limit=limit,
        query=query,
        library=library,
        failed_custom_sources=failed_custom_sources,
    )


def function_catalog_revision(items: tuple[FunctionCatalogEntry, ...]) -> str:
    """Return a deterministic revision of endpoint callable membership.

    Presentation choices such as compact signatures and bounded summaries do not
    change which callable identity the endpoint owns, so they are intentionally
    excluded from the membership revision.
    """

    encoded = json.dumps(
        [item.membership_identity for item in items],
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()
