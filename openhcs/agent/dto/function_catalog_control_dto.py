"""Control-plane request and response DTOs for the function catalog."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any, ClassVar, Generic, Self, TypeVar, cast

from zmqruntime.messages import MessageFields, ResponseType
from zmqruntime.startup import EndpointStartupStatus

from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec
from openhcs.agent.dto.functions import (
    FunctionCatalogControlRequestABC,
    FunctionCatalogPage,
    FunctionCatalogPreparationHandle,
    FunctionCatalogPreparationState,
    FunctionDetail,
    FunctionDetailRequest,
    FunctionIdentity,
)
from openhcs.core.callable.function_reference import FunctionReference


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


ControlResponseT = TypeVar("ControlResponseT")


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
