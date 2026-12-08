from __future__ import annotations

import threading
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from concurrent.futures import Future
from dataclasses import dataclass
from types import MappingProxyType

from zmqruntime import OperationCancellation

from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec
from openhcs.agent.dto.functions import (
    FunctionCatalogEntry,
    FunctionCatalogPage,
    FunctionCatalogPreparationHandle,
    FunctionCatalogPreparationState,
)
from openhcs.agent.services.function_catalog_contract_summary import FunctionCatalogServiceABC
from openhcs.runtime.zmq.function_catalog_execution_client import FunctionCatalogExecutionClient
from openhcs.runtime.zmq.zmq_config import OpenHCSZMQConfig

FunctionCatalogClientFactory = Callable[
    [OpenHCSZMQConfig],
    "FunctionCatalogExecutionClient",
]


class EndpointFunctionUnavailableError(RuntimeError):
    """A server function cannot yet be represented by the local editor."""

    def __init__(
        self,
        entry: FunctionCatalogEntry,
        endpoint: OpenHCSZMQConfig,
    ) -> None:
        self.entry = entry
        self.endpoint = endpoint
        super().__init__(
            f"{entry.name!r} is available on the connected execution server "
            f"({endpoint.client_host}:{endpoint.default_port}) but its callable "
            "cannot be materialized by this authoring process."
        )


class FunctionCatalogEndpointState(ABC):
    """Nominal endpoint catalog state: either a bare revision or a full projection."""

    @property
    @abstractmethod
    def namespace(self) -> FunctionCatalogEndpointRevision:
        """Complete endpoint configuration plus server-owned catalog revision."""

    @property
    def projection_or_none(self) -> FunctionCatalogProjection | None:
        """Return this state as a full projection when cached, else None."""
        return None

    @abstractmethod
    def handle_state_revision(self) -> str:
        """Dispatch behavior for _state_revision."""


@dataclass(frozen=True, slots=True)
class FunctionCatalogEndpointRevision(FunctionCatalogEndpointState):
    """One execution endpoint paired with its catalog membership revision."""

    endpoint: OpenHCSZMQConfig
    revision: str

    @property
    def namespace(self) -> FunctionCatalogEndpointRevision:
        return self

    def handle_state_revision(self) -> str:
        """Dispatch behavior for _state_revision."""
        return self.revision


@dataclass(frozen=True, slots=True)
class FunctionCatalogProjection(FunctionCatalogEndpointState):
    """One exact catalog snapshot derived from one execution endpoint."""

    endpoint: OpenHCSZMQConfig
    page: FunctionCatalogPage
    compact_signatures: bool
    entries_by_id: Mapping[str, FunctionCatalogEntry]

    @classmethod
    def from_page(
        cls,
        endpoint: OpenHCSZMQConfig,
        page: FunctionCatalogPage,
        *,
        compact_signatures: bool,
    ) -> FunctionCatalogProjection:
        entries_by_id = MappingProxyType(
            {entry.function_id: entry for entry in page.items}
        )
        if len(entries_by_id) != len(page.items):
            raise ValueError(
                "Execution endpoint returned duplicate function identities in one "
                "catalog revision."
            )
        return cls(
            endpoint=endpoint,
            page=page,
            compact_signatures=compact_signatures,
            entries_by_id=entries_by_id,
        )

    @property
    def namespace(self) -> FunctionCatalogEndpointRevision:
        """Complete endpoint configuration plus server-owned catalog revision."""

        return FunctionCatalogEndpointRevision(self.endpoint, self.page.revision)

    @property
    def projection_or_none(self) -> FunctionCatalogProjection:
        return self

    def handle_state_revision(self) -> str:
        return self.page.revision


@dataclass(frozen=True, slots=True)
class FunctionCatalogClientSession:
    """One client paired with the exact endpoint used to construct it."""

    endpoint: OpenHCSZMQConfig
    client: FunctionCatalogExecutionClient

    def disconnect(self) -> None:
        self.client.disconnect()


class FunctionCatalogPreparation:
    """One cancellable endpoint-catalog read and all of its lifecycle handles."""

    def __init__(
        self,
        endpoint: OpenHCSZMQConfig,
        compact_signatures: bool,
        worker: Callable[[FunctionCatalogPreparation], None],
    ) -> None:
        self.endpoint = endpoint
        self.compact_signatures = compact_signatures
        self.future: Future[FunctionCatalogPage] = Future()
        self.cancellation = OperationCancellation()
        self.thread = threading.Thread(
            target=worker,
            args=(self,),
            name="openhcs-function-catalog-projection",
        )

    def matches(
        self,
        endpoint: OpenHCSZMQConfig,
        compact_signatures: bool,
    ) -> bool:
        """Return whether this operation already owns the requested read."""

        return (
            self.endpoint == endpoint and self.compact_signatures == compact_signatures
        )

    def cancel_and_join(self) -> None:
        """Stop this operation and wait for its client-owning worker."""

        self.cancellation.cancel()
        if self.thread is not threading.current_thread():
            self.thread.join()


class EndpointFunctionCatalogServiceABC(FunctionCatalogServiceABC):
    """Endpoint catalog with responsive access to its native preparation owner."""

    @abstractmethod
    def start_catalog_preparation(
        self, connection: ExecutionConnectionSpec
    ) -> FunctionCatalogPreparationState:
        """Start/coalesce the selected endpoint's existing preparation future."""

    @abstractmethod
    def catalog_preparation_status(
        self, handle: FunctionCatalogPreparationHandle
    ) -> FunctionCatalogPreparationState:
        """Observe the exact native incarnation without starting or waiting."""

    @abstractmethod
    def cancel_catalog_preparation(
        self, handle: FunctionCatalogPreparationHandle
    ) -> FunctionCatalogPreparationState:
        """Signal the exact native preparation owner without joining its child."""
