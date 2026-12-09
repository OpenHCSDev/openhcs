from __future__ import annotations

import threading
from abc import ABC, abstractmethod
from collections.abc import Callable
from concurrent.futures import CancelledError
from pathlib import Path

from arraypipe.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationHandle,
    CustomFunctionRegistrationObservation,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from arraypipe.agent.dto.functions import (
    DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
    FunctionCatalogPage,
    FunctionDetail,
)
from arraypipe.agent.exceptions import AgentFacingErrorMixin
from arraypipe.agent.path_policy import AgentPathPolicy
from arraypipe.callable.function_reference import FunctionReference
from zmqruntime import OperationCancellation

import arraypipe.callable.custom_functions.manager as custom_function_manager


class FunctionCatalogError(AgentFacingErrorMixin, ValueError):
    """Base class for function catalog failures intended for agents."""


class UnknownFunctionIdError(FunctionCatalogError):
    """Raised when an agent references a function id outside the registry."""

    agent_error_code = "unknown_function_id"
    agent_error_hint = "Call openhcs_search_functions with biology or method terms, then pass one returned function_id exactly."

    def __init__(self, function_id: str) -> None:
        self.function_id = function_id
        super().__init__(f"Unknown OpenHCS function_id: {function_id}")


class FunctionCatalogServiceABC(ABC):
    """Callable-catalog authority consumed by agent authoring services."""

    def __init__(self, path_policy: AgentPathPolicy | None = None) -> None:
        self._state_lock = threading.RLock()
        self._path_policy = path_policy or AgentPathPolicy.from_environment()

    def prepare(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare the authoritative catalog through this service's transport."""

        self.prepare_projections(
            status_callback=status_callback, cancellation=cancellation
        )

    @abstractmethod
    def projections_current(self) -> bool:
        """Whether the owned public projections match their current authority."""

    def prepare_projections(
        self,
        *,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> None:
        """Prepare both public views against the implementation's authority."""
        while True:
            for compact_signatures in (False, True):
                if cancellation is not None and cancellation.requested():
                    raise CancelledError
                self.catalog(
                    compact_signatures=compact_signatures,
                    status_callback=status_callback,
                    cancellation=cancellation,
                )
            if cancellation is not None and cancellation.requested():
                raise CancelledError
            if self.projections_current():
                return

    def register_custom_function(
        self,
        request: CustomFunctionRegistrationRequest,
    ) -> CustomFunctionRegistrationResult:
        """Register one custom declaration through this catalog authority."""
        return self._register_custom_function_with_write_admission(
            request, self._path_policy.assert_writable
        )

    @abstractmethod
    def _register_custom_function_with_write_admission(
        self,
        request: CustomFunctionRegistrationRequest,
        assert_writable: Callable[[Path | str], Path],
    ) -> CustomFunctionRegistrationResult:
        """Execute custom-function registration using the base write-admission gate."""

    def _prepare_observation(
        self, handle: CustomFunctionRegistrationHandle
    ) -> None:
        del handle

    def _observation_storage_dir(
        self, handle: CustomFunctionRegistrationHandle
    ) -> Path:
        return handle.require_storage_dir()

    def observe_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle,
    ) -> CustomFunctionRegistrationObservation:
        """Observe exact existing publication/persistence without evaluating source."""
        self._prepare_observation(handle)
        if handle.persist:
            storage_dir = self._observation_storage_dir(handle)
            source = handle.require_named_source()
            self._path_policy.assert_readable_location(
                custom_function_manager.CustomFunctionManager.source_path_for_name(
                    storage_dir, source.function_name
                )
            )
        return self._observe_admitted_custom_function_registration(handle)

    @abstractmethod
    def _observe_admitted_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle
    ) -> CustomFunctionRegistrationObservation:
        """Complete custom-function registration observation after path admission."""

    @abstractmethod
    def search(
        self,
        *,
        query: str | None = None,
        library: str | None = None,
        limit: int = 50,
        compact_signatures: bool = False,
    ) -> FunctionCatalogPage:
        """Search the authoritative callable catalog."""

    @abstractmethod
    def catalog(
        self,
        *,
        compact_signatures: bool = False,
        status_callback: Callable[[str], None] | None = None,
        cancellation: OperationCancellation | None = None,
    ) -> FunctionCatalogPage:
        """Return the complete authoritative callable catalog."""

    @abstractmethod
    def get(
        self,
        function_id: str,
        *,
        max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
        compact_signature: bool = True,
    ) -> FunctionDetail:
        """Return one callable detail."""

    def get_by_import_path(
        self,
        import_path: str,
        *,
        max_doc_chars: int | None = DEFAULT_FUNCTION_DETAIL_DOC_CHARS,
        compact_signature: bool = True,
    ) -> FunctionDetail | None:
        """Return the callable detail owned by one import path, when present."""
        requested_import_path = import_path.strip()
        if not requested_import_path:
            return None
        function_id = self._function_id_for_import_path(requested_import_path)
        if function_id is None:
            return None
        return self.get(
            function_id,
            max_doc_chars=max_doc_chars,
            compact_signature=compact_signature,
        )

    @abstractmethod
    def _function_id_for_import_path(self, requested_import_path: str) -> str | None:
        """Resolve a stripped import path to its registered function ID, if any."""

    @abstractmethod
    def resolve(self, function_id: str) -> Callable:
        """Resolve one selected callable without materializing another catalog."""

    @abstractmethod
    def reference(self, function_id: str) -> FunctionReference:
        """Return a compiler reference without importing the callable locally."""
