from __future__ import annotations

from concurrent.futures import CancelledError
from pathlib import Path

from arraypipe.agent.exceptions import AgentFacingErrorMixin
from arraypipe.callable.custom_functions.manager import CustomFunctionManager
from arraypipe.callable.function_reference import FunctionReference
from arraypipe.runtime.zmq.zmq_execution_client import ZMQExecutionClient
from zmqruntime import (
    OperationCancellation,
    OperationDeadline,
)
from zmqruntime.client import EndpointConnectionPolicy
from zmqruntime.messages import (
    ControlMessageType,
    ControlRequestHeader,
    EndpointApplicationCompatibilityError,
    PongResponse,
    ServerRole,
)
from zmqruntime.startup import EndpointStartupPhase

from openhcs.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationControlResponse,
    CustomFunctionRegistrationDestination,
    CustomFunctionRegistrationDestinationControlResponse,
    CustomFunctionRegistrationDestinationRequest,
    CustomFunctionRegistrationHandle,
    CustomFunctionRegistrationObservation,
    CustomFunctionRegistrationObservationControlResponse,
    CustomFunctionRegistrationObservationRequest,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from openhcs.agent.dto.function_catalog_control_dto import (
    FunctionCatalogControlRequest,
    FunctionCatalogControlResponse,
    FunctionCatalogPreparationControlResponse,
    FunctionCatalogPreparationStateControlResponse,
    FunctionDetailControlRequest,
    FunctionDetailControlResponse,
    FunctionReferenceControlRequest,
    FunctionReferenceControlResponse,
)
from openhcs.agent.dto.functions import (
    FunctionCatalogControlPayload,
    FunctionCatalogControlRequestABC,
    FunctionCatalogPage,
    FunctionCatalogPreparationState,
    FunctionDetail,
    FunctionSearchRequest,
)
from openhcs.application.zmq_config import OpenHCSZMQConfig
from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec


class FunctionCatalogEndpointUnavailableError(AgentFacingErrorMixin, RuntimeError):
    """The selected catalog connection cannot prove its execution owner."""

    agent_error_code = "function_catalog_endpoint_unavailable"
    agent_error_hint = (
        "The catalog owner is unavailable or changed. Explicitly select an existing "
        "execution runtime with openhcs_start_function_catalog_preparation; "
        "the rejected exchange delivered no catalog request and started no replacement runtime."
    )


class OpenHCSExecutionClient(ZMQExecutionClient):
    """OpenHCS's execution client: the kernel's client plus OpenHCS's function catalog.

    Adds catalog control, custom-function registration and catalog preparation,
    connects from the agent layer's connection spec, and lets the launched
    server write OpenHCS's custom-function store.
    """

    @classmethod
    def for_connection(
        cls,
        connection: ExecutionConnectionSpec,
        config: OpenHCSZMQConfig,
    ) -> OpenHCSExecutionClient:
        """The execution client for this exact connection."""
        return cls(
            port=connection.port,
            host=connection.host,
            persistent=connection.persistent,
            transport_mode=connection.transport_mode,
            config=config,
        )

    def application_write_paths(self) -> tuple[Path, ...]:
        return (CustomFunctionManager.default_storage_directory(),)

    def get_function_catalog(
        self,
        request: FunctionCatalogControlRequest,
        *,
        cancellation: OperationCancellation | None = None,
        endpoint_owner: OpenHCSExecutionClient | None = None,
    ) -> FunctionCatalogPage:
        """Read the authoritative callable catalog from this execution endpoint."""


        response = self._send_function_catalog_control_request(
            request,
            cancellation=cancellation,
            endpoint_owner=endpoint_owner,
        )
        return FunctionCatalogControlResponse.from_control_response(response).catalog

    def search_function_catalog(
        self,
        request: FunctionSearchRequest,
    ) -> FunctionCatalogPage:
        """Search this endpoint through the authoritative catalog ranking policy."""


        response = self._send_function_catalog_control_request(request)
        return FunctionCatalogControlResponse.from_control_response(response).catalog

    def get_function_detail(
        self,
        request: FunctionDetailControlRequest,
    ) -> FunctionDetail:
        """Read one callable detail from an exact endpoint catalog revision."""


        response = self._send_function_catalog_control_request(request)
        return FunctionDetailControlResponse.from_control_response(response).value

    def get_function_reference(
        self,
        request: FunctionReferenceControlRequest,
    ) -> FunctionReference:
        """Read one exact compiler reference from this execution endpoint."""


        response = self._send_function_catalog_control_request(request)
        return FunctionReferenceControlResponse.from_control_response(
            response
        ).value

    def register_custom_function(
        self,
        request: CustomFunctionRegistrationRequest,
        *,
        operation_deadline: OperationDeadline | None = None,
    ) -> CustomFunctionRegistrationResult:
        """Send one mutation; readiness belongs to preceding read-only discovery.

        Never poll/resend a source-bearing request, including when the server
        reports preparation pending. A missing mutation receipt is uncertain.
        """


        response = self._send_function_catalog_exchange(
            request,
            operation_deadline=operation_deadline,
        )
        return CustomFunctionRegistrationControlResponse.from_control_response(
            response
        ).value

    def custom_function_registration_destination(
        self,
        request: CustomFunctionRegistrationDestinationRequest,
        *,
        operation_deadline: OperationDeadline | None = None,
    ) -> CustomFunctionRegistrationDestination:
        """Require the selected endpoint's native admission contract before mutation."""
        response = self._send_function_catalog_exchange(
            request,
            operation_deadline=operation_deadline,
        )
        return (
            CustomFunctionRegistrationDestinationControlResponse.from_control_response(
                response
            ).value
        )

    def observe_custom_function_registration(
        self, handle: CustomFunctionRegistrationHandle,
    ) -> CustomFunctionRegistrationObservation:
        """One read-only exchange; never register/load the requested source."""
        response = self._send_function_catalog_exchange(
            CustomFunctionRegistrationObservationRequest(handle),
        )
        return CustomFunctionRegistrationObservationControlResponse.from_control_response(response).value

    def function_catalog_preparation(
        self,
        request: FunctionCatalogControlRequestABC,
        *,
        operation_deadline: OperationDeadline | None = None,
    ) -> FunctionCatalogPreparationState:
        """One responsive start/status/cancel exchange on an existing endpoint."""

        response = self._send_function_catalog_exchange(
            request,
            operation_deadline=operation_deadline,
        )
        return FunctionCatalogPreparationStateControlResponse.from_control_response(
            response
        ).value

    def _send_function_catalog_control_request(
        self,
        request: FunctionCatalogControlRequestABC,
        *,
        cancellation: OperationCancellation | None = None,
        endpoint_owner: OpenHCSExecutionClient | None = None,
    ) -> dict:
        """Poll read-only discovery while endpoint catalog preparation is active."""


        cancellation = cancellation or OperationCancellation()
        last_preparation_sequence: int | None = None
        while True:
            if cancellation.requested():
                raise CancelledError("Function catalog preparation was cancelled")
            response = self._send_function_catalog_exchange(
                request, cancellation=cancellation, endpoint_owner=endpoint_owner
            )
            pending = FunctionCatalogPreparationControlResponse.from_control_response(
                response
            )
            if pending is None:
                if last_preparation_sequence is not None:
                    self._emit_connection_status(
                        EndpointStartupPhase.CONNECTED,
                        "Function catalog is ready",
                    )
                return response
            if pending.status.sequence != last_preparation_sequence:
                last_preparation_sequence = pending.status.sequence
                self._emit_connection_status(
                    pending.status.phase,
                    pending.status.message,
                )
            if cancellation.wait(pending.retry_after_seconds):
                raise CancelledError("Function catalog preparation was cancelled")

    def _send_function_catalog_exchange(
        self,
        request: FunctionCatalogControlRequestABC,
        *,
        operation_deadline: OperationDeadline | None = None,
        cancellation: OperationCancellation | None = None,
        endpoint_owner: OpenHCSExecutionClient | None = None,
    ) -> dict:
        """Admit one nominal catalog control without creating or adopting an owner.

        The original connection handshake is the only incarnation authority.
        Read-only preparation polling calls this per exchange; mutations call it
        once and never enter that polling path.
        """

        payload = FunctionCatalogControlPayload.from_request(request)
        deadline = operation_deadline or OperationDeadline.after_milliseconds(
            self.config.control_timeout_ms, operation="function catalog control"
        )
        deadline.remaining_seconds()
        if cancellation is not None and cancellation.requested():
            raise CancelledError("Function catalog preparation was cancelled")
        owner = self if endpoint_owner is None else endpoint_owner
        if not owner.is_connected() and not owner.new_connection_attempt(
            cancellation=cancellation
        ).connect(EndpointConnectionPolicy.ATTACH_EXISTING, deadline.cap_seconds(1.0)):
            raise FunctionCatalogEndpointUnavailableError(
                "Function catalog requires an existing execution endpoint."
            )
        expected = owner.connected_endpoint
        if expected is None:
            raise FunctionCatalogEndpointUnavailableError(
                "Catalog attachment returned no connection-owned handshake."
            )
        identity = expected.process_identity
        if identity is None:
            raise FunctionCatalogEndpointUnavailableError(
                "Catalog connection has no native process-incarnation proof."
            )
        if owner.known_server_process_is_alive() is False:
            raise FunctionCatalogEndpointUnavailableError(
                f"Selected catalog owner {identity!r} has exited."
            )
        if expected.server_role is not ServerRole.EXECUTION:
            raise FunctionCatalogEndpointUnavailableError(
                "Catalog connection is not a compatible OpenHCS execution runtime."
            )
        try:
            owner.require_compatible_endpoint()
        except EndpointApplicationCompatibilityError as error:
            raise FunctionCatalogEndpointUnavailableError(str(error)) from error
        # PING is the existing generic endpoint observation, not a catalog request.
        # Clamp its original one-second observation to the caller's remaining budget.
        try:
            observed = PongResponse.from_dict(
                self._send_control_request(
                    ControlRequestHeader(ControlMessageType.PING).to_dict(),
                    timeout_ms=min(1000, deadline.remaining_milliseconds()),
                )
            )
        except (TimeoutError, KeyError, TypeError, ValueError) as error:
            raise FunctionCatalogEndpointUnavailableError(
                f"Could not verify selected catalog owner: {error}"
            ) from error
        # Compare the binding projected from the original typed handshake; volatile
        # readiness/resource/progress fields are not incarnation authorities.
        if (
            observed.process_identity,
            observed.port,
            observed.control_port,
            observed.server_role,
            observed.application,
        ) != (
            identity,
            expected.port,
            expected.control_port,
            expected.server_role,
            expected.application,
        ):
            raise FunctionCatalogEndpointUnavailableError(
                f"Catalog endpoint no longer belongs to {identity!r}; "
                f"observed {observed.process_identity!r} ({observed.server_role.value})."
            )
        if cancellation is not None and cancellation.requested():
            raise CancelledError("Function catalog preparation was cancelled")
        return self._send_control_request(
            payload.to_dict(), timeout_ms=deadline.remaining_milliseconds()
        )
