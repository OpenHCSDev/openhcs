"""OpenHCS's execution server: the kernel's ZMQ execution server plus OpenHCS's function catalog."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from typing import ClassVar, Generic, TypeVar

from arraypipe.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationControlResponse,
    CustomFunctionRegistrationDestinationControlResponse,
    CustomFunctionRegistrationDestinationRequest,
    CustomFunctionRegistrationObservationControlResponse,
    CustomFunctionRegistrationObservationRequest,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from arraypipe.agent.dto.function_catalog_control_dto import (
    FunctionCatalogControlRequest,
    FunctionCatalogControlResponse,
    FunctionCatalogPreparationCancelRequest,
    FunctionCatalogPreparationControlResponse,
    FunctionCatalogPreparationStartRequest,
    FunctionCatalogPreparationStateControlResponse,
    FunctionCatalogPreparationStatusRequest,
    FunctionDetailControlRequest,
    FunctionDetailControlResponse,
    FunctionReferenceControlRequest,
    FunctionReferenceControlResponse,
)
from arraypipe.agent.dto.functions import (
    FunctionCatalogControlRequestABC,
    FunctionCatalogPreparationHandle,
    FunctionCatalogPreparationState,
    FunctionSearchRequest,
)
from arraypipe.agent.exceptions import AgentFacingErrorMixin
from arraypipe.runtime.zmq.zmq_control import (
    _CONTROL_BOUNDARY_ERRORS,
    ZMQControlMessageStrategy,
    ZMQControlRequestContext,
)
from arraypipe.runtime.zmq.zmq_execution_server import ZMQExecutionServer
from zmqruntime.startup import EndpointStartupStatusCallback

import openhcs.processing.func_registry as func_registry_module
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.runtime.runtime_util.function_catalog_preparation import FunctionCatalogPreparation


class FunctionCatalogMessageStrategy(ZMQControlMessageStrategy):
    """Template method for catalog requests gated by live preparation."""

    def _handle(
        self,
        message: dict,
        context: FunctionCatalogControlRequestContext,
    ) -> dict:
        preparation = context.function_catalog_preparation
        future = preparation.ensure_started()
        if not future.done():
            snapshot = preparation.snapshot()
            return FunctionCatalogPreparationControlResponse(
                status=snapshot,
            ).to_control_response()
        future.result()
        return self.handle_ready(
            message,
            context.function_catalog,
        )

    def handle_ready(
        self,
        message: dict,
        function_catalog: FunctionCatalogService,
    ) -> dict:
        """Handle one request after the endpoint catalog is ready."""
        request = self.request_type.from_control_payload(message)
        return self.handle_ready_request(request, function_catalog).to_control_response()

    @abstractmethod
    def handle_ready_request(
        self,
        request: object,
        function_catalog: FunctionCatalogService,
    ) -> object:
        """Produce the typed control response for a decoded ready-catalog request."""


class FunctionCatalogReadMessageStrategy(FunctionCatalogMessageStrategy):
    """Project the execution endpoint's authoritative callable catalog."""

    request_type = FunctionCatalogControlRequest
    registry_key = request_type.wire_type

    def handle_ready_request(
        self,
        request: FunctionCatalogControlRequest,
        function_catalog: FunctionCatalogService,
    ) -> FunctionCatalogControlResponse:
        catalog = function_catalog.catalog(
            compact_signatures=request.compact_signatures,
        )
        return FunctionCatalogControlResponse(value=catalog)


class FunctionCatalogSearchMessageStrategy(FunctionCatalogMessageStrategy):
    """Run the catalog owner's search policy at the execution endpoint."""

    request_type = FunctionSearchRequest
    registry_key = request_type.wire_type

    def handle_ready_request(
        self,
        request: FunctionSearchRequest,
        function_catalog: FunctionCatalogService,
    ) -> FunctionCatalogControlResponse:
        catalog = function_catalog.search(
            query=request.query,
            library=request.library,
            limit=request.limit,
            compact_signatures=request.compact_signatures,
        )
        return FunctionCatalogControlResponse(value=catalog)


class FunctionDetailReadMessageStrategy(FunctionCatalogMessageStrategy):
    """Project one callable detail from an exact endpoint catalog revision."""

    request_type = FunctionDetailControlRequest
    registry_key = request_type.wire_type

    def handle_ready_request(
        self,
        request: FunctionDetailControlRequest,
        function_catalog: FunctionCatalogService,
    ) -> FunctionDetailControlResponse:
        function_catalog.require_revision(request.catalog_revision)
        detail = function_catalog.get(
            request.function_id,
            max_doc_chars=request.max_doc_chars,
            compact_signature=request.compact_signature,
        )
        return FunctionDetailControlResponse(value=detail)


class FunctionReferenceReadMessageStrategy(FunctionCatalogMessageStrategy):
    """Transport one exact compiler reference from the catalog owner."""

    request_type = FunctionReferenceControlRequest
    registry_key = request_type.wire_type

    def handle_ready_request(
        self,
        request: FunctionReferenceControlRequest,
        function_catalog: FunctionCatalogService,
    ) -> FunctionReferenceControlResponse:
        function_catalog.require_revision(request.catalog_revision)
        return FunctionReferenceControlResponse(
            value=function_catalog.reference(request.function_id),
        )


class CustomFunctionRegistrationDestinationMessageStrategy(ZMQControlMessageStrategy):
    """Native store admission must not initialize/evaluate the function catalog."""

    request_type = CustomFunctionRegistrationDestinationRequest
    registry_key = request_type.wire_type

    def _handle(self, message: dict, context: FunctionCatalogControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return CustomFunctionRegistrationDestinationControlResponse(
            value=context.function_catalog.custom_function_registration_destination(
                request
            ),
        ).to_control_response()


PreparationRequestT = TypeVar(
    "PreparationRequestT", bound=FunctionCatalogControlRequestABC
)


class FunctionCatalogPreparationMessageStrategy(
    ZMQControlMessageStrategy,
    Generic[PreparationRequestT],
):
    """Responsive projection of the existing native preparation owner."""

    request_type: ClassVar[type[FunctionCatalogControlRequestABC]]

    def _handle(self, message: dict, context: FunctionCatalogControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return FunctionCatalogPreparationStateControlResponse(
            value=self.preparation_state(
                context.function_catalog_preparation, request
            ),
        ).to_control_response()

    @abstractmethod
    def preparation_state(
        self,
        preparation: FunctionCatalogPreparation,
        request: PreparationRequestT,
    ) -> FunctionCatalogPreparationState:
        """Each request owns its operation, not a string action bag."""


class StartFunctionCatalogPreparationStrategy(
    FunctionCatalogPreparationMessageStrategy[FunctionCatalogPreparationStartRequest],
):
    request_type = FunctionCatalogPreparationStartRequest
    registry_key = request_type.wire_type

    def preparation_state(
        self,
        preparation: FunctionCatalogPreparation,
        request: FunctionCatalogPreparationStartRequest,
    ) -> FunctionCatalogPreparationState:
        return preparation.start(request.connection)


class ReadFunctionCatalogPreparationStrategy(
    FunctionCatalogPreparationMessageStrategy[
        FunctionCatalogPreparationStatusRequest
    ],
):
    request_type = FunctionCatalogPreparationStatusRequest
    registry_key = request_type.wire_type

    def preparation_state(
        self,
        preparation: FunctionCatalogPreparation,
        request: FunctionCatalogPreparationStatusRequest,
    ) -> FunctionCatalogPreparationState:
        return preparation.observe(request.handle)


class CancelFunctionCatalogPreparationStrategy(
    FunctionCatalogPreparationMessageStrategy[
        FunctionCatalogPreparationCancelRequest
    ],
):
    request_type = FunctionCatalogPreparationCancelRequest
    registry_key = request_type.wire_type

    def preparation_state(
        self,
        preparation: FunctionCatalogPreparation,
        request: FunctionCatalogPreparationCancelRequest,
    ) -> FunctionCatalogPreparationState:
        return preparation.cancel_preparation(request.handle)


class CustomFunctionRegistrationMessageStrategy(ZMQControlMessageStrategy):
    """Register custom source through the execution endpoint catalog owner."""

    request_type = CustomFunctionRegistrationRequest
    registry_key = request_type.wire_type

    def _handle(self, message: dict, context: FunctionCatalogControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        try:
            context.function_catalog_preparation.observe(
                FunctionCatalogPreparationHandle(
                    request.connection, request.require_server_identity()
                )
            ).require_ready()
            return CustomFunctionRegistrationControlResponse(
                value=context.function_catalog.register_custom_function(
                    request
                ),
            ).to_control_response()
        except AgentFacingErrorMixin as error:
            return CustomFunctionRegistrationControlResponse(
                value=CustomFunctionRegistrationResult.uncertain_from_agent_error(
                    request, error.to_agent_error()
                ),
            ).to_control_response()
        except _CONTROL_BOUNDARY_ERRORS as error:
            return CustomFunctionRegistrationControlResponse(
                value=CustomFunctionRegistrationResult.uncertain(request, error),
            ).to_control_response()


class CustomFunctionRegistrationObservationMessageStrategy(ZMQControlMessageStrategy):
    """Read canonical source proofs without catalog preparation or evaluation."""

    request_type = CustomFunctionRegistrationObservationRequest
    registry_key = request_type.wire_type

    def _handle(self, message: dict, context: FunctionCatalogControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return CustomFunctionRegistrationObservationControlResponse(
            value=context.function_catalog.observe_custom_function_registration(
                request.handle
            ),
        ).to_control_response()


@dataclass(frozen=True, slots=True)
class FunctionCatalogControlRequestContext(ZMQControlRequestContext):
    """The control context of an OpenHCS server: its catalog and the catalog's preparation."""

    function_catalog: FunctionCatalogService
    function_catalog_preparation: FunctionCatalogPreparation


class OpenHCSExecutionServer(ZMQExecutionServer):
    """Owns OpenHCS's function catalog and its preparation across endpoint start and stop."""

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self._function_catalog = FunctionCatalogService()
        self._function_catalog_preparation = FunctionCatalogPreparation(self._function_catalog)

    @classmethod
    def prepare_capabilities(cls) -> None:
        FunctionCatalogPreparation.prepare_persistent_catalog()

    def prepare_runtime_capabilities(
        self,
        status_callback: EndpointStartupStatusCallback | None = None,
    ) -> None:
        self._function_catalog_preparation.prepare_before_serving(status_callback)
        super().prepare_runtime_capabilities(status_callback)

    def stop(self) -> None:
        try:
            super().stop()
        finally:
            self._function_catalog_preparation.cancel_and_join()

    def control_request_context(self) -> FunctionCatalogControlRequestContext:
        return FunctionCatalogControlRequestContext(
            compiled_artifacts=self._compiled_artifacts,
            function_catalog=self._function_catalog,
            function_catalog_preparation=self._function_catalog_preparation,
        )

    def prepare_pipeline_source(self, pipeline_code: str) -> None:
        """Load OpenHCS's processing-function registry when the source imports from it."""
        if func_registry_module.pipeline_source_requires_import_projection(pipeline_code):
            func_registry_module.initialize_registry()
