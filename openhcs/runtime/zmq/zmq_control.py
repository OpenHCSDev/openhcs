"""Registered OpenHCS control request routing for the execution server."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, ClassVar, Generic, TypeVar

from metaclass_registry import AutoRegisterMeta, RegistryFamily, RegistryKeyAttribute
from zmqruntime.messages import MessageFields, ResponseType

from openhcs.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationControlResponse,
    CustomFunctionRegistrationDestinationControlResponse,
    CustomFunctionRegistrationDestinationRequest,
    CustomFunctionRegistrationObservationControlResponse,
    CustomFunctionRegistrationObservationRequest,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from openhcs.agent.dto.function_catalog_control_dto import (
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
from openhcs.agent.dto.functions import (
    FunctionCatalogControlRequestABC,
    FunctionCatalogPreparationHandle,
    FunctionCatalogPreparationState,
    FunctionSearchRequest,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.core.debug.debug_control_messages import (
    DebugArtifactExportPlan,
    DebugArtifactExportRequest,
    DebugSnapshotReadResponse,
    DebugWorkerCommandRequest,
    DebugWorkerCommandResponse,
)
from openhcs.core.debug.debug_execution_policies import (
    FileManagerDebugSnapshotStore,
    LocalDebugSnapshotStore,
)
from openhcs.core.debug.debug_runtime import DebugPausedWorkerRegistry
from openhcs.core.debug.debug_types import (
    DebugArtifactExportResponse,
    DebugRuntimeInspectionRequest,
    DebugRuntimeInspectionResponse,
    DebugSnapshotReadRequest,
)
from openhcs.core.debug.debug_views import runtime_inspection_view
from openhcs.core.util.artifact_inspection import (
    CompiledArtifactInspection,
    CompiledArtifactInspectionRequest,
    CompiledArtifactInspectionResponse,
)
from openhcs.runtime.runtime_util.function_catalog_preparation import FunctionCatalogPreparation
from openhcs.runtime.zmq.zmq_compilation import ZMQCompileArtifactRecord
@dataclass(frozen=True, slots=True)
class ZMQControlRequestContext:
    """Server-owned resources available to registered control strategies."""

    compiled_artifacts: Mapping[str, ZMQCompileArtifactRecord]
    function_catalog: FunctionCatalogService | None = None
    function_catalog_preparation: FunctionCatalogPreparation | None = None

    @classmethod
    def empty(cls) -> ZMQControlRequestContext:
        return cls(compiled_artifacts={})

    def require_function_catalog(self) -> FunctionCatalogService:
        """Return the catalog owned by the serving execution endpoint."""

        if self.function_catalog is None:
            raise RuntimeError(
                "The execution endpoint did not provide its function catalog service."
            )
        return self.function_catalog

    def require_function_catalog_preparation(self) -> FunctionCatalogPreparation:
        """Return the preparation lifecycle owned by this execution endpoint."""

        if self.function_catalog_preparation is None:
            raise RuntimeError(
                "The execution endpoint did not provide function catalog preparation."
            )
        return self.function_catalog_preparation


_CONTROL_BOUNDARY_ERRORS: tuple[type[Exception], ...] = (
    KeyError,
    LookupError,
    OSError,
    RuntimeError,
    TypeError,
    ValueError,
)


class ZMQControlMessageStrategy(ABC, metaclass=AutoRegisterMeta):
    """Registered handler for one OpenHCS control message type."""

    __registry_family__ = RegistryFamily(RegistryKeyAttribute.REGISTRY_KEY)

    registry_key: ClassVar[str | None] = None

    def handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        """Handle one typed control message at the ZMQ protocol boundary."""

        try:
            return self._handle(message, context)
        except _CONTROL_BOUNDARY_ERRORS as error:
            return self.error_response(error)

    @abstractmethod
    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        """Execute one typed control message and return its wire response."""

    @staticmethod
    def error_response(error: Exception) -> dict:
        return {
            MessageFields.STATUS: ResponseType.ERROR.value,
            MessageFields.ERROR: str(error),
        }


class DebugControlMessageSupportMixin:
    """Storage construction shared only by debug control strategy leaves."""

    @staticmethod
    def snapshot_store_for_request(request):

        if request.snapshot_store_backend is None:
            return LocalDebugSnapshotStore(
                root_path=request.snapshot_store_ref,
                debug_session_id=request.debug_session_id,
            )

        from polystore.base import ensure_storage_registry, storage_registry
        from polystore.filemanager import FileManager

        ensure_storage_registry()
        return FileManagerDebugSnapshotStore(
            filemanager=FileManager(storage_registry),
            backend=request.snapshot_store_backend,
            root_path=request.snapshot_store_ref,
            debug_session_id=request.debug_session_id,
        )

    @staticmethod
    def artifact_filemanager(request):
        if request.artifact_ref.storage_backend is None:
            return None
        from polystore.base import ensure_storage_registry, storage_registry
        from polystore.filemanager import FileManager

        ensure_storage_registry()
        return FileManager(storage_registry)


class ZMQControlMessageRouter:
    """Nominal facade for registered OpenHCS control messages."""

    @classmethod
    def handles(cls, message: dict) -> bool:
        return message.get(MessageFields.TYPE) in ZMQControlMessageStrategy.__registry__

    @classmethod
    def handle(
        cls,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        message_type = message.get(MessageFields.TYPE)
        strategy_type = ZMQControlMessageStrategy.__registry__.get(message_type)
        if strategy_type is None:
            raise ValueError(
                f"Unsupported OpenHCS control message type {message_type!r}."
            )
        return strategy_type().handle(message, context)


class CompiledArtifactInspectionMessageStrategy(ZMQControlMessageStrategy):
    """Read the exact artifact plans retained by one compile artifact."""

    registry_key = CompiledArtifactInspectionRequest.wire_type

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        request = CompiledArtifactInspectionRequest.from_dict(message)
        record = context.compiled_artifacts.get(request.compile_artifact_id)
        if record is None:
            raise KeyError(
                f"Compile artifact {request.compile_artifact_id!r} is unavailable."
            )
        inspection = CompiledArtifactInspection.from_execution_bundle(
            compile_artifact_id=record.execution_id,
            subject_id=record.subject_id,
            bundle=record.compilation.execution_bundle,
        )
        return CompiledArtifactInspectionResponse(
            inspection=inspection
        ).to_control_response()


class FunctionCatalogMessageStrategy(ZMQControlMessageStrategy):
    """Template method for catalog requests gated by live preparation."""

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        preparation = context.require_function_catalog_preparation()
        future = preparation.ensure_started()
        if not future.done():
            snapshot = preparation.snapshot()
            return FunctionCatalogPreparationControlResponse(
                status=snapshot,
            ).to_control_response()
        future.result()
        return self.handle_ready(
            message,
            context.require_function_catalog(),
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

    def _handle(self, message: dict, context: ZMQControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return CustomFunctionRegistrationDestinationControlResponse(
            value=context.require_function_catalog().custom_function_registration_destination(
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

    def _handle(self, message: dict, context: ZMQControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return FunctionCatalogPreparationStateControlResponse(
            value=self.preparation_state(
                context.require_function_catalog_preparation(), request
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

    def _handle(self, message: dict, context: ZMQControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        try:
            context.require_function_catalog_preparation().observe(
                FunctionCatalogPreparationHandle(
                    request.connection, request.require_server_identity()
                )
            ).require_ready()
            return CustomFunctionRegistrationControlResponse(
                value=context.require_function_catalog().register_custom_function(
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

    def _handle(self, message: dict, context: ZMQControlRequestContext) -> dict:
        request = self.request_type.from_control_payload(message)
        return CustomFunctionRegistrationObservationControlResponse(
            value=context.require_function_catalog().observe_custom_function_registration(
                request.handle
            ),
        ).to_control_response()


class DebugSnapshotReadMessageStrategy(
    DebugControlMessageSupportMixin,
    ZMQControlMessageStrategy,
):
    """Handle debug snapshot read control messages."""

    registry_key = DebugSnapshotReadRequest.wire_type

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        del context
        request = DebugSnapshotReadRequest.from_dict(message)
        snapshot = self.snapshot_store_for_request(request).read_snapshot(
            request.snapshot_id
        )
        return DebugSnapshotReadResponse(snapshot=snapshot).to_control_response()


class DebugWorkerCommandMessageStrategy(ZMQControlMessageStrategy):
    """Handle persistent paused-worker control messages."""

    registry_key = DebugWorkerCommandRequest.wire_type

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        del context
        request = DebugWorkerCommandRequest.from_dict(message)
        worker = DebugPausedWorkerRegistry.controller_for(
            request.debug_session_id
        ).apply_command(request.command_type)
        return DebugWorkerCommandResponse(worker=worker).to_control_response()


class DebugArtifactExportMessageStrategy(
    DebugControlMessageSupportMixin,
    ZMQControlMessageStrategy,
):
    """Handle debug artifact export control messages."""

    registry_key = DebugArtifactExportRequest.wire_type

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        del context
        request = DebugArtifactExportRequest.from_dict(message)
        exported_path = DebugArtifactExportPlan(
            artifact_ref=request.artifact_ref,
            export_root=Path(request.export_root),
            filemanager=self.artifact_filemanager(request),
        ).export()
        return DebugArtifactExportResponse(
            exported_ref=str(exported_path)
        ).to_control_response()


class DebugRuntimeInspectionMessageStrategy(ZMQControlMessageStrategy):
    """Handle paused-worker live runtime inspection requests."""

    registry_key = DebugRuntimeInspectionRequest.wire_type

    def _handle(
        self,
        message: dict,
        context: ZMQControlRequestContext,
    ) -> dict:
        del context
        request = DebugRuntimeInspectionRequest.from_dict(message)

        controller = DebugPausedWorkerRegistry.controller_for(
            request.debug_session_id
        )
        view_model = runtime_inspection_view(controller)
        return DebugRuntimeInspectionResponse(
            view_model=view_model
        ).to_control_response()
