"""Registered OpenHCS control request routing for the execution server."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from arraypipe.debug.debug_control_messages import (
    DebugArtifactExportPlan,
    DebugArtifactExportRequest,
    DebugSnapshotReadResponse,
    DebugWorkerCommandRequest,
    DebugWorkerCommandResponse,
)
from arraypipe.debug.debug_runtime import DebugPausedWorkerRegistry
from arraypipe.debug.debug_snapshot_stores import (
    FileManagerDebugSnapshotStore,
    LocalDebugSnapshotStore,
)
from arraypipe.debug.debug_types import (
    DebugArtifactExportResponse,
    DebugRuntimeInspectionRequest,
    DebugRuntimeInspectionResponse,
    DebugSnapshotReadRequest,
)
from arraypipe.debug.debug_views import runtime_inspection_view
from arraypipe.util.artifact_inspection import (
    CompiledArtifactInspection,
    CompiledArtifactInspectionRequest,
    CompiledArtifactInspectionResponse,
)
from metaclass_registry import AutoRegisterMeta, RegistryFamily, RegistryKeyAttribute
from zmqruntime.messages import MessageFields, ResponseType

from openhcs.runtime.zmq.zmq_compilation import ZMQCompileArtifactRecord
@dataclass(frozen=True, slots=True)
class ZMQControlRequestContext:
    """Server-owned resources available to registered control strategies."""

    compiled_artifacts: Mapping[str, ZMQCompileArtifactRecord]

    @classmethod
    def empty(cls) -> ZMQControlRequestContext:
        return cls(compiled_artifacts={})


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
