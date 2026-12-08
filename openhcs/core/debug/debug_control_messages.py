from __future__ import annotations

import json
import shutil
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

from zmqruntime.messages import TypedWireMessage

from openhcs.core.debug.debug_runtime import (
    DebugArtifactRef,
    DebugCommandType,
    DebugPausedWorkerStatus,
    DebugSnapshot,
)
from openhcs.core.debug.debug_types import (
    DebugControlResponse,
    DebugSessionRequest,
    SnapshotStoreRefSnapshotStoreBackendMixin,
)
from openhcs.core.payload.vfs_protocol import FileManagerLike


@dataclass(frozen=True)
class DebugSnapshotReadResponse(DebugControlResponse):
    """Control-channel response carrying snapshot metadata only."""

    snapshot: DebugSnapshot


@dataclass(frozen=True)
class DebugArtifactExportRequest(
    SnapshotStoreRefSnapshotStoreBackendMixin,
    DebugSessionRequest,
    TypedWireMessage,
):
    """Control-channel request for server-side artifact export/materialization."""

    wire_type: ClassVar[str] = "openhcs_debug_export_artifact"

    artifact_ref: DebugArtifactRef
    export_root: str

    @property
    def required_non_empty_values(self) -> tuple[tuple[str, str | None], ...]:
        return (
            ("debug_session_id", self.debug_session_id),
            ("export_root", self.export_root),
        )


@dataclass(frozen=True)
class DebugArtifactExportPlan:
    """Filesystem export plan executed in the worker/server namespace."""

    artifact_ref: DebugArtifactRef
    export_root: Path
    filemanager: FileManagerLike | None = None

    @property
    def source_path(self) -> Path:
        return Path(self.artifact_ref.preview_ref or self.artifact_ref.storage_ref)

    @property
    def destination_path(self) -> Path:
        suffix = self.source_path.suffix
        return self.export_root / f"{self.artifact_ref.name}{suffix}"

    def export(self) -> Path:
        if (
            self.artifact_ref.storage_backend is not None
            and self.filemanager is not None
        ):
            return self._export_vfs_payload()
        source_path = self.source_path
        if not source_path.exists():
            raise FileNotFoundError(
                f"Debug artifact source does not exist: {source_path}"
            )
        self.export_root.mkdir(parents=True, exist_ok=True)
        destination_path = self.destination_path
        if source_path.is_dir():
            shutil.copytree(source_path, destination_path, dirs_exist_ok=True)
        else:
            shutil.copy2(source_path, destination_path)
        return destination_path

    def _export_vfs_payload(self) -> Path:
        self.export_root.mkdir(parents=True, exist_ok=True)
        destination_path = self.destination_path
        payload = self.filemanager.load(
            self.artifact_ref.storage_ref,
            self.artifact_ref.storage_backend,
        )
        if isinstance(payload, bytes):
            destination_path.write_bytes(payload)
        elif isinstance(payload, str):
            destination_path.write_text(payload, encoding="utf-8")
        else:
            destination_path.write_text(
                json.dumps(payload, default=repr), encoding="utf-8"
            )
        return destination_path


@dataclass(frozen=True)
class DebugWorkerCommandRequest(DebugSessionRequest, TypedWireMessage):
    """Control-channel request for a persistent paused debug worker."""

    wire_type: ClassVar[str] = "openhcs_debug_worker_command"

    command_type: type[DebugCommandType]


@dataclass(frozen=True)
class DebugWorkerCommandResponse(DebugControlResponse):
    """Control-channel response for a persistent debug-worker command."""

    worker: DebugPausedWorkerStatus
