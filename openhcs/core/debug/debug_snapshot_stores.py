from __future__ import annotations

import json
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any
from uuid import uuid4

from python_introspect import project_dataclass

from openhcs.core.debug.debug_runtime import (
    DebugArtifactHydrationContext,
    DebugCommandType,
    DebugSnapshot,
    DebugSnapshotStore,
)
from openhcs.core.debug.debug_types import (
    DebugCursor,
    DebugSessionExecutionFieldsMixin,
    SnapshotStoreRefSnapshotStoreBackendMixin,
)
from openhcs.core.execution.session_events import StatusReported
from openhcs.core.payload.vfs_protocol import FileManagerLike


@dataclass(frozen=True, kw_only=True)
class SnapshotIdSnapshotStoreRefMixin(SnapshotStoreRefSnapshotStoreBackendMixin):
    """Shared snapshot_id, snapshot_store_ref, snapshot_store_backend declarations."""

    snapshot_id: str | None = None


@dataclass(frozen=True, kw_only=True)
class DebugSessionIdAxisIdMixin:
    """Shared debug_session_id, axis_id, command_type declarations."""

    debug_session_id: str
    axis_id: str | None = None
    command_type: type[DebugCommandType] | None = None
    cursor: DebugCursor | None = None


@dataclass(frozen=True, kw_only=True)
class DebugSession(
    DebugSessionExecutionFieldsMixin,
    DebugSessionIdAxisIdMixin,
):
    """Controller identity for one short-lived debug/test-mode execution."""

    execution_id: str | None = None
    subject_id: str | None = None
    breakpoints: tuple[DebugCursor, ...] = ()
    dirty_from_cursor: DebugCursor | None = None

    @classmethod
    def create(
        cls,
        *,
        execution_id: str | None = None,
        subject_id: str | None = None,
        axis_id: str | None = None,
        command_type: type[DebugCommandType] | None = None,
    ) -> DebugSession:
        return cls(
            debug_session_id=str(uuid4()),
            execution_id=execution_id,
            subject_id=subject_id,
            axis_id=axis_id,
            command_type=command_type,
        )

    def with_command(self, command_type: type[DebugCommandType]) -> DebugSession:
        return replace(self, command_type=command_type)

    def with_snapshot_store(
        self,
        *,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
        axis_id: str | None = None,
    ) -> DebugSession:
        return replace(
            self,
            axis_id=self.axis_id if axis_id is None else axis_id,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )

    def with_cursor(self, cursor: DebugCursor) -> DebugSession:
        return replace(self, cursor=cursor)

    def has_cursor(self) -> bool:
        return self.cursor is not None

    def has_dirty_from_cursor(self) -> bool:
        return self.dirty_from_cursor is not None

    def mark_dirty_from_cursor(self) -> DebugSession:
        if self.cursor is None:
            return self
        return replace(self, dirty_from_cursor=self.cursor)

    def for_session_from_session(self, owner: type[DebugTerminalSummary], terminal_status: str, completed_at_unix: float | None):
        """Handle session presence for DebugTerminalSummary.from_session."""
        if self.subject_id is None:
            raise ValueError('DebugTerminalSummary requires session.subject_id.')
        return project_dataclass(owner, self, terminal_status=terminal_status, completed_at_unix=completed_at_unix)

    def for_sessions_scope_id_pipeline_changed(self, owner) -> None:
        """Handle sessions[scope_id] presence for Session.pipeline_changed."""
        if self.dirty_from_cursor is not None:
            owner.publish(StatusReported('Debug snapshots downstream of the current cursor are dirty.'))


@dataclass(frozen=True, kw_only=True)
class DebugTerminalSummary(DebugSessionIdAxisIdMixin, SnapshotIdSnapshotStoreRefMixin):
    """Terminal UI/debug summary for one completed debug session."""

    subject_id: str
    terminal_status: str
    step_name: str | None = None
    callable_name: str | None = None
    completed_at_unix: float | None = None

    @property
    def command_type_name(self) -> str | None:
        """Return the command type's serialized name when recorded."""
        return None if self.command_type is None else self.command_type.name

    @classmethod
    def from_session(
        cls,
        session: DebugSession,
        *,
        terminal_status: str,
        completed_at_unix: float | None = None,
    ) -> DebugTerminalSummary:
        return session.for_session_from_session(cls, terminal_status, completed_at_unix)

    def with_snapshot(
        self,
        *,
        snapshot: DebugSnapshot,
        snapshot_id: str | None,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
    ) -> DebugTerminalSummary:
        return replace(
            self,
            snapshot_id=snapshot_id,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
            cursor=snapshot.cursor,
            axis_id=snapshot.axis_id,
            step_name=snapshot.step_name,
            callable_name=snapshot.callable_name,
        )


@dataclass(slots=True)
class LocalDebugSnapshotStore(DebugSnapshotStore):
    """Local filesystem-backed debug snapshot metadata store."""

    store_kind = "local"

    root_path: Path
    debug_session_id: str

    def __post_init__(self) -> None:
        self.root_path = Path(self.root_path)

    @classmethod
    def for_session(
        cls,
        *,
        root_path: str | Path,
        session: DebugSession,
    ) -> LocalDebugSnapshotStore:
        return cls(root_path=Path(root_path), debug_session_id=session.debug_session_id)

    @property
    def session_path(self) -> Path:
        return self.root_path / self.debug_session_id

    @property
    def manifest_path(self) -> Path:
        return self.session_path / "manifest.json"

    def snapshot_path(self, snapshot_id: str) -> Path:
        if not snapshot_id:
            raise ValueError("snapshot_id cannot be empty.")
        return self.session_path / f"{snapshot_id}.json"

    def _hydration_context(self) -> DebugArtifactHydrationContext:
        return DebugArtifactHydrationContext()

    def _ensure_session_dir(self) -> None:
        self.session_path.mkdir(parents=True, exist_ok=True)

    def _write_json_payload(self, path: Path, payload: Any) -> None:
        path.write_text(
            json.dumps(payload, indent=2, sort_keys=True),
            encoding="utf-8",
        )

    def _read_json_payload(self, path: Path) -> Any:
        return json.loads(path.read_text(encoding="utf-8"))

    def list_snapshot_ids(self) -> tuple[str, ...]:
        if not self.session_path.exists():
            return ()
        return tuple(
            path.stem
            for path in sorted(self.session_path.glob("*.json"))
            if path.name != self.manifest_path.name
        )


@dataclass(frozen=True)
class FileManagerDebugSnapshotStore(DebugSnapshotStore):
    """FileManager/VFS-backed debug snapshot metadata store."""

    store_kind = "filemanager"

    filemanager: FileManagerLike
    backend: str
    root_path: str | Path
    debug_session_id: str

    @property
    def session_path(self) -> str:
        return str(Path(self.root_path) / self.debug_session_id)

    @property
    def manifest_path(self) -> str:
        return str(Path(self.session_path) / "manifest.json")

    def snapshot_path(self, snapshot_id: str) -> str:
        if not snapshot_id:
            raise ValueError("snapshot_id cannot be empty.")
        return str(Path(self.session_path) / f"{snapshot_id}.json")

    def _hydration_context(self) -> DebugArtifactHydrationContext:
        return DebugArtifactHydrationContext(filemanager=self.filemanager)

    def _ensure_session_dir(self) -> None:
        self.filemanager.ensure_directory(self.session_path, self.backend)

    def _write_json_payload(self, path: str, payload: Any) -> None:
        self.filemanager.save(payload, path, self.backend)

    def _read_json_payload(self, path: str) -> Any:
        payload = self.filemanager.load(path, self.backend)
        if isinstance(payload, str):
            return json.loads(payload)
        return payload

    def list_snapshot_ids(self) -> tuple[str, ...]:
        if not self.filemanager.exists(self.session_path, self.backend):
            return ()
        return tuple(
            Path(path).stem
            for path in sorted(
                str(path)
                for path in self.filemanager.list_files(
                    self.session_path,
                    self.backend,
                    recursive=False,
                )
            )
            if Path(path).name != "manifest.json"
        )
