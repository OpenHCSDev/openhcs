"""Debugger projection built from the normal OpenHCS progress stream."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass, replace
from typing import Mapping, Sequence

from zmqruntime.messages import QueuedExecutionInfo, RunningExecutionInfo

from openhcs.core.debug.debug_runtime import DebugProgressContext

from openhcs.core.progress.projection import (
    ExecutionRuntimeProjection,
    build_execution_runtime_projection,
)
from openhcs.core.debug.debug_runtime import DebugSession, DebugSnapshot, DebugTerminalSummary
from openhcs.core.progress.types import ProgressEvent


@dataclass(frozen=True)
class DebugProgressRecord:
    """One debug-aware progress event with parsed typed context."""

    event: ProgressEvent
    context: DebugProgressContext
    snapshot: DebugSnapshot | None = None

    @classmethod
    def from_progress_event(
        cls,
        event: ProgressEvent,
    ) -> DebugProgressRecord | None:
        context = DebugProgressContext.from_context(event.context)
        if context is None:
            return None
        return cls(event=event, context=context)

    def with_snapshot(self, snapshot: DebugSnapshot | None) -> DebugProgressRecord:
        return replace(self, snapshot=snapshot)

    @property
    def cursor(self) -> DebugCursor:
        return self.context.cursor

    @property
    def progress_identity(self) -> ProgressIdentity:
        return self.event.identity

    @property
    def boundary(self) -> DebugBoundaryState | None:
        return self.snapshot

    @property
    def snapshot_id(self) -> str | None:
        return self.context.snapshot_id

    @property
    def step_name(self) -> str:
        boundary = self.boundary
        if boundary is not None:
            return boundary.step_name
        return self.event.step_name

    @property
    def callable_name(self) -> str | None:
        boundary = self.boundary
        if boundary is None:
            return None
        return boundary.callable_name


@dataclass(frozen=True)
class DebugRuntimeFrame:
    """Current or historical frame derived from one debug progress record."""

    record: DebugProgressRecord

    @property
    def cursor(self) -> DebugCursor:
        return self.record.cursor

    @property
    def event_type(self) -> type[DebugBoundary]:
        return self.record.context.event_type

    @property
    def snapshot_id(self) -> str | None:
        return self.record.snapshot_id

    @property
    def step_name(self) -> str:
        return self.record.step_name

    @property
    def callable_name(self) -> str | None:
        return self.record.callable_name


@dataclass(frozen=True, kw_only=True)
class SessionTerminalSummaryMixin:
    """Hoisted session, terminal_summary declarations from EventsByExecutionSessionMixin."""

    session: DebugSession | None = None
    terminal_summary: DebugTerminalSummary | None = None


@dataclass(frozen=True, kw_only=True)
class RuntimeProjectionSessionMixin:
    """Shared runtime_projection, session, terminal_summary declarations."""

    runtime_projection: ExecutionRuntimeProjection


@dataclass(frozen=True, kw_only=True)
class DebugRuntimeProjection(
    RuntimeProjectionSessionMixin,
    SessionTerminalSummaryMixin,
):
    """Generic debugger state projected from progress and debug contexts."""

    current_frame: DebugRuntimeFrame | None = None
    last_frame: DebugRuntimeFrame | None = None
    records: tuple[DebugProgressRecord, ...] = ()

    @classmethod
    def empty(
        cls,
        runtime_projection: ExecutionRuntimeProjection | None = None,
    ) -> DebugRuntimeProjection:
        return cls(
            runtime_projection=runtime_projection or ExecutionRuntimeProjection()
        )

    @property
    def has_active_frame(self) -> bool:
        return self.current_frame is not None

    @property
    def debug_session_id(self) -> str | None:
        if self.session is not None:
            return self.session.debug_session_id
        if self.terminal_summary is not None:
            return self.terminal_summary.debug_session_id
        if self.current_frame is not None:
            return self.current_frame.record.context.debug_session_id
        if self.last_frame is not None:
            return self.last_frame.record.context.debug_session_id
        return None

    @property
    def current_progress_identity(self) -> ProgressIdentity | None:
        if self.current_frame is None:
            return None
        return self.current_frame.record.progress_identity


@dataclass(frozen=True, kw_only=True)
class EventsByExecutionSessionMixin(SessionTerminalSummaryMixin):
    """Shared events_by_execution, session, terminal_summary declarations."""

    events_by_execution: Mapping[str, Sequence[ProgressEvent]]
    snapshots: Sequence[DebugSnapshot] = ()


class SnapshotIdPresence2(ABC):
    """Presence family for snapshot_id in DebugProjectionSource.snapshot_for_id."""

    def for_snapshot_id_snapshot_for_id_2(self, owner: DebugProjectionSource) -> DebugSnapshot | None:
        """Apply snapshot_id presence in DebugProjectionSource.snapshot_for_id."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> SnapshotIdPresence2:
        return AbsentSnapshotIdPresence2() if value is None else HeldSnapshotIdPresence2(value)


@dataclass(frozen=True)
class AbsentSnapshotIdPresence2(SnapshotIdPresence2):
    """Absent `SnapshotIdPresence2` carrying no value."""


@dataclass(frozen=True)
class HeldSnapshotIdPresence2(SnapshotIdPresence2):
    """Held `SnapshotIdPresence2` carrying its present value."""

    value: str

    def for_snapshot_id_snapshot_for_id_2(self, owner: DebugProjectionSource) -> DebugSnapshot | None:
        for snapshot in owner.snapshots:
            if snapshot.snapshot_id == self.value:
                return snapshot
        return None


@dataclass(frozen=True, kw_only=True)
class DebugProjectionSource(
    RuntimeProjectionSessionMixin,
    EventsByExecutionSessionMixin,
):
    """Core inputs required to build a debug runtime projection."""

    def snapshot_for_id(self, snapshot_id: SnapshotIdPresence2) -> DebugSnapshot | None:
        return snapshot_id.for_snapshot_id_snapshot_for_id_2(self)

    def for_source_current_frame(self, records: Sequence[DebugProgressRecord]) -> DebugRuntimeFrame | None:
        """Handle source presence for DebugRuntimeProjectionBuilder._current_frame."""
        if self.terminal_summary is not None:
            return None
        if not records:
            return None
        if self.session is None or self.session.cursor is None:
            return DebugRuntimeFrame(records[-1])
        for record in reversed(records):
            if record.cursor == self.session.cursor:
                return DebugRuntimeFrame(record)
        return DebugRuntimeFrame(records[-1])

    def for_source_session_id_for_source(self) -> str | None:
        """Handle source presence for DebugRuntimeProjectionBuilder._session_id_for_source."""
        if self.session is not None:
            return self.session.debug_session_id
        if self.terminal_summary is not None:
            return self.terminal_summary.debug_session_id
        return None


class DebugRuntimeProjectionBuilder:
    """Build debugger state from progress events and debug progress context."""

    def build(
        self,
        source: DebugProjectionSource,
    ) -> DebugRuntimeProjection:
        records = self._records_from_events(source)
        last_frame = self._last_frame(records)
        current_frame = self._current_frame(source=source, records=records)
        return DebugRuntimeProjection(
            runtime_projection=source.runtime_projection,
            session=source.session,
            terminal_summary=source.terminal_summary,
            current_frame=current_frame,
            last_frame=last_frame,
            records=records,
        )

    def _records_from_events(
        self,
        source: DebugProjectionSource,
    ) -> tuple[DebugProgressRecord, ...]:
        session_id = self._session_id_for_source(source)
        records: list[DebugProgressRecord] = []
        for events in source.events_by_execution.values():
            for event in events:
                record = DebugProgressRecord.from_progress_event(event)
                if record is None:
                    continue
                if session_id is not None and record.context.debug_session_id != session_id:
                    continue
                records.append(
                    record.with_snapshot(source.snapshot_for_id(SnapshotIdPresence2.from_optional(record.snapshot_id)))
                )
        return tuple(sorted(records, key=lambda record: record.event.timestamp))

    def _last_frame(
        self,
        records: Sequence[DebugProgressRecord],
    ) -> DebugRuntimeFrame | None:
        if not records:
            return None
        return DebugRuntimeFrame(records[-1])

    def _current_frame(
        self,
        *,
        source: DebugProjectionSource,
        records: Sequence[DebugProgressRecord],
    ) -> DebugRuntimeFrame | None:
        return source.for_source_current_frame(records)

    def _session_id_for_source(
        self,
        source: DebugProjectionSource,
    ) -> str | None:
        return source.for_source_session_id_for_source()


@dataclass(frozen=True, kw_only=True)
class RuntimeProjectionSource(EventsByExecutionSessionMixin):
    """Shared input for all core runtime projections over one event snapshot."""

    running_executions: Sequence[RunningExecutionInfo] = ()
    queued_executions: Sequence[QueuedExecutionInfo] = ()


@dataclass(frozen=True)
class RuntimeProjectionBundle:
    """Core runtime projections built from the same progress event snapshot."""

    execution: ExecutionRuntimeProjection
    debug: DebugRuntimeProjection

    @classmethod
    def empty(cls) -> RuntimeProjectionBundle:
        execution = ExecutionRuntimeProjection()
        return cls(
            execution=execution,
            debug=DebugRuntimeProjection.empty(execution),
        )


class RuntimeProjectionBuilder:
    """Build all core runtime projections from one progress event snapshot."""

    def __init__(
        self,
        *,
        debug_builder: DebugRuntimeProjectionBuilder | None = None,
    ) -> None:
        self._debug_builder = debug_builder or DebugRuntimeProjectionBuilder()

    def build(
        self,
        source: RuntimeProjectionSource,
    ) -> RuntimeProjectionBundle:
        events_by_execution = {
            execution_id: list(events)
            for execution_id, events in source.events_by_execution.items()
        }
        execution_projection = build_execution_runtime_projection(
            events_by_execution,
            running_executions=source.running_executions,
            queued_executions=source.queued_executions,
        )
        debug_projection = self._debug_builder.build(
            DebugProjectionSource(
                events_by_execution=events_by_execution,
                runtime_projection=execution_projection,
                session=source.session,
                terminal_summary=source.terminal_summary,
                snapshots=source.snapshots,
            )
        )
        return RuntimeProjectionBundle(
            execution=execution_projection,
            debug=debug_projection,
        )


def is_debug_projection_export(name: str, value: object) -> bool:
    return (
        isinstance(value, type)
        and value.__module__ == __name__
        and not name.startswith("_")
    )


__all__ = tuple(
    name for name, value in globals().items() if is_debug_projection_export(name, value)
)
