from __future__ import annotations

import dataclasses
from dataclasses import dataclass
from typing import Callable, ClassVar, Mapping
from uuid import uuid4

from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.debug.debug_runtime import (
    DebugBoundary,
    DebugEvent,
    DebugEventSink,
    DebugExecutionContext,
    DebugInvocationExecutionStrategy,
    DebugPausedWorkerController,
    DebugSnapshot,
    DebugSnapshotStore,
    NeverStopDebugInvocationExecutionStrategy,
)
from openhcs.core.debug.debug_snapshot_stores import (
    FileManagerDebugSnapshotStore,
    SnapshotIdSnapshotStoreRefMixin,
)
from openhcs.core.debug.debug_types import (
    DebugCursor,
    DebugSessionRequest,
    SnapshotStoreRefSnapshotStoreBackendMixin,
)
from openhcs.core.progress.types import (
    PatternGroupProgressPhase,
    ProgressContextPayload,
    ProgressExecutionContext,
)


@dataclass(frozen=True, kw_only=True)
class DebugProgressContext(
    SnapshotStoreRefSnapshotStoreBackendMixin,
    ProgressContextPayload,
):
    """Small debug context intended for ProgressEvent.context transport."""

    context_key: ClassVar[str] = "debug"

    debug_session_id: str
    snapshot_id: str | None
    cursor: DebugCursor
    event_type: type[DebugBoundary]

    def with_snapshot_id_present(self) -> DebugProgressContext | None:
        """Return this context only when it references a persisted snapshot id."""
        return None if self.snapshot_id is None else self

    def has_snapshot_location(self) -> bool:
        """Whether this debug context identifies a persisted snapshot location."""
        return self.snapshot_store_ref is not None and self.snapshot_id is not None

    def load_snapshot_for_inspector(self, inspector, service_adapter):
        """Load the snapshot referenced by this context into ``inspector``."""
        if self.snapshot_store_backend is None:
            return inspector.load_snapshot(
                root_path=self.snapshot_store_ref,
                debug_session_id=self.debug_session_id,
                snapshot_id=self.snapshot_id,
            )
        return inspector.load_snapshot_from_store(
            store=FileManagerDebugSnapshotStore(
                filemanager=service_adapter.get_file_manager(),
                backend=self.snapshot_store_backend,
                root_path=self.snapshot_store_ref,
                debug_session_id=self.debug_session_id,
            ),
            snapshot_id=self.snapshot_id,
        )

    def read_snapshot(self, zmq_client: object) -> DebugSnapshot | None:
        """Fetch the server-side debug snapshot referenced by this context, if readable."""
        if self.snapshot_store_ref is None or self.snapshot_id is None:
            return None
        return zmq_client.get_debug_snapshot(
            debug_session_id=self.debug_session_id,
            snapshot_id=self.snapshot_id,
            snapshot_store_ref=self.snapshot_store_ref,
            snapshot_store_backend=self.snapshot_store_backend,
        )

    @classmethod
    def from_event(
        cls,
        *,
        debug_session_id: str,
        event: DebugEvent,
        snapshot_id: str | None = None,
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
    ) -> DebugProgressContext:
        if not debug_session_id:
            raise ValueError("debug_session_id cannot be empty.")
        return cls(
            debug_session_id=debug_session_id,
            snapshot_id=snapshot_id,
            cursor=event.cursor,
            event_type=event.event_type,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )


@dataclass(frozen=True, kw_only=True)
class DebugProgressEventRequest(SnapshotIdSnapshotStoreRefMixin, DebugSessionRequest):
    """Request for one lightweight ProgressEvent announcing debug state."""

    debug_event: DebugEvent
    progress_context: ProgressExecutionContext
    completed: int = 0
    total: int = 1
    percent: float = 0.0

    @property
    def required_non_empty_values(self) -> tuple[tuple[str, str | None], ...]:
        return (
            ("debug_session_id", self.debug_session_id),
            *(
                (
                    field.name,
                    getattr(
                        self.progress_context,
                        field.name,
                    )
                )
                for field in dataclasses.fields(
                    ProgressExecutionContext
                )
            ),
        )

    def debug_progress_context(self) -> DebugProgressContext:
        return DebugProgressContext.from_event(
            debug_session_id=self.debug_session_id,
            event=self.debug_event,
            snapshot_id=self.snapshot_id,
            snapshot_store_ref=self.snapshot_store_ref,
            snapshot_store_backend=self.snapshot_store_backend,
        )

    def to_progress_event(self) -> ProgressEvent:
        if self.debug_event.axis_id is None:
            raise ValueError("DebugProgressEventRequest requires debug_event.axis_id.")
        return self.progress_context.event(
            axis_id=self.debug_event.axis_id,
            step_name=self.debug_event.step_name,
            phase=PatternGroupProgressPhase,
            status=self.debug_event.event_type.progress_status,
            percent=self.percent,
            completed=self.completed,
            total=self.total,
            message=self.debug_event.event_type.name,
            context=self.debug_progress_context().to_context(),
            error=self.debug_event.exception,
            traceback=self.debug_event.traceback_text,
        )


class NoOpDebugEventSink(DebugEventSink):
    """Default sink used by production execution."""

    sink_kind = "noop"

    def record(self, event: DebugEvent) -> None:
        del event

    def record_before_invocation(
        self,
        executor: object,
        main_data_arg: object,
        final_kwargs: Mapping[str, object],
        *,
        loaded_artifact_payloads: Mapping[ArtifactSpecRef, object],
        plane_projector: object,
    ) -> None:
        del executor, main_data_arg, final_kwargs, loaded_artifact_payloads, plane_projector

    def record_exception(self, executor: object, exception: Exception) -> None:
        del executor, exception

    def record_after_invocation(
        self,
        executor: object,
        timing_seconds: float,
    ) -> bool:
        del executor, timing_seconds
        return False


class RecordingDebugEventSink(DebugEventSink):
    """In-memory sink for tests and local diagnostics."""

    sink_kind = "recording"

    def __init__(self) -> None:
        self.events: list[DebugEvent] = []

    def record(self, event: DebugEvent) -> None:
        self.events.append(event)


class InvocationStrategyDebugEventSink(DebugEventSink):
    """Debug event sink delegating invocation control to an invocation strategy."""

    def should_skip_invocation(self, cursor: DebugCursor) -> bool:
        return self.invocation_strategy.should_skip_invocation(cursor)

    def should_stop_after_invocation(self, event: DebugEvent) -> bool:
        return self.invocation_strategy.should_stop_after_invocation(event)


class ProgressDebugEventSink(InvocationStrategyDebugEventSink):
    """Debug sink that emits lightweight ProgressEvent records."""

    sink_kind = "progress"

    def __init__(
        self,
        *,
        debug_session_id: str,
        progress_context: ProgressExecutionContext,
        emit_progress: Callable[[ProgressEvent], None],
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
        invocation_strategy: DebugInvocationExecutionStrategy | None = None,
        pause_controller: DebugPausedWorkerController | None = None,
    ) -> None:
        if not debug_session_id:
            raise ValueError("debug_session_id cannot be empty.")
        self.debug_session_id = debug_session_id
        self.progress_context = progress_context
        self.emit_progress = emit_progress
        self.snapshot_store_ref = snapshot_store_ref
        self.snapshot_store_backend = snapshot_store_backend
        self.invocation_strategy = (
            invocation_strategy or NeverStopDebugInvocationExecutionStrategy()
        )
        self.pause_controller = pause_controller

    def record(self, event: DebugEvent) -> None:
        self.emit_progress(
            DebugProgressEventRequest(
                debug_session_id=self.debug_session_id,
                debug_event=event,
                progress_context=self.progress_context,
                snapshot_store_ref=self.snapshot_store_ref,
                snapshot_store_backend=self.snapshot_store_backend,
            ).to_progress_event()
        )
        if self.pause_controller is not None:
            self.pause_controller.wait_at_boundary(event)


class LocalSnapshotProgressDebugEventSink(
    InvocationStrategyDebugEventSink,
):
    """Debug sink that writes local snapshots and emits lightweight progress."""

    sink_kind = "local_snapshot_progress"

    def __init__(
        self,
        *,
        debug_session_id: str,
        progress_context: ProgressExecutionContext,
        emit_progress: Callable[[ProgressEvent], None],
        snapshot_store: DebugSnapshotStore,
        snapshot_store_ref: str,
        snapshot_store_backend: str | None = None,
        invocation_strategy: DebugInvocationExecutionStrategy | None = None,
        pause_controller: DebugPausedWorkerController | None = None,
    ) -> None:
        if snapshot_store.debug_session_id != debug_session_id:
            raise ValueError(
                "snapshot_store.debug_session_id must match debug_session_id."
            )
        self.debug_session_id = debug_session_id
        self.progress_context = progress_context
        self.emit_progress = emit_progress
        self.snapshot_store = snapshot_store
        self.snapshot_store_ref = snapshot_store_ref
        self.snapshot_store_backend = snapshot_store_backend
        self.invocation_strategy = (
            invocation_strategy or NeverStopDebugInvocationExecutionStrategy()
        )
        self.pause_controller = pause_controller

    def record(self, event: DebugEvent) -> None:
        snapshot_id = str(uuid4())
        self.snapshot_store.write_snapshot(event.to_snapshot(snapshot_id=snapshot_id))
        self.emit_progress(
            DebugProgressEventRequest(
                debug_session_id=self.debug_session_id,
                debug_event=event,
                progress_context=self.progress_context,
                snapshot_id=snapshot_id,
                snapshot_store_ref=self.snapshot_store_ref,
                snapshot_store_backend=self.snapshot_store_backend,
            ).to_progress_event()
        )
        if self.pause_controller is not None:
            self.pause_controller.wait_at_boundary(event)


NO_OP_DEBUG_EVENT_SINK = NoOpDebugEventSink()


def debug_event_sink_from_context(context: DebugExecutionContext) -> DebugEventSink:
    if not isinstance(context, DebugExecutionContext):
        raise TypeError(
            "Function runtime context must implement DebugExecutionContext."
        )
    sink = context.debug_event_sink
    if not isinstance(sink, DebugEventSink):
        raise TypeError(
            "ProcessingContext.debug_event_sink must be DebugEventSink, "
            f"got {type(sink).__name__}."
        )
    return sink
