"""Immutable progress types following OpenHCS patterns."""
from __future__ import annotations


import multiprocessing.queues
import queue
import os
import threading
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass, field, fields
from dataclasses import replace as dataclass_replace
from collections.abc import Mapping
from typing import Any, ClassVar, Self

from openhcs._registry import KeyedAutoRegistry
from formbridge.services.zmq_server_info import ExecutionServerInfo
from metaclass_registry import AutoRegisterMeta
from python_introspect import dataclass_from_mapping, project_dataclass, to_jsonable
from zmqruntime.messages import TaskProgress


def as_execution_server_info(value: object) -> ExecutionServerInfo | None:
    """Narrow a decoded ZMQ server info record to ``ExecutionServerInfo``."""
    return value if isinstance(value, ExecutionServerInfo) else None


# =============================================================================
# Progress vocabulary: channels, phases and statuses are class families
# =============================================================================


class ProgressStream(ABC, metaclass=AutoRegisterMeta):
    """A semantic progress stream; each stream is a subclass.

    ``name`` is the stream's spelling at the wire and UI boundary.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[ProgressStream]]] = {}

    name: ClassVar[str | None] = None

    @classmethod
    def handle_build_worker_children(cls) -> bool:
        """Dispatch behavior for _build_worker_children."""
        return False

    @classmethod
    def handle_has_compile_event(cls) -> bool:
        """Dispatch behavior for has_compile_event."""
        return False

    @classmethod
    def handle_is_execution(cls) -> bool:
        """Dispatch behavior for is_execution."""
        return False

    @classmethod
    def failed_status_label(cls, default_label: str) -> str:
        """Return the failure status label for a subject on this stream."""
        return default_label


class ExecutionProgressStream(ProgressStream):
    """A stream carrying the execution tree (as opposed to setup and compile)."""

    @classmethod
    def handle_is_execution(cls) -> bool:
        return True


class InitProgressStream(ProgressStream):
    name = "init"

    @classmethod
    def handle_build_worker_children(cls) -> bool:
        return True


class CompileProgressStream(ProgressStream):
    name = "compile"

    @classmethod
    def handle_has_compile_event(cls) -> bool:
        return True

    @classmethod
    def failed_status_label(cls, default_label: str) -> str:
        del default_label
        return "❌ Compile Failed"


class PipelineProgressStream(ExecutionProgressStream):
    name = "pipeline"


class StepProgressStream(ExecutionProgressStream):
    name = "step"


class TerminalProgressEvent:
    """Trait for phases and statuses that close an event lifecycle."""

    is_terminal: ClassVar[bool] = True


class FailureProgressEvent(TerminalProgressEvent):
    """Trait for terminal phases and statuses that represent failure."""

    is_failure: ClassVar[bool] = True


class SuccessTerminalProgressEvent(TerminalProgressEvent):
    """Trait for phases and statuses that represent successful completion."""

    is_success_terminal: ClassVar[bool] = True


class ProgressLifecycleOutcome(KeyedAutoRegistry):
    """Shared terminal/failure flags for progress statuses and phases."""

    __slots__ = ()
    is_terminal: ClassVar[bool] = False
    is_failure: ClassVar[bool] = False
    is_success_terminal: ClassVar[bool] = False


class ProgressStatus(ProgressLifecycleOutcome, registry_key="name"):
    """How the work an event reports on stands; each status is a subclass."""

    __registry__: ClassVar[dict[str, type[ProgressStatus]]] = {}


class PendingProgressStatus(ProgressStatus):
    name = "pending"


class StartedProgressStatus(ProgressStatus):
    name = "started"


class RunningProgressStatus(ProgressStatus):
    name = "running"


class SuccessProgressStatus(SuccessTerminalProgressEvent, ProgressStatus):
    name = "success"


class FailedProgressStatus(FailureProgressEvent, ProgressStatus):
    name = "failed"


class CancelledProgressStatus(FailureProgressEvent, ProgressStatus):
    name = "cancelled"


class ErrorProgressStatus(FailureProgressEvent, ProgressStatus):
    name = "error"


class QueuedProgressStatus(ProgressStatus):
    name = "queued"


class ProgressPhase(ProgressLifecycleOutcome, registry_key="name"):
    """Which lifecycle point an event reports; each phase is a subclass.

    A phase owns the stream it is carried on and whether it ends the
    lifecycle; ``name`` is its wire spelling.
    """

    __registry__: ClassVar[dict[str, type[ProgressPhase]]] = {}

    stream: ClassVar[type[ProgressStream]]

    @classmethod
    def is_execution(cls) -> bool:
        """Whether this phase belongs to the execution tree."""
        return cls.stream.handle_is_execution()

    @classmethod
    def ends_successfully_with(cls, status: type[ProgressStatus]) -> bool:
        """Whether an event in this phase with ``status`` completed successfully."""
        del status
        return cls.is_success_terminal

    @classmethod
    def handle_for_event_state_idle_from_events(cls) -> bool:
        """Dispatch behavior for for_event_state_idle_from_events."""
        return False


class StatusTerminatedProgressPhase:
    """Trait for phases whose terminal outcome is carried by the event status."""

    @classmethod
    def ends_successfully_with(cls, status: type[ProgressStatus]) -> bool:
        return status.is_success_terminal


class InitStreamProgressPhase:
    stream: ClassVar[type[ProgressStream]] = InitProgressStream


class CompileStreamProgressPhase:
    stream: ClassVar[type[ProgressStream]] = CompileProgressStream


class PipelineStreamProgressPhase:
    stream: ClassVar[type[ProgressStream]] = PipelineProgressStream


class StepStreamProgressPhase:
    stream: ClassVar[type[ProgressStream]] = StepProgressStream


class InitProgressPhase(InitStreamProgressPhase, ProgressPhase):
    name = "init"


class QueuedProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    name = "queued"

    @classmethod
    def handle_for_event_state_idle_from_events(cls) -> bool:
        return True


class RunningProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    name = "running"


class SuccessProgressPhase(
    SuccessTerminalProgressEvent, PipelineStreamProgressPhase, ProgressPhase
):
    name = "success"


class FailedProgressPhase(FailureProgressEvent, PipelineStreamProgressPhase, ProgressPhase):
    name = "failed"


class CancelledProgressPhase(
    FailureProgressEvent, PipelineStreamProgressPhase, ProgressPhase
):
    name = "cancelled"


class CompileProgressPhase(
    StatusTerminatedProgressPhase, CompileStreamProgressPhase, ProgressPhase
):
    name = "compile"


class AxisStartedProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    name = "axis_started"


class StepStartedProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    name = "step_started"


class StepCompletedProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    name = "step_completed"


class PatternGroupProgressPhase(StepStreamProgressPhase, ProgressPhase):
    name = "pattern_group"


class AxisCompletedProgressPhase(
    SuccessTerminalProgressEvent, PipelineStreamProgressPhase, ProgressPhase
):
    name = "axis_completed"


class ViewerSettlementProgressPhase(PipelineStreamProgressPhase, ProgressPhase):
    """Parent-observed progress while streamed viewer state is materialized."""

    name = "viewer_settlement"


class AxisErrorProgressPhase(
    FailureProgressEvent, PipelineStreamProgressPhase, ProgressPhase
):
    name = "axis_error"


# =============================================================================
# ProgressEvent: one declaration, encoded and decoded by its fields
# =============================================================================


@dataclass(frozen=True, kw_only=True)
class ProgressScopeFields:
    """Shared subject, axis, and step identifiers for progress identities and events."""

    subject_id: str
    axis_id: str
    step_name: str


@dataclass(frozen=True, kw_only=True)
class ProgressIdentity(ProgressScopeFields):
    """The fields that identify which work one progress event reports on."""

    execution_id: str


@dataclass(frozen=True, kw_only=True)
class ProgressEvent(ProgressScopeFields, TaskProgress):
    """One progress event.

    Extends zmqruntime's generic ``TaskProgress``: the wire mapping is exactly
    the declared fields, so encoding and decoding read this declaration.
    """

    phase: type[ProgressPhase]
    status: type[ProgressStatus]
    pid: int
    partition_values: list[str] | None = None
    worker_assignments: dict[str, list[str]] | None = None
    worker_slot: str | None = None
    owned_partition_values: list[str] | None = None
    message: str | None = None
    component: str | None = None
    pattern: str | None = None
    context: dict[str, Any] | None = None
    step_names: list[str] | None = None

    @property
    def identity(self) -> ProgressIdentity:
        return project_dataclass(ProgressIdentity, self)

    def with_worker_topology(
        self,
        *,
        worker_assignments: dict[str, list[str]],
        partition_values: list[str],
    ) -> ProgressEvent:
        """Return this event with execution topology attached."""
        return dataclass_replace(
            self,
            worker_assignments=worker_assignments,
            partition_values=partition_values,
        )

    @property
    def stream(self) -> type[ProgressStream]:
        return self.phase.stream

    def is_failure(self) -> bool:
        """Whether the phase or the status reports a failure."""
        return self.phase.is_failure or self.status.is_failure

    def is_success_terminal(self) -> bool:
        """Whether the event reports successful completion."""
        return self.phase.ends_successfully_with(self.status)

    def is_complete(self) -> bool:
        """Whether the event closes its lifecycle, by failure or success."""
        return self.is_failure() or self.is_success_terminal()

    def for_event_from_events(self, known_partition_values: dict[tuple[str, str], tuple[str, ...]], key, worker_assignments: dict[tuple[str, str], dict[str, tuple[str, ...]]], step_name_sequences: dict[tuple[str, str], tuple[str, ...]]) -> None:
        """Handle event presence for RuntimeExecutionTopology.from_events."""
        if self.partition_values is not None:
            known_partition_values[key] = tuple(self.partition_values)
        if self.worker_assignments is not None:
            worker_assignments[key] = {worker_slot: tuple(axis_ids) for worker_slot, axis_ids in self.worker_assignments.items()}
        if self.step_names is not None:
            step_name_sequences[key] = tuple(self.step_names)

    def validate_worker_slot_assignment(self, assignments) -> None:
        """Handle event presence for RuntimeExecutionTopology.from_events."""
        if self.worker_slot is None:
            return
        if self.worker_slot not in assignments:
            raise ValueError(f"Unknown worker slot '{self.worker_slot}' for subject '{self.subject_id}'")
        expected = sorted(assignments[self.worker_slot])
        actual = sorted(self.owned_partition_values or ())
        if actual != expected:
            raise ValueError(f"Worker claim mismatch for slot '{self.worker_slot}': expected={expected}, got={actual}")

    def require_no_worker_claim(self) -> None:
        """Verify an execution-level progress event carries no worker lane claim."""
        if self.worker_slot is not None or self.owned_partition_values is not None:
            raise ValueError(
                f"Execution-level progress cannot carry a worker claim: {self}"
            )

    def for_event_state_idle_from_events(self) -> bool:
        """Handle event presence for _OpenHCSProjectionAdapter.state_idle_from_events."""
        return self.worker_assignments is not None or self.phase.handle_for_event_state_idle_from_events()


class ProgressContextPayload(ABC, metaclass=AutoRegisterMeta):
    """One typed entry of ``ProgressEvent.context``, stored under its key.

    Members are dataclasses: the wire body is the declared fields, encoded by
    ``to_jsonable`` and decoded by ``dataclass_from_mapping``.
    """

    __registry_key__ = "context_key"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[ProgressContextPayload]]] = {}

    context_key: ClassVar[str | None] = None
    malformed_error: ClassVar[type[ValueError]] = ValueError

    def to_context(self) -> dict[str, Any]:
        return self.context_of(self)

    @classmethod
    def from_context(cls, context: Mapping[str, Any] | None) -> Self | None:
        """This payload out of an event context, if the context carries one."""

        if not context or cls.context_key not in context:
            return None
        body = context[cls.context_key]
        if not isinstance(body, Mapping):
            raise cls.malformed_error(f"{cls.context_key!r} must be a mapping.")
        try:
            return dataclass_from_mapping(cls, body)
        except (TypeError, ValueError) as error:
            raise cls.malformed_error(
                f"Malformed {cls.context_key!r} progress context: {error}"
            ) from error

    @staticmethod
    def context_of(*payloads: ProgressContextPayload | None) -> dict[str, Any] | None:
        """The event context carrying these payloads."""

        context = {
            payload.context_key: to_jsonable(payload)
            for payload in payloads
            if payload is not None
        }
        return context or None


class ProgressQueue(ABC):
    """Where one process puts the progress events it emits."""

    @abstractmethod
    def put(self, event: ProgressEvent) -> None:
        """Enqueue one progress event."""

        raise NotImplementedError


# Thread and process queues carry events as they are.
for _queue_type in (
    queue.Queue,
    queue.SimpleQueue,
    multiprocessing.queues.Queue,
    multiprocessing.queues.SimpleQueue,
):
    ProgressQueue.register(_queue_type)

_progress_queue: ProgressQueue | None = None


def set_progress_queue(progress_queue: ProgressQueue | None) -> None:
    """Install the queue this process emits progress events into."""

    global _progress_queue
    _progress_queue = progress_queue


def emit_event(event: ProgressEvent) -> None:
    """Put one event on the installed progress queue."""

    if _progress_queue is None:
        raise Exception(
            "Progress emission requires a queue installed with set_progress_queue()."
        )
    _progress_queue.put(event)


@dataclass(frozen=True, slots=True)
class ProgressExecutionContext:
    """The execution a progress event belongs to; builds and emits its events."""

    execution_id: str
    subject_id: str

    def event_fields(self) -> dict[str, object]:
        """The event fields this context fixes for every event it emits."""

        return {
            declared.name: getattr(self, declared.name)
            for declared in fields(ProgressExecutionContext)
        }

    def event(self, **event_fields: Any) -> ProgressEvent:
        return ProgressEvent(
            **self.event_fields(),
            timestamp=time.time(),
            pid=os.getpid(),
            **event_fields,
        )

    def emit(self, **event_fields: Any) -> None:
        emit_event(self.event(**event_fields))


@dataclass(kw_only=True)
class BackgroundProgressHeartbeat(ABC):
    """Background daemon heartbeat context manager for long synchronous phases."""

    interval_seconds: float
    _stop_event: threading.Event = field(init=False, repr=False)
    _thread: threading.Thread | None = field(init=False, default=None, repr=False)

    def __post_init__(self) -> None:
        self._stop_event = threading.Event()

    def _on_enter(self) -> None:
        """Optional hook invoked before the heartbeat thread starts."""

    @abstractmethod
    def _on_tick(self) -> None:
        """Emit one periodic heartbeat tick."""

    def __enter__(self) -> Self:
        self._on_enter()
        self._thread = threading.Thread(target=self._run, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type, exc_value, traceback) -> None:
        self._stop_event.set()
        if self._thread is not None:
            self._thread.join(timeout=self.interval_seconds + 1.0)

    def _run(self) -> None:
        while not self._stop_event.wait(self.interval_seconds):
            self._on_tick()
