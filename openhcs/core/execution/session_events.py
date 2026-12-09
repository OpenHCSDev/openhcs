"""Session events: what changed, pushed to every subscribed client.

Each kind of change is one frozen dataclass under :class:`SessionEvent`. A
client either subscribes (the Qt GUI marshals each event to its thread) or
blocks on :meth:`SessionEventLog.after` for the events past a sequence number
(headless MCP), so no client polls session state on a timer.
"""
from __future__ import annotations


import threading
from abc import ABC
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, ClassVar

from openhcs.core.execution.execution_state import ExecutionCompletionPayload
from openhcs.core.execution.manager_execution_state import ManagerExecutionState
from openhcs.core.execution.orchestrator_states import OrchestratorState


@dataclass(frozen=True)
class SessionEvent(ABC):
    """One change to session state. ``kind`` is the class name."""

    kind: ClassVar[str | None] = None

    def __init_subclass__(cls, **kwargs: Any) -> None:
        super().__init_subclass__(**kwargs)
        cls.kind = cls.__name__

    @property
    def scope_id(self) -> str:
        """Dataset scope the event concerns ("" for session-wide events)."""

        return ""

    @property
    def message(self) -> str:
        """One line describing the change for clients without a renderer."""

        return self.kind or ""

    def deliver(self, observer: SessionEventObserver) -> None:
        """Deliver this event to the observer hook that handles it."""
        del observer


class SessionEventObserver:
    """Nominal observer interface receiving SessionEvent deliveries without external dispatch."""

    def on_session_event(self, event: SessionEvent) -> None:
        event.deliver(self)

    def on_status_reported(self, event: StatusReported) -> None:
        del event

    def on_error_reported(self, event: ErrorReported) -> None:
        del event

    def on_datasets_changed(self, event: DatasetsChanged) -> None:
        del event

    def on_availability_changed(self, event: AvailabilityChanged) -> None:
        del event

    def on_selection_changed(self, event: SelectionChanged) -> None:
        del event

    def on_dataset_state_changed(self, event: DatasetStateChanged) -> None:
        del event

    def on_dataset_config_changed(self, event: DatasetConfigChanged) -> None:
        del event

    def on_compiled_state_changed(self, event: CompiledStateChanged) -> None:
        del event

    def on_pipeline_mutated(self, event: PipelineMutationEvent) -> None:
        del event

    def on_pipeline_changed(self, event: PipelineChanged) -> None:
        self.on_pipeline_mutated(event)

    def on_pipeline_imported(self, event: PipelineImported) -> None:
        self.on_pipeline_mutated(event)

    def on_global_config_changed(self, event: GlobalConfigChanged) -> None:
        del event

    def on_execution_state_changed(self, event: ExecutionStateChanged) -> None:
        del event

    def on_dataset_failure(self, event: DatasetFailureEvent) -> None:
        del event

    def on_progress_changed(self, event: ProgressEvent) -> None:
        del event

    def on_logs_cleared(self, event: LogsCleared) -> None:
        del event

    def on_runtime_projection_changed(self, event: RuntimeProjectionChanged) -> None:
        del event

    def on_server_connection_changed(self, event: ServerConnectionChanged) -> None:
        del event

    def on_server_compatibility_observed(
        self, event: ServerCompatibilityObserved
    ) -> None:
        del event

    def on_debug_snapshot_available(self, event: DebugSnapshotAvailable) -> None:
        del event

    def on_live_measurement_available(self, event: LiveMeasurementAvailable) -> None:
        del event

    def on_runtime_artifact_available(self, event: RuntimeArtifactAvailable) -> None:
        del event


@dataclass(frozen=True, slots=True)
class DatasetScopedEvent(SessionEvent):
    """An event about one dataset scope."""

    dataset_scope_id: str

    @property
    def scope_id(self) -> str:
        return self.dataset_scope_id


@dataclass(frozen=True, slots=True)
class ReportedSessionEvent(SessionEvent):
    """A session event carrying one human-readable text message."""

    text: str

    @property
    def message(self) -> str:
        return self.text


@dataclass(frozen=True, slots=True)
class StatusReported(ReportedSessionEvent):
    """A status update reported to subscribed clients."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_status_reported(self)


@dataclass(frozen=True, slots=True)
class ErrorReported(ReportedSessionEvent):
    """An error message reported to subscribed clients."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_error_reported(self)


@dataclass(frozen=True, slots=True)
class DatasetsChanged(SessionEvent):
    """Dataset rows (membership, order or per-row status) changed."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_datasets_changed(self)


@dataclass(frozen=True, slots=True)
class AvailabilityChanged(SessionEvent):
    """Which operations are available may have changed."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_availability_changed(self)


@dataclass(frozen=True, slots=True)
class SelectionChanged(SessionEvent):
    selected_scope_ids: tuple[str, ...]
    current_scope_id: str

    @property
    def scope_id(self) -> str:
        return self.current_scope_id

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_selection_changed(self)


@dataclass(frozen=True, slots=True)
class DatasetStateChanged(DatasetScopedEvent):
    state: type[OrchestratorState]

    @property
    def message(self) -> str:
        return f"{self.dataset_scope_id}: {self.state.name}"

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_dataset_state_changed(self)


@dataclass(frozen=True, slots=True)
class DatasetConfigChanged(DatasetScopedEvent):
    effective_config: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_dataset_config_changed(self)


@dataclass(frozen=True, slots=True)
class CompiledStateChanged(DatasetScopedEvent):
    compiled: object | None

    @property
    def message(self) -> str:
        state = "compiled" if self.compiled is not None else "not compiled"
        return f"{self.dataset_scope_id}: {state}"

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_compiled_state_changed(self)


@dataclass(frozen=True, slots=True)
class PipelineMutationEvent(DatasetScopedEvent):
    """A dataset pipeline changed or was imported."""


@dataclass(frozen=True, slots=True)
class PipelineChanged(PipelineMutationEvent):
    """The dataset's pipeline steps changed."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_pipeline_changed(self)


@dataclass(frozen=True, slots=True)
class PipelineImported(PipelineMutationEvent):
    """A pipeline was imported into the dataset from a source workspace."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_pipeline_imported(self)


@dataclass(frozen=True, slots=True)
class GlobalConfigChanged(SessionEvent):
    config: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_global_config_changed(self)


@dataclass(frozen=True, slots=True)
class ExecutionStateChanged(SessionEvent):
    state: ManagerExecutionState

    @property
    def message(self) -> str:
        return self.state.value

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_execution_state_changed(self)


@dataclass(frozen=True, slots=True)
class DatasetRunning(DatasetScopedEvent):
    @property
    def message(self) -> str:
        return f"Running {self.dataset_scope_id}"


@dataclass(frozen=True, slots=True)
class DatasetExecutionFinished(DatasetScopedEvent):
    completion: ExecutionCompletionPayload

    @property
    def message(self) -> str:
        return f"{self.dataset_scope_id}: {self.completion.status.name}"


@dataclass(frozen=True, slots=True)
class BatchFinished(SessionEvent):
    completed_count: int
    failed_count: int

    @property
    def message(self) -> str:
        return (
            f"All done: {self.completed_count} completed, "
            f"{self.failed_count} failed"
        )


@dataclass(frozen=True, slots=True)
class RunTimedOut(SessionEvent):
    """A run outlived its wait timeout; the session force-stopped the batch."""

    scope_ids: tuple[str, ...]
    wait_timeout_ms: int

    @property
    def message(self) -> str:
        return (
            f"Run of {len(self.scope_ids)} dataset(s) exceeded "
            f"{self.wait_timeout_ms} ms; stopping."
        )


@dataclass(frozen=True, slots=True)
class DatasetFailureEvent(DatasetScopedEvent):
    """Dataset-scoped initialization or compilation failure."""

    dataset_name: str
    error: str

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_dataset_failure(self)


@dataclass(frozen=True, slots=True)
class InitializationFailed(DatasetFailureEvent):
    @property
    def message(self) -> str:
        return f"Failed to initialize {self.dataset_name}: {self.error}"


@dataclass(frozen=True, slots=True)
class CompilationFailed(DatasetFailureEvent):
    @property
    def message(self) -> str:
        return f"Compilation failed for {self.dataset_name}: {self.error}"


@dataclass(frozen=True, slots=True)
class ProgressEvent(SessionEvent):
    """Progress lifecycle event driving status/progress bar updates."""

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_progress_changed(self)


@dataclass(frozen=True, slots=True)
class ProgressStarted(ProgressEvent):
    total: int


@dataclass(frozen=True, slots=True)
class ProgressAdvanced(ProgressEvent):
    done: int


@dataclass(frozen=True, slots=True)
class ProgressFinished(ProgressEvent):
    pass


@dataclass(frozen=True, slots=True)
class LogsCleared(SessionEvent):
    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_logs_cleared(self)


@dataclass(frozen=True, slots=True)
class RuntimeProjectionChanged(SessionEvent):
    projection: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_runtime_projection_changed(self)


@dataclass(frozen=True, slots=True)
class ServerConnectionChanged(SessionEvent):
    status: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_server_connection_changed(self)


@dataclass(frozen=True, slots=True)
class ServerCompatibilityObserved(SessionEvent):
    compatibility: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_server_compatibility_observed(self)


@dataclass(frozen=True, slots=True)
class DebugSnapshotAvailable(SessionEvent):
    notification: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_debug_snapshot_available(self)


@dataclass(frozen=True, slots=True)
class LiveMeasurementAvailable(SessionEvent):
    notification: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_live_measurement_available(self)


@dataclass(frozen=True, slots=True)
class RuntimeArtifactAvailable(SessionEvent):
    notification: object

    def deliver(self, observer: SessionEventObserver) -> None:
        observer.on_runtime_artifact_available(self)


@dataclass(frozen=True, slots=True)
class PresentationRequested(SessionEvent):
    """A renderer operation asked the attached renderer to present something."""

    operation: type
    request: object


@dataclass(frozen=True, slots=True)
class SessionEventRecord:
    """One published event and its position in the session's event order."""

    sequence: int
    event: SessionEvent


SessionEventListener = Callable[[SessionEventRecord], None]


class SessionEventLog:
    """Ordered, bounded record of published events plus live subscribers."""

    def __init__(self, *, retained: int = 2048) -> None:
        self._records: deque[SessionEventRecord] = deque(maxlen=retained)
        self._next_sequence = 1
        self._condition = threading.Condition()
        self._listeners: list[SessionEventListener] = []

    @property
    def last_sequence(self) -> int:
        with self._condition:
            return self._next_sequence - 1

    def publish(self, event: SessionEvent) -> SessionEventRecord:
        with self._condition:
            record = SessionEventRecord(self._next_sequence, event)
            self._next_sequence += 1
            self._records.append(record)
            listeners = tuple(self._listeners)
            self._condition.notify_all()
        for listener in listeners:
            listener(record)
        return record

    def subscribe(self, listener: SessionEventListener) -> Callable[[], None]:
        with self._condition:
            self._listeners.append(listener)

        def unsubscribe() -> None:
            with self._condition:
                if listener in self._listeners:
                    self._listeners.remove(listener)

        return unsubscribe

    def after(
        self,
        sequence: int,
        *,
        timeout_seconds: float = 0.0,
    ) -> tuple[SessionEventRecord, ...]:
        """Records past ``sequence``, waiting up to the timeout for the first."""

        with self._condition:
            self._condition.wait_for(
                lambda: self._next_sequence - 1 > sequence,
                timeout=timeout_seconds,
            )
            return tuple(record for record in self._records if record.sequence > sequence)
