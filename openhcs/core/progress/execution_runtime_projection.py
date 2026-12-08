from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from zmqruntime.messages import QueuedExecutionInfo, RunningExecutionInfo
from zmqruntime.progress import (
    GenericExecutionProjection,
    ProgressProjectionAdapterABC,
    build_execution_projection,
)

from openhcs.core.progress.projection import (
    CompiledSubjectRuntimeState,
    CompilingSubjectRuntimeState,
    CompleteSubjectRuntimeState,
    ExecutingSubjectRuntimeState,
    FailedSubjectRuntimeState,
    IdleSubjectRuntimeState,
    QueuedSubjectRuntimeState,
    SubjectRuntimeIdentity,
    SubjectRuntimeProjection,
    SubjectRuntimeState,
)
from openhcs.core.progress.types import (
    CompileProgressStream,
    PipelineProgressStream,
    ProgressEvent,
)


@dataclass
class ExecutionRuntimeProjection:
    subjects: List[SubjectRuntimeProjection] = field(default_factory=list)
    by_identity: Dict[SubjectRuntimeIdentity, SubjectRuntimeProjection] = field(
        default_factory=dict
    )
    by_subject_latest: Dict[str, SubjectRuntimeProjection] = field(default_factory=dict)
    state_counts: Dict[type[SubjectRuntimeState], int] = field(default_factory=dict)
    overall_percent: float = 0.0

    @classmethod
    def from_generic_projection(
        cls,
        generic_projection: GenericExecutionProjection[type[SubjectRuntimeState]],
        events_by_identity: (
            Mapping[SubjectRuntimeIdentity, Sequence[ProgressEvent]] | None
        ) = None,
    ) -> ExecutionRuntimeProjection:
        projection = cls()

        for generic_subject in generic_projection.subjects:
            identity = SubjectRuntimeIdentity.from_generic_subject(generic_subject)
            projection.add_subject(
                SubjectRuntimeProjection.from_generic_subject(
                    generic_subject,
                    state_stream=generic_subject.state.state_stream_from_events(
                        ()
                        if events_by_identity is None
                        else events_by_identity.get(identity, ())
                    ),
                )
            )

        for generic_subject in generic_projection.by_subject_latest.values():
            projection.mark_latest(
                SubjectRuntimeIdentity.from_generic_subject(generic_subject)
            )

        projection.recalculate_summary()

        return projection

    def count_for_state(self, state: type[SubjectRuntimeState]) -> int:
        return self.state_counts.get(state, 0)

    def count_status_labels(self) -> Tuple[str, ...]:
        labels: List[str] = []
        for declaration in SubjectRuntimeState.counted_declarations():
            label = declaration.count_status_label(
                self.count_for_state(declaration)
            )
            if label:
                labels.append(label)
        return tuple(labels)

    @property
    def has_active_work(self) -> bool:
        """Whether any latest subject projection represents live work."""

        return any(subject.state.is_active for subject in self.by_subject_latest.values())

    def add_subject(self, subject_projection: SubjectRuntimeProjection) -> None:
        self.subjects.append(subject_projection)
        self.by_identity[subject_projection.identity] = subject_projection

    def upsert_subject(self, subject_projection: SubjectRuntimeProjection) -> None:
        existing = self.by_identity.get(subject_projection.identity)
        if existing is None:
            self.add_subject(subject_projection)
            return
        self.subjects[self.subjects.index(existing)] = subject_projection
        self.by_identity[subject_projection.identity] = subject_projection

    def mark_latest(self, identity: SubjectRuntimeIdentity) -> None:
        self.by_subject_latest[identity.subject_id] = self.by_identity[identity]

    def get_subject(
        self, subject_id: str, execution_id: Optional[str] = None
    ) -> Optional[SubjectRuntimeProjection]:
        if execution_id is not None:
            return self.by_identity.get(SubjectRuntimeIdentity(execution_id, subject_id))
        return self.by_subject_latest.get(subject_id)

    def reconcile_server_executions(
        self,
        *,
        running_executions: Sequence[RunningExecutionInfo],
        queued_executions: Sequence[QueuedExecutionInfo],
    ) -> None:
        """Project the authoritative live server queue over retained event history."""

        running_identities = {
            SubjectRuntimeIdentity(entry.execution_id, entry.subject_id)
            for entry in running_executions
        }
        for entry in queued_executions:
            identity = SubjectRuntimeIdentity(entry.execution_id, entry.subject_id)
            if identity in running_identities:
                continue
            current = self.by_identity.get(identity)
            if current is None or current.state.accepts_server_lifecycle_state(
                QueuedSubjectRuntimeState
            ):
                self.upsert_subject(
                    SubjectRuntimeProjection(
                        execution_id=identity.execution_id,
                        subject_id=identity.subject_id,
                        state=QueuedSubjectRuntimeState,
                        percent=0.0,
                        axis_progress=(),
                        latest_timestamp=(
                            0.0 if current is None else current.latest_timestamp
                        ),
                        queue_position=entry.queue_position,
                    )
                )
            self.mark_latest(identity)

        for entry in running_executions:
            identity = SubjectRuntimeIdentity(entry.execution_id, entry.subject_id)
            current = self.by_identity.get(identity)
            server_state = (
                CompilingSubjectRuntimeState
                if entry.compile_only
                else ExecutingSubjectRuntimeState
            )
            if current is None or current.state.accepts_server_lifecycle_state(
                server_state
            ):
                self.upsert_subject(
                    SubjectRuntimeProjection(
                        execution_id=identity.execution_id,
                        subject_id=identity.subject_id,
                        state=server_state,
                        percent=0.0 if current is None else current.percent,
                        axis_progress=(
                            () if current is None else current.axis_progress
                        ),
                        latest_timestamp=max(
                            entry.start_time,
                            0.0 if current is None else current.latest_timestamp,
                        ),
                    )
                )
            self.mark_latest(identity)

        self.recalculate_summary()

    def recalculate_summary(self) -> None:
        self.state_counts = {
            declaration: 0
            for declaration in SubjectRuntimeState.__registry__.values()
        }
        for subject in self.by_subject_latest.values():
            self.state_counts[subject.state] += 1
        self.overall_percent = (
            sum(subject.percent for subject in self.by_subject_latest.values())
            / len(self.by_subject_latest)
            if self.by_subject_latest
            else 0.0
        )


class _OpenHCSProjectionAdapter(
    ProgressProjectionAdapterABC[ProgressEvent, SubjectRuntimeState]
):
    compile_channel = CompileProgressStream.name
    pipeline_channel = PipelineProgressStream.name

    def subject_id(self, event: ProgressEvent) -> str:
        return event.subject_id

    def axis_id(self, event: ProgressEvent) -> str:
        return event.axis_id

    def step_name(self, event: ProgressEvent) -> str:
        return event.step_name

    def percent(self, event: ProgressEvent) -> float:
        return event.percent

    def timestamp(self, event: ProgressEvent) -> float:
        return event.timestamp

    def channel(self, event: ProgressEvent) -> str:
        return event.stream.name

    def known_axes(self, events: Iterable[ProgressEvent]) -> List[str]:
        axes: set[str] = set()
        for event in events:
            if event.partition_values:
                axes.update(event.partition_values)
        return sorted(axes)

    def is_failure_event(self, event: ProgressEvent) -> bool:
        return event.is_failure()

    def is_success_terminal_event(self, event: ProgressEvent) -> bool:
        return event.is_success_terminal()

    def state_idle(self) -> type[SubjectRuntimeState]:
        return IdleSubjectRuntimeState

    def state_idle_from_events(
        self,
        events: Sequence[ProgressEvent],
    ) -> type[SubjectRuntimeState]:
        if any(
            event.for_event_state_idle_from_events()
            for event in events
        ):
            return QueuedSubjectRuntimeState
        return self.state_idle()

    def state_compiling(self) -> type[SubjectRuntimeState]:
        return CompilingSubjectRuntimeState

    def state_compiled(self) -> type[SubjectRuntimeState]:
        return CompiledSubjectRuntimeState

    def state_executing(self) -> type[SubjectRuntimeState]:
        return ExecutingSubjectRuntimeState

    def state_complete(self) -> type[SubjectRuntimeState]:
        return CompleteSubjectRuntimeState

    def state_failed(self) -> type[SubjectRuntimeState]:
        return FailedSubjectRuntimeState


_PROJECTION_ADAPTER = _OpenHCSProjectionAdapter()


def build_execution_runtime_projection(
    events_by_execution: Mapping[str, List[ProgressEvent]],
    *,
    running_executions: Sequence[RunningExecutionInfo] = (),
    queued_executions: Sequence[QueuedExecutionInfo] = (),
) -> ExecutionRuntimeProjection:
    events_by_identity: Dict[SubjectRuntimeIdentity, List[ProgressEvent]] = {}
    for execution_id, events in events_by_execution.items():
        for event in events:
            events_by_identity.setdefault(
                SubjectRuntimeIdentity(execution_id, event.subject_id),
                [],
            ).append(event)

    generic_projection = build_execution_projection(
        events_by_execution,
        adapter=_PROJECTION_ADAPTER,
    )
    projection = ExecutionRuntimeProjection.from_generic_projection(
        generic_projection,
        events_by_identity=events_by_identity,
    )
    projection.reconcile_server_executions(
        running_executions=running_executions,
        queued_executions=queued_executions,
    )
    return projection
