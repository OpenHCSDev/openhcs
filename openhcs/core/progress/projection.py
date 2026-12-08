"""OpenHCS runtime projection built on generic zmqruntime projection primitives."""

from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from typing import ClassVar, Iterable, Tuple

from metaclass_registry import AutoRegisterMeta
from zmqruntime.progress import (
    GenericAxisProjection,
    GenericSubjectProjection,
)

from openhcs.core.progress.types import (
    CompileProgressStream,
    PipelineProgressStream,
    ProgressStream,
    ProgressEvent,
)


class SubjectRuntimeState(ABC, metaclass=AutoRegisterMeta):
    """Where one subject's execution stands; each state is a subclass.

    ``state_name`` is the state's spelling at the UI and wire boundary.
    """

    __registry_key__ = "state_name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[SubjectRuntimeState]]] = {}

    state_name: ClassVar[str | None] = None
    is_terminal: ClassVar[bool] = False
    is_active: ClassVar[bool] = False
    default_stream: ClassVar[type[ProgressStream] | None] = None
    status_label: ClassVar[str] = ""
    count_label: ClassVar[str] = ""
    count_sort_order: ClassVar[int] = 0

    @classmethod
    def state_stream_from_events(
        cls,
        events: Iterable[ProgressEvent],
    ) -> type[ProgressStream] | None:
        del events
        return cls.default_stream

    @classmethod
    def percent_from_generic_projection(
        cls,
        *,
        generic_percent: float,
        axis_progress: Tuple[AxisRuntimeProjection, ...],
    ) -> float:
        del axis_progress
        return generic_percent

    @classmethod
    def status_label_for_subject(cls, subject: SubjectRuntimeProjection) -> str:
        del subject
        return cls.status_label

    @classmethod
    def formatted_status_for_subject(cls, subject: SubjectRuntimeProjection) -> str:
        label = cls.status_label_for_subject(subject)
        if not label:
            return ""
        return f"{label} {subject.percent:.1f}%"

    @classmethod
    def counted_declarations(
        cls,
    ) -> Tuple[type[SubjectRuntimeState], ...]:
        return tuple(
            sorted(
                (
                    declaration
                    for declaration in cls.__registry__.values()
                    if declaration.count_label
                ),
                key=lambda declaration: declaration.count_sort_order,
            )
        )

    @classmethod
    def count_status_label(cls, count: int) -> str:
        if count <= 0 or not cls.count_label:
            return ""
        return cls.count_label.format(count=count)

    @classmethod
    def accepts_server_lifecycle_state(cls, state: type[SubjectRuntimeState]) -> bool:
        """Return whether a live server snapshot may advance this state."""

        return False

    @classmethod
    def all_leaves_queued(cls, children) -> bool:
        """Whether every leaf in a subtree rooted at this state is queued."""
        if not children:
            return False
        return all(
            child.runtime_state.all_leaves_queued(child.children)
            for child in children
        )


class QueuedOrLaterServerState:
    """Server lifecycle phase at or beyond queued."""


class CompilingOrLaterServerState(QueuedOrLaterServerState):
    """Server lifecycle phase at or beyond compiling."""


class ExecutingOrLaterServerState(CompilingOrLaterServerState):
    """Server lifecycle phase at or beyond executing."""


class AcceptsServerLifecyclePhaseMixin:
    """Mixin for runtime states that advance from server snapshots at or beyond a phase."""

    accepted_server_lifecycle_phase: ClassVar[type[QueuedOrLaterServerState]]

    @classmethod
    def accepts_server_lifecycle_state(cls, state: type[SubjectRuntimeState]) -> bool:
        return issubclass(state, cls.accepted_server_lifecycle_phase)


class TerminalSubjectRuntimeState:
    """Trait for subject runtime states that close the current execution."""

    is_terminal: ClassVar[bool] = True


class IdleSubjectRuntimeState(AcceptsServerLifecyclePhaseMixin, SubjectRuntimeState):
    state_name = "idle"
    accepted_server_lifecycle_phase = QueuedOrLaterServerState


class QueuedSubjectRuntimeState(
    QueuedOrLaterServerState, AcceptsServerLifecyclePhaseMixin, SubjectRuntimeState
):
    state_name = "queued"
    status_label = "⏳ Queued"
    count_label = "⏳ {count} queued"
    count_sort_order = 5
    is_active = True
    accepted_server_lifecycle_phase = QueuedOrLaterServerState

    @classmethod
    def formatted_status_for_subject(cls, subject: SubjectRuntimeProjection) -> str:
        status = super().formatted_status_for_subject(subject)
        return subject.for_subject_formatted_status_for_subject(status)

    @classmethod
    def all_leaves_queued(cls, children) -> bool:
        if not children:
            return True
        return super().all_leaves_queued(children)


class CompilingSubjectRuntimeState(
    CompilingOrLaterServerState, AcceptsServerLifecyclePhaseMixin, SubjectRuntimeState
):
    state_name = "compiling"
    default_stream = CompileProgressStream
    status_label = "⏳ Compiling"
    count_label = "⏳ {count} compiling"
    count_sort_order = 10
    is_active = True
    accepted_server_lifecycle_phase = CompilingOrLaterServerState


class CompiledSubjectRuntimeState(AcceptsServerLifecyclePhaseMixin, SubjectRuntimeState):
    state_name = "compiled"
    default_stream = CompileProgressStream
    status_label = "✅ Compiled"
    count_label = "✓ {count} compiled"
    count_sort_order = 30
    accepted_server_lifecycle_phase = ExecutingOrLaterServerState


class ExecutingSubjectRuntimeState(
    ExecutingOrLaterServerState, AcceptsServerLifecyclePhaseMixin, SubjectRuntimeState
):
    state_name = "executing"
    default_stream = PipelineProgressStream
    status_label = "⚙️ Executing"
    count_label = "⚙️ {count} executing"
    count_sort_order = 20
    is_active = True
    accepted_server_lifecycle_phase = ExecutingOrLaterServerState


class CompleteSubjectRuntimeState(
    TerminalSubjectRuntimeState, SubjectRuntimeState
):
    state_name = "complete"
    default_stream = PipelineProgressStream
    status_label = "✅ Complete"
    count_label = "✅ {count} complete"
    count_sort_order = 40


class FailedSubjectRuntimeState(
    TerminalSubjectRuntimeState, SubjectRuntimeState
):
    state_name = "failed"
    status_label = "❌ Failed"
    count_label = "❌ {count} failed"
    count_sort_order = 50

    @classmethod
    def state_stream_from_events(
        cls,
        events: Iterable[ProgressEvent],
    ) -> type[ProgressStream] | None:
        latest_failure_event = max(
            (event for event in events if event.is_failure()),
            key=lambda event: event.timestamp,
            default=None,
        )
        if latest_failure_event is None:
            return cls.default_stream
        return latest_failure_event.stream

    @classmethod
    def percent_from_generic_projection(
        cls,
        *,
        generic_percent: float,
        axis_progress: Tuple[AxisRuntimeProjection, ...],
    ) -> float:
        if generic_percent > 0.0 or not axis_progress:
            return generic_percent
        return sum(axis.percent for axis in axis_progress) / len(axis_progress)

    @classmethod
    def status_label_for_subject(cls, subject: SubjectRuntimeProjection) -> str:
        return subject.state_stream.failed_status_label(cls.status_label)


@dataclass(frozen=True)
class AxisRuntimeProjection:
    axis_id: str
    percent: float
    step_name: str
    is_complete: bool
    is_failed: bool

    @classmethod
    def from_generic_axis(
        cls,
        generic_axis: GenericAxisProjection,
    ) -> AxisRuntimeProjection:
        return cls(
            axis_id=generic_axis.axis_id,
            percent=generic_axis.percent,
            step_name=generic_axis.step_name,
            is_complete=generic_axis.is_complete,
            is_failed=generic_axis.is_failed,
        )


@dataclass(frozen=True)
class SubjectRuntimeIdentity:
    execution_id: str
    subject_id: str

    @classmethod
    def from_generic_subject(
        cls,
        generic_subject: GenericSubjectProjection[type[SubjectRuntimeState]],
    ) -> SubjectRuntimeIdentity:
        return cls(
            execution_id=generic_subject.execution_id,
            subject_id=generic_subject.subject_id,
        )


@dataclass(frozen=True)
class SubjectRuntimeProjection(SubjectRuntimeIdentity):
    state: type[SubjectRuntimeState]
    percent: float
    axis_progress: Tuple[AxisRuntimeProjection, ...]
    latest_timestamp: float
    state_stream: type[ProgressStream] | None = None
    queue_position: int | None = None

    @classmethod
    def from_generic_subject(
        cls,
        generic_subject: GenericSubjectProjection[type[SubjectRuntimeState]],
        *,
        state_stream: type[ProgressStream] | None = None,
    ) -> SubjectRuntimeProjection:
        axis_progress = tuple(
            AxisRuntimeProjection.from_generic_axis(axis)
            for axis in generic_subject.axis_progress
        )
        return cls(
            execution_id=generic_subject.execution_id,
            subject_id=generic_subject.subject_id,
            state=generic_subject.state,
            percent=generic_subject.state.percent_from_generic_projection(
                generic_percent=generic_subject.percent,
                axis_progress=axis_progress,
            ),
            axis_progress=axis_progress,
            latest_timestamp=generic_subject.latest_timestamp,
            state_stream=state_stream,
        )

    @property
    def identity(self) -> SubjectRuntimeIdentity:
        return SubjectRuntimeIdentity(self.execution_id, self.subject_id)

    @property
    def active_axes(self) -> Tuple[AxisRuntimeProjection, ...]:
        return tuple(
            axis
            for axis in self.axis_progress
            if not axis.is_complete and not axis.is_failed
        )

    @property
    def is_terminal(self) -> bool:
        return self.state.is_terminal

    @property
    def status_label(self) -> str:
        return self.state.status_label_for_subject(self)

    @property
    def formatted_status(self) -> str:
        return self.state.formatted_status_for_subject(self)

    def with_queue_position_suffix(self, text: str) -> str:
        """Append the queue position suffix when this subject is queued."""
        if (queue_position := self.queue_position) is not None:
            return f"{text} (q#{queue_position})"
        return text

    def queued_percent_info(self, percent: float, fallback: str) -> str:
        """Return percent text with queue suffix when this subject is queued."""
        if (queue_position := self.queue_position) is not None:
            return f"{percent:.1f}% (q#{queue_position})"
        return fallback

    def for_subject_formatted_status_for_subject(self, status) -> str:
        """Handle subject presence for QueuedSubjectRuntimeState.formatted_status_for_subject."""
        return self.with_queue_position_suffix(status)
