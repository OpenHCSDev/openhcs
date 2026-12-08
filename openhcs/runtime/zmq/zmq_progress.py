"""ZMQ progress event construction for execution-server phases."""

from __future__ import annotations

import threading
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Self

from openhcs.core.progress.types import ProgressEvent, ProgressExecutionContext, ProgressQueue
from openhcs.core.progress.types import (
    BackgroundProgressHeartbeat,
    CompileProgressPhase,
    FailedProgressStatus,
    InitProgressPhase,
    RunningProgressStatus,
    StartedProgressStatus,
    SuccessProgressStatus,
)


@dataclass(frozen=True, slots=True)
class ZMQCompilerProgressQueue(ProgressQueue):
    """Compiler progress, reported as the subject of the ZMQ request."""

    enqueue: Callable[[ProgressEvent], None]
    subject_id: str

    def put(self, event: ProgressEvent) -> None:
        self.enqueue(replace(event, subject_id=self.subject_id))


@dataclass(frozen=True, slots=True)
class ZMQProgressEmitter(ProgressExecutionContext):
    """Semantic progress-event emitter for one ZMQ execution."""

    enqueue: Callable[[ProgressEvent], None]

    def emit(self, **event_fields) -> None:
        self.enqueue(self.event(**event_fields))

    def compile_started(self, step_count: int) -> None:
        self.emit(
            axis_id="",
            step_name="pipeline",
            total=step_count,
            phase=CompileProgressPhase,
            status=StartedProgressStatus,
            completed=0,
            percent=0.0,
        )

    def compile_heartbeat(self, step_count: int) -> None:
        self.emit(
            axis_id="",
            step_name="pipeline",
            total=step_count,
            phase=CompileProgressPhase,
            status=RunningProgressStatus,
            completed=0,
            percent=0.0,
        )

    def planned_init_started(
        self,
        *,
        partition_values: list[str],
        step_names: list[str],
    ) -> None:
        self.emit(
            axis_id="",
            step_name="",
            phase=InitProgressPhase,
            status=StartedProgressStatus,
            percent=0.0,
            completed=0,
            total=1,
            partition_values=sorted(partition_values),
            step_names=step_names,
        )

    def artifact_init_started(
        self,
        *,
        compiled_axis_ids: list[str],
        worker_assignments: dict[str, list[str]],
        step_names: list[str],
    ) -> None:
        self.emit(
            axis_id="",
            step_name="",
            phase=InitProgressPhase,
            status=StartedProgressStatus,
            percent=0.0,
            completed=0,
            total=1,
            partition_values=compiled_axis_ids,
            worker_assignments=worker_assignments,
            step_names=step_names,
        )

    def compiled_init_started(
        self,
        *,
        compiled_axis_ids: list[str],
        worker_assignments: dict[str, list[str]],
    ) -> None:
        self.emit(
            axis_id="",
            step_name="",
            phase=InitProgressPhase,
            status=StartedProgressStatus,
            percent=0.0,
            completed=0,
            total=1,
            partition_values=compiled_axis_ids,
            worker_assignments=worker_assignments,
        )

    def compile_succeeded(
        self,
        *,
        step_count: int,
        compiled_axis_ids: list[str],
        worker_assignments: dict[str, list[str]],
    ) -> None:
        self.emit(
            axis_id="",
            step_name="pipeline",
            total=step_count,
            phase=CompileProgressPhase,
            status=SuccessProgressStatus,
            completed=1,
            percent=100.0,
            partition_values=compiled_axis_ids,
            worker_assignments=worker_assignments,
        )

    def axis_compile_succeeded(self, axis_id: str) -> None:
        self.emit(
            axis_id=axis_id,
            step_name="compilation",
            phase=CompileProgressPhase,
            status=SuccessProgressStatus,
            completed=1,
            total=1,
            percent=100.0,
        )

    def compile_failed(self, *, axis_ids: list[str], error: str) -> None:
        failed_axis_ids = sorted(axis_ids) if axis_ids else ["pipeline"]
        for axis_id in failed_axis_ids:
            self.emit(
                axis_id=axis_id,
                step_name="compilation",
                phase=CompileProgressPhase,
                status=FailedProgressStatus,
                completed=0,
                total=1,
                percent=0.0,
                error=error,
                message=error,
            )


@dataclass(kw_only=True)
class ZMQCompileProgressHeartbeat(BackgroundProgressHeartbeat):
    """Periodic compile progress heartbeat during long synchronous compilation."""

    progress_emitter: ZMQProgressEmitter
    step_count: int
    interval_seconds: float = 2.0

    def _on_tick(self) -> None:
        self.progress_emitter.compile_heartbeat(self.step_count)
