from __future__ import annotations

import logging
import time
from collections.abc import Iterator
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Dict, Mapping

from openhcs.core.context.processing_context import CompiledContext
from openhcs.core.execution.execution_visualizer import ExecutionVisualizerABC
from openhcs.core.progress.types import (
    FailedProgressStatus,
    InitProgressPhase,
    ProgressExecutionContext,
    ProgressQueue,
    RunningProgressStatus,
    StartedProgressStatus,
    ViewerSettlementProgressPhase,
)
from openhcs.runtime.viewer.viewer_contract_types import (
    ViewerControlResponse,
    ViewerSettleProgress,
)

logger = logging.getLogger(__name__)


DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS = 2.0


def _emit_execution_progress(
    *,
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
    step_name: str,
    phase: type[ProgressPhase],
    status: type[ProgressStatus],
    completed: int,
    total: int,
    percent: float,
    context: dict[str, object] | None = None,
) -> None:
    """Publish one parent-owned execution event without a worker claim."""

    progress_queue.put(
        progress_context.event(
            axis_id="",
            step_name=step_name,
            phase=phase,
            status=status,
            completed=completed,
            total=total,
            percent=percent,
            context=context,
        )
    )


def bootstrap_execution_visualizers(
    *,
    orchestrator: PipelineOrchestrator,
    compiled_contexts: Dict[str, CompiledContext],
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
) -> list[ExecutionVisualizerABC]:
    """Create and readiness-check streaming visualizers for one execution."""

    visualizers: list[ExecutionVisualizerABC] = []
    try:
        visualizers.extend(
            iter_required_visualizers(
                orchestrator=orchestrator,
                compiled_contexts=compiled_contexts,
                progress_queue=progress_queue,
                progress_context=progress_context,
            )
        )
        if not visualizers:
            return visualizers
        wait_until_visualizers_ready(
            orchestrator=orchestrator,
            visualizers=visualizers,
            progress_queue=progress_queue,
            progress_context=progress_context,
        )
        clear_viewer_state(visualizers)
        return visualizers
    except BaseException:
        rollback_failed_visualizer_bootstrap(visualizers)
        raise


def iter_required_visualizers(
    *,
    orchestrator: PipelineOrchestrator,
    compiled_contexts: Dict[str, CompiledContext],
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
) -> Iterator[ExecutionVisualizerABC]:
    """Create one viewer for each distinct visualizer requirement."""

    unique_configs: dict[tuple[str, int], RequiredVisualizer] = {}
    for ctx in compiled_contexts.values():
        for required_visualizer in ctx.required_visualizers:
            if required_visualizer.key not in unique_configs:
                unique_configs[required_visualizer.key] = required_visualizer

    for required_visualizer in unique_configs.values():
        emit_launching_viewer(
            required_visualizer=required_visualizer,
            progress_queue=progress_queue,
            progress_context=progress_context,
        )
        yield orchestrator.get_or_create_visualizer(required_visualizer.config)


def rollback_failed_visualizer_bootstrap(
    visualizers: list[ExecutionVisualizerABC],
) -> None:
    """Release every viewer acquired by an incomplete bootstrap transaction."""

    rollback_errors: list[Exception] = []
    for visualizer in reversed(visualizers):
        try:
            visualizer.rollback_failed_bootstrap()
        except Exception as error:
            rollback_errors.append(error)
            logger.exception(
                "Failed to roll back viewer bootstrap on port %s",
                visualizer.port,
            )
    if rollback_errors:
        raise ExceptionGroup(
            "Viewer bootstrap rollback failed",
            rollback_errors,
        )


def emit_launching_viewer(
    *,
    required_visualizer: RequiredVisualizer,
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
) -> None:
    """Publish progress for viewer startup."""

    progress_queue.put(
        progress_context.event(
            axis_id="",
            step_name="",
            phase=InitProgressPhase,
            status=StartedProgressStatus,
            percent=0.0,
            message=required_visualizer.launch_message,
            completed=0,
            total=1,
        )
    )


def wait_until_visualizers_ready(
    *,
    orchestrator: PipelineOrchestrator,
    visualizers: list[ExecutionVisualizerABC],
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
) -> None:
    """Wait for all streaming visualizers to report readiness."""

    max_wait = 30.0

    def not_ready_ports() -> list[int]:
        running_ports = {v.port for v in visualizers if v.is_running}
        return [v.port for v in visualizers if v.port not in running_ports]
    start_time = time.time()

    while time.time() - start_time < max_wait:
        orchestrator._execution_cancellation.raise_if_requested(
            "while waiting for streaming viewers"
        )
        if not not_ready_ports():
            progress_queue.put(
                progress_context.event(
                    axis_id="",
                    step_name="",
                    phase=InitProgressPhase,
                    status=RunningProgressStatus,
                    percent=0.0,
                    message="All streaming viewers ready",
                    completed=0,
                    total=1,
                )
            )
            return
        time.sleep(0.2)

    message = f"Timeout waiting for streaming viewers. Not ready: {not_ready_ports()}"
    logger.error(f"🔬 ORCHESTRATOR: {message}")
    progress_queue.put(
        progress_context.event(
            axis_id="",
            step_name="",
            phase=InitProgressPhase,
            status=FailedProgressStatus,
            percent=0.0,
            message=message,
            completed=0,
            total=1,
        )
    )
    raise TimeoutError(message)


def clear_viewer_state(visualizers: list[ExecutionVisualizerABC]) -> None:
    """Clear viewer state before sending a new execution stream."""

    for vis in visualizers:
        if not vis.clear_viewer_state():
            raise RuntimeError(f"Failed to clear state for viewer on port {vis.port}.")


@dataclass(slots=True)
class ViewerSettlementProgressObserver:
    """Project authoritative viewer progress into the execution event stream."""

    progress_queue: ProgressQueue
    progress_context: ProgressExecutionContext
    viewer_port: int
    heartbeat_interval_seconds: float = DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS
    _last_progress: ViewerSettleProgress | None = field(
        default=None,
        init=False,
        repr=False,
    )
    _last_emitted_at: float = field(
        default=float("-inf"),
        init=False,
        repr=False,
    )

    def __post_init__(self) -> None:
        if self.heartbeat_interval_seconds <= 0:
            raise ValueError("Viewer settlement heartbeat interval must be positive.")

    def __call__(self, progress: ViewerSettleProgress) -> None:
        observed_at = time.monotonic()
        if progress == self._last_progress and not progress.heartbeat_due(
            observed_at - self._last_emitted_at, self.heartbeat_interval_seconds
        ):
            return

        self._last_progress = progress
        self._last_emitted_at = observed_at
        total = progress.total_update_count
        percent = progress.completion_percent
        _emit_execution_progress(
            progress_queue=self.progress_queue,
            progress_context=self.progress_context,
            step_name=f"viewer_settlement_{self.viewer_port}",
            phase=ViewerSettlementProgressPhase,
            status=RunningProgressStatus,
            completed=progress.completed_update_count,
            total=total,
            percent=percent,
            context={
                "viewer_port": self.viewer_port,
                **progress.to_dict(),
            },
        )


def execution_owned_visualizers(
    visualizers: list[ExecutionVisualizerABC],
) -> tuple[ExecutionVisualizerABC, ...]:
    """Project viewers whose lifetime is owned by this execution session."""

    return tuple(
        visualizer
        for visualizer in visualizers
        if visualizer.persistence_mode.execution_session_owns_process
    )


def settle_viewer_state(
    visualizers: list[ExecutionVisualizerABC],
    *,
    progress_queue: ProgressQueue | None = None,
    progress_context: ProgressExecutionContext | None = None,
) -> Mapping[int, ViewerControlResponse]:
    """Drain every viewer and capture state before transient viewer shutdown.

    Persistence determines process ownership, not whether accepted stream work is
    part of execution completion. A persistent viewer must therefore settle its
    queued display updates even though its process remains open and its state is
    not captured for shutdown evidence.
    """

    if (progress_queue is None) is not (progress_context is None):
        raise ValueError(
            "Viewer settlement progress requires both queue and execution context."
        )

    for vis in visualizers:
        observer = (
            None
            if progress_queue is None or progress_context is None
            else ViewerSettlementProgressObserver(
                progress_queue,
                progress_context,
                vis.port,
            )
        )
        settled = (
            vis.settle_viewer_state()
            if observer is None
            else vis.settle_viewer_state(progress_callback=observer)
        )
        if not settled:
            raise RuntimeError(
                f"Failed to settle streamed updates for viewer on port {vis.port}."
            )

    owned_visualizers = execution_owned_visualizers(visualizers)
    viewer_states: dict[int, ViewerControlResponse] = {}
    for vis in owned_visualizers:
        if vis.port in viewer_states:
            raise RuntimeError(
                f"Multiple execution viewers declared the same port {vis.port}."
            )
        viewer_states[vis.port] = vis.read_viewer_state()
    return MappingProxyType(viewer_states)


def stop_execution_visualizers(visualizers: list[ExecutionVisualizerABC]) -> None:
    """Stop auto-created non-persistent visualizers after execution."""

    for vis in execution_owned_visualizers(visualizers):
        vis.force_stop()
        if vis.is_running:
            raise RuntimeError(
                "Non-persistent viewer on port "
                f"{vis.port} remained active after cleanup."
            )
