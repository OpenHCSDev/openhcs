"""Worker executor base resources and lane runner implementations."""

from __future__ import annotations

import concurrent.futures
import contextlib
import logging
import signal
import threading
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Mapping, Sequence

from openhcs.core.callable.function_step_transport import FunctionStepTransportAuthority
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.execution.native_threading import configure_native_thread_count
from openhcs.core.orchestrator.cancellation import ExecutionCancellationSignal
from openhcs.core.orchestrator.worker_commands import (
    PrepareWorker,
    StopWorker,
    WorkerCommand,
    WorkerProcess,
)
from openhcs.core.orchestrator.worker_lane_axis_execution import PIPELINE_PROGRESS_STEP_NAME
from openhcs.core.orchestrator.worker_lane_execution import (
    ExecuteInheritedLane,
    execute_worker_lane,
)
from openhcs.core.orchestrator.worker_lanes import (
    CompiledContextLanePlanner,
    ForkInheritedWorkerExecutionState,
    WorkerLaneExecutionContext,
)
from openhcs.core.progress.types import (
    AxisErrorProgressPhase,
    ErrorProgressStatus,
    set_progress_queue,
)


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class WorkerExecutorResources(ABC):
    """Nominal worker execution resources for one execution mode."""

    multiprocessing_context: Any
    use_multiprocessing: bool

    @staticmethod
    def initialize_process_signals() -> None:
        """Give child termination its own process lifetime, not a parent's cleanup."""

        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        signal.signal(signal.SIGINT, signal.SIG_DFL)

    @property
    def executor(self) -> concurrent.futures.Executor | None:
        return None

    def execution_context(self):
        return contextlib.nullcontext()

    def install_execution_bundle(
        self, execution_bundle: CompiledExecutionBundle
    ) -> None:
        """Install any mode-specific inherited runtime state."""

    def clear_execution_bundle(self) -> None:
        """Clear mode-specific inherited runtime state."""

    def plan_worker_lanes(
        self,
        *,
        actual_max_workers: int,
        execution_bundle: CompiledExecutionBundle,
        worker_assignments: Mapping[str, Sequence[str]],
    ) -> WorkerAssignmentPlan:
        contexts_snapshot = self.contexts_snapshot(execution_bundle)
        return CompiledContextLanePlanner(
            actual_max_workers=actual_max_workers,
            fork_inherited_execution=self.uses_fork_inherited_contexts,
        ).plan(contexts_snapshot, worker_assignments)

    @property
    @abstractmethod
    def uses_fork_inherited_contexts(self) -> bool:
        """Whether lane planning receives fork-inherited runtime context keys."""

    @abstractmethod
    def contexts_snapshot(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> Dict[str, CompiledContext]:
        """Return the context map consumed by lane planning for this mode."""

    @abstractmethod
    def run_worker_lanes(
        self,
        *,
        pipeline_definition: List[AbstractStep],
        worker_lane_execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        """Execute all lane work for this mode."""

    def shutdown_executor(self) -> None:
        """Shutdown owned executor resources."""

    def cancel_execution(self) -> int:
        """Cancel the executor owned by this execution."""
        executor = self.executor
        if executor is not None:
            executor.shutdown(wait=False, cancel_futures=True)
        return 0

    def map_partition_invocations(
        self, func: Callable[[object], object], requests: Sequence[object]
    ) -> tuple[object, ...]:
        """Prepare dataset-scoped partitions using this execution's existing resources."""
        return tuple(func(request) for request in requests)

    def release_parent_runtime_resources(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> None:
        """Release resources owned by the orchestrator process for this mode."""


class ContextsSnapshotMixin:
    """Shared contexts_snapshot declarations."""

    def contexts_snapshot(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> Dict[str, CompiledContext]:
        return dict(execution_bundle.runtime_contexts)


class UsesForkInheritedContextsWorkerExecutorResources(WorkerExecutorResources):
    """Shared uses_fork_inherited_contexts override beneath WorkerExecutorResources."""

    @property
    def uses_fork_inherited_contexts(self) -> bool:
        return False


def _serve_worker(
    connection: Any,
    inherited_parent_connections: tuple[Any, ...],
    first_command: WorkerCommand,
) -> None:
    """Worker process entrypoint: serve commands until stopped or orphaned."""

    WorkerExecutorResources.initialize_process_signals()
    for inherited_connection in inherited_parent_connections:
        inherited_connection.close()
    command = first_command
    try:
        while command.serve(connection):
            try:
                command = connection.recv()
            except EOFError:
                break
    finally:
        ForkInheritedWorkerExecutionState.clear()
        set_progress_queue(None)
        connection.close()


class ForkInheritedWorkerLaneRunner:
    """Runs fork-inherited worker lanes without executor serialization overhead."""

    def __init__(self, multiprocessing_context: Any) -> None:
        self._multiprocessing_context = multiprocessing_context
        self.workers: list[WorkerProcess] = []

    def start_worker(self, slot: str, first_command: WorkerCommand) -> WorkerProcess:
        parent_connection, child_connection = self._multiprocessing_context.Pipe()
        process = self._multiprocessing_context.Process(
            target=_serve_worker,
            args=(
                child_connection,
                (parent_connection, *(worker.connection for worker in self.workers)),
                first_command,
            ),
        )
        try:
            process.start()
        except BaseException:
            parent_connection.close()
            child_connection.close()
            raise
        child_connection.close()
        worker = WorkerProcess(slot, process, parent_connection)
        self.workers.append(worker)
        return worker

    def run(
        self,
        execution_plan: WorkerLaneExecutionPlan,
    ) -> Dict[str, ExecutionResult]:
        active_lanes = execution_plan.active_lane_items()
        if len(active_lanes) == 1:
            worker_slot, lane_contexts = active_lanes[0]
            return self.run_inline_single_lane(
                worker_slot,
                lane_contexts,
                execution_plan,
            )

        for worker_slot, lane_contexts in active_lanes:
            self.start_worker(
                worker_slot,
                ExecuteInheritedLane(
                    lane_axis_context_keys=lane_contexts,
                    lane_context=execution_plan.lane_context(worker_slot),
                    runtime_observation_mode=execution_plan.runtime_observation_mode,
                ),
            )

        execution_results: Dict[str, ExecutionResult] = {}
        lane_errors: list[Exception] = []
        for worker in self.workers:
            try:
                lane_results = worker.result()
                execution_results.update(lane_results)
                for result in lane_results.values():
                    result.runtime_observation.merge_into(
                        ForkInheritedWorkerExecutionState.require_current().runtime_contexts
                    )
            except Exception as exc:
                lane_errors.append(exc)
        if lane_errors:
            raise lane_errors[0]

        return execution_results

    def cancel(self) -> int:
        """Terminate only processes owned by this runner's active execution."""
        terminated = 0
        for worker in self.workers:
            if worker.process.is_alive():
                worker.process.terminate()
                terminated += 1
        return terminated

    def shutdown(self) -> None:
        """Close every owned channel and join every lane, including failed lanes."""
        workers, self.workers = self.workers, []
        errors: list[Exception] = []
        for worker in workers:
            try:
                if worker.process.is_alive():
                    worker.send(StopWorker())
            except (BrokenPipeError, EOFError, OSError):
                # The failed lane has already closed its channel.
                pass
            except Exception as exc:
                errors.append(exc)
            finally:
                try:
                    worker.connection.close()
                except Exception as exc:
                    errors.append(exc)
        for worker in workers:
            try:
                worker.process.join()
                if worker.process.exitcode != 0:
                    raise RuntimeError(
                        f"Worker lane {worker.slot} exited with "
                        f"exitcode={worker.process.exitcode}."
                    )
            except Exception as exc:
                errors.append(exc)
        if errors:
            raise errors[0]

    def run_inline_single_lane(
        self,
        worker_slot: str,
        lane_axis_context_keys: List[tuple[str, List[str]]],
        execution_plan: WorkerLaneExecutionPlan,
    ) -> Dict[str, ExecutionResult]:
        """Run a single fork-inherited lane without launching a child process."""

        return ExecuteInheritedLane(
            lane_axis_context_keys=lane_axis_context_keys,
            lane_context=execution_plan.lane_context(worker_slot),
            runtime_observation_mode=execution_plan.runtime_observation_mode,
        ).run(None)


class PreparedForkWorkerLaneRunner(ForkInheritedWorkerLaneRunner):
    """Own reusable physical processes independently of individual lane jobs."""

    def __init__(self, multiprocessing_context: Any, capacity: int):
        super().__init__(multiprocessing_context)
        if capacity < 1:
            raise ValueError("Prepared worker capacity must be positive.")
        self._capacity = capacity
        self._available: list[WorkerProcess] = []
        self._ownership_lock = threading.RLock()
        self._closed = False
        self._next_worker_id = 0

    def _start_prepared_worker(self) -> WorkerProcess:
        worker = self.start_worker(f"prepared_{self._next_worker_id}", PrepareWorker())
        self._next_worker_id += 1
        try:
            worker.result()
        except BaseException:
            self.release([worker], retire=True)
            raise
        return worker

    def prepare(self) -> None:
        """Start idle processes before endpoint readiness, with no job payload."""
        configure_native_thread_count(1)
        with self._ownership_lock:
            if self._closed:
                raise RuntimeError("Prepared worker resources are closed.")
            while len(self.workers) < self._capacity:
                self._available.append(self._start_prepared_worker())

    def acquire(self, worker_count: int) -> list[WorkerProcess]:
        """Transfer process ownership without locking any execution work."""
        with self._ownership_lock:
            if self._closed:
                raise RuntimeError("Prepared worker resources are closed.")
            dead_workers = [
                worker for worker in self._available if not worker.process.is_alive()
            ]
            if dead_workers:
                self._available = [
                    worker for worker in self._available if worker.process.is_alive()
                ]
                self.release(dead_workers, retire=True)
            while len(self._available) < worker_count:
                # Larger or concurrent jobs preserve their requested worker count.
                # Any extra creation is paid inside that job's execution clock.
                self._available.append(self._start_prepared_worker())
            workers = self._available[:worker_count]
            del self._available[:worker_count]
            return workers

    def release(self, workers: list[WorkerProcess], *, retire: bool) -> None:
        """Return clean processes or retire the exact failed/cancelled lease."""
        with self._ownership_lock:
            for worker in workers:
                if not retire and not self._closed and worker.process.is_alive():
                    self._available.append(worker)
                    continue
                if worker.process.is_alive():
                    worker.process.terminate()
                worker.process.join()
                worker.connection.close()
                self.workers = [
                    owned for owned in self.workers if owned.process is not worker.process
                ]

    def close(self) -> None:
        """Close every process owned by this server preparation."""
        with self._ownership_lock:
            self._closed = True
            self._available.clear()
            self.cancel()
            workers, self.workers = self.workers, []
            for worker in workers:
                worker.process.join()
                worker.connection.close()


class InlineWorkerLaneRunner:
    """Runs a single deterministic worker lane in the orchestrator process."""

    def __init__(self, cancellation: ExecutionCancellationSignal) -> None:
        self._cancellation = cancellation

    def run(
        self,
        pipeline_definition: List[AbstractStep],
        execution_plan: WorkerLaneExecutionPlan,
    ) -> Dict[str, ExecutionResult]:
        active_lanes = execution_plan.active_lane_items()
        if len(active_lanes) != 1:
            raise RuntimeError(
                "Inline worker lane execution requires exactly one active lane, "
                f"got {len(active_lanes)}."
            )

        worker_slot, lane_contexts = active_lanes[0]
        return execute_worker_lane(
            pipeline_definition=pipeline_definition,
            lane_axis_contexts=lane_contexts,
            lane_context=execution_plan.lane_context(worker_slot),
            runtime_observation_mode=execution_plan.runtime_observation_mode,
            cancellation=self._cancellation,
        )


class PooledWorkerLaneRunner:
    """Runs deterministic worker lanes through a thread or process executor."""

    def __init__(
        self,
        executor: concurrent.futures.Executor,
        *,
        cancellation: ExecutionCancellationSignal | None,
        release_axis_resources: bool = True,
    ) -> None:
        self._executor = executor
        self._cancellation = cancellation
        self._release_axis_resources = release_axis_resources

    def run(
        self,
        pipeline_definition: List[AbstractStep],
        execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        future_to_worker_slot = self._submit_lanes(
            pipeline_definition,
            execution_plan,
        )
        return self._collect_results(
            future_to_worker_slot,
            pipeline_definition,
            execution_plan,
            parent_contexts,
        )

    def _submit_lanes(
        self,
        pipeline_definition: List[AbstractStep],
        execution_plan: WorkerLaneExecutionPlan,
    ) -> Dict[concurrent.futures.Future, str]:
        pipeline_definition = FunctionStepTransportAuthority.normalize_pipeline(
            pipeline_definition
        )
        future_to_worker_slot: Dict[concurrent.futures.Future, str] = {}
        for worker_slot, lane_contexts in execution_plan.active_lane_items():
            try:
                future = self._executor.submit(
                    execute_worker_lane,
                    pipeline_definition,
                    lane_contexts,
                    execution_plan.lane_context(worker_slot),
                    execution_plan.runtime_observation_mode,
                    self._cancellation,
                    self._release_axis_resources,
                )
                future_to_worker_slot[future] = worker_slot
            except Exception as submit_error:
                logger.error(
                    f"🔥 ORCHESTRATOR ERROR: Failed to submit lane {worker_slot}: {submit_error}",
                    exc_info=True,
                )
                raise
        return future_to_worker_slot

    def _collect_results(
        self,
        future_to_worker_slot: Mapping[concurrent.futures.Future, str],
        pipeline_definition: List[AbstractStep],
        execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        execution_results: Dict[str, ExecutionResult] = {}
        lane_errors: list[Exception] = []
        for future in concurrent.futures.as_completed(future_to_worker_slot):
            worker_slot = future_to_worker_slot[future]

            try:
                lane_results = future.result()
                execution_results.update(lane_results)
                for result in lane_results.values():
                    result.runtime_observation.merge_into(parent_contexts)
            except Exception as exc:
                self._emit_lane_error(
                    exc,
                    lane_context=execution_plan.lane_context(worker_slot),
                    pipeline_definition=pipeline_definition,
                )
                lane_errors.append(exc)
        if lane_errors:
            if self._cancellation is not None:
                self._cancellation.raise_if_requested("after collecting worker lanes")
            raise lane_errors[0]
        return execution_results

    def _emit_lane_error(
        self,
        exc: Exception,
        *,
        lane_context: WorkerLaneExecutionContext,
        pipeline_definition: List[AbstractStep],
    ) -> None:
        import traceback

        full_traceback = traceback.format_exc()
        error_msg = (
            f"Worker lane {lane_context.worker_slot} generated an exception during "
            f"execution: {exc}"
        )
        logger.error(f"🔥 ORCHESTRATOR ERROR: {error_msg}", exc_info=True)
        logger.error(
            f"🔥 ORCHESTRATOR FULL TRACEBACK for worker lane "
            f"{lane_context.worker_slot}:\n{full_traceback}"
        )
        lane_context.emit(
            axis_id=lane_context.owned_partition_values[0],
            step_name=PIPELINE_PROGRESS_STEP_NAME,
            phase=AxisErrorProgressPhase,
            status=ErrorProgressStatus,
            completed=0,
            total=len(pipeline_definition),
            percent=0.0,
            error=str(exc),
            traceback=full_traceback,
        )
