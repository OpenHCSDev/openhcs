from __future__ import annotations

import threading
from typing import Any, Dict, List

from openhcs.core.execution.native_threading import configure_native_thread_count
from openhcs.core.orchestrator.worker_commands import (
    PrepareWorker,
    StopWorker,
    WorkerCommand,
    WorkerProcess,
)
from openhcs.core.orchestrator.worker_lane_execution import ExecuteInheritedLane
from openhcs.core.orchestrator.worker_lane_runners import WorkerExecutorResources
from openhcs.core.orchestrator.worker_lanes import ForkInheritedWorkerExecutionState
from openhcs.core.progress.types import set_progress_queue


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
