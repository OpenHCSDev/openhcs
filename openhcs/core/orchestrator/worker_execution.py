"""Worker-lane execution runners for compiled bundle execution."""

from __future__ import annotations

import concurrent.futures
import contextlib
import logging
import multiprocessing
from multiprocessing.connection import wait as wait_for_worker_connections
import pickle
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, Iterable, List, Mapping, Sequence

from openhcs.core.execution.native_threading import configure_native_thread_count
from openhcs.core.orchestrator.worker_commands import (
    FinishExecution,
    MapPartitions,
    WorkerProcess,
)
from openhcs.core.orchestrator.worker_lane_axis_execution import _release_runtime_resources
from openhcs.core.orchestrator.worker_lane_execution import (
    ExecuteShippedLane,
    _configure_worker_logging,
)
from openhcs.core.orchestrator.worker_lane_runners import (
    ContextsSnapshotMixin,
    ForkInheritedWorkerLaneRunner,
    InlineWorkerLaneRunner,
    PooledWorkerLaneRunner,
    PreparedForkWorkerLaneRunner,
    UsesForkInheritedContextsWorkerExecutorResources,
    WorkerExecutorResources,
)
from openhcs.core.orchestrator.worker_lanes import ForkInheritedWorkerExecutionState
from openhcs.core.progress.types import ProgressQueue, set_progress_queue
from openhcs.utils.environment import OpenHCSProcessEnvironment
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.orchestrator.cancellation import ExecutionCancellationSignal

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class InlineWorkerExecutorResources(
    ContextsSnapshotMixin,
    UsesForkInheritedContextsWorkerExecutorResources,
):
    """In-process single-lane execution resources."""

    cancellation: ExecutionCancellationSignal

    def run_worker_lanes(
        self,
        *,
        pipeline_definition: List[AbstractStep],
        worker_lane_execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        lane_results = InlineWorkerLaneRunner(self.cancellation).run(
            pipeline_definition,
            worker_lane_execution_plan,
        )
        for result in lane_results.values():
            result.runtime_observation.merge_into(parent_contexts)
        return lane_results


@dataclass(frozen=True)
class ForkInheritedWorkerExecutorResources(
    ContextsSnapshotMixin,
    WorkerExecutorResources,
):
    """Fork-inherited runtime context execution resources."""

    _runner: ForkInheritedWorkerLaneRunner = field(repr=False, compare=False)

    @contextlib.contextmanager
    def execution_context(self):
        try:
            yield
        except BaseException:
            try:
                self.shutdown_executor()
            except Exception:
                logger.exception(
                    "Fork worker shutdown failed while handling execution failure"
                )
            raise
        else:
            self.shutdown_executor()

    def shutdown_executor(self) -> None:
        self._runner.shutdown()

    def cancel_execution(self) -> int:
        return self._runner.cancel()

    @property
    def worker_processes(self) -> list[WorkerProcess]:
        """The worker processes this execution may hand partition work to."""

        return self._runner.workers

    def collect_results(self, workers: Sequence[WorkerProcess]) -> Iterable[Any]:
        """Read each worker's result in turn; raise the first failure after all."""

        errors: list[Exception] = []
        for worker in workers:
            try:
                yield worker.result()
            except Exception as exc:
                errors.append(exc)
        if errors:
            raise errors[0]

    def map_partition_invocations(
        self, func: Callable[[object], object], requests: Sequence[object]
    ) -> tuple[object, ...]:
        workers = self.worker_processes[: len(requests)]
        if not workers or len(requests) <= 1:
            return tuple(func(request) for request in requests)
        indexed = tuple(enumerate(requests))
        submitted: list[WorkerProcess] = []
        errors: list[Exception] = []
        for offset, worker in enumerate(workers):
            try:
                worker.send(MapPartitions(func, indexed[offset :: len(workers)]))
                submitted.append(worker)
            except Exception as exc:
                errors.append(exc)
        results: dict[int, object] = {}
        for batch_results in self.collect_results(submitted):
            results.update(batch_results)
        if errors:
            raise errors[0]
        return tuple(results[index] for index in range(len(requests)))

    @property
    def uses_fork_inherited_contexts(self) -> bool:
        return True

    def install_execution_bundle(
        self, execution_bundle: CompiledExecutionBundle
    ) -> None:
        ForkInheritedWorkerExecutionState.install(execution_bundle)

    def clear_execution_bundle(self) -> None:
        ForkInheritedWorkerExecutionState.clear()

    def run_worker_lanes(
        self,
        *,
        pipeline_definition: List[AbstractStep],
        worker_lane_execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        return self._runner.run(worker_lane_execution_plan)


@dataclass(frozen=True)
class PooledWorkerExecutorResources(UsesForkInheritedContextsWorkerExecutorResources):
    """Thread/process pool execution resources."""

    _executor: concurrent.futures.Executor
    cancellation: ExecutionCancellationSignal | None

    @property
    def executor(self) -> concurrent.futures.Executor:
        return self._executor

    def execution_context(self):
        return self._executor

    def map_partition_invocations(
        self, func: Callable[[object], object], requests: Sequence[object]
    ) -> tuple[object, ...]:
        return tuple(self._executor.map(func, requests))

    def contexts_snapshot(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> Dict[str, CompiledContext]:
        return dict(execution_bundle.transport_contexts)

    def run_worker_lanes(
        self,
        *,
        pipeline_definition: List[AbstractStep],
        worker_lane_execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        return PooledWorkerLaneRunner(
            self._executor,
            cancellation=self.cancellation,
            release_axis_resources=self.use_multiprocessing,
        ).run(
            pipeline_definition,
            worker_lane_execution_plan,
            parent_contexts,
        )

    def release_parent_runtime_resources(
        self,
        execution_bundle: CompiledExecutionBundle,
    ) -> None:
        """Release shared state only after every thread-backed lane has joined."""

        if self.use_multiprocessing:
            return
        _release_runtime_resources(
            execution_bundle.transport_contexts.values(),
            owner="threaded execution",
        )

    def shutdown_executor(self) -> None:
        try:
            self._executor.shutdown(wait=True, cancel_futures=False)
        except concurrent.futures.process.BrokenProcessPool as exc:
            logger.warning(
                "ORCHESTRATOR: Executor shutdown failed due to broken process "
                f"pool (workers were killed externally): {exc}"
            )

        except Exception as exc:
            logger.warning(f"ORCHESTRATOR: Executor shutdown failed: {exc}")

    def cancel_execution(self) -> int:
        if self.cancellation is not None:
            self.cancellation.request()
        self._executor.shutdown(wait=False, cancel_futures=True)
        return 0


@dataclass(frozen=True)
class ProcessWorkerExecutorResources(PooledWorkerExecutorResources):
    """Process-pool resources with exact ownership of child cancellation."""

    _executor: concurrent.futures.ProcessPoolExecutor

    def cancel_execution(self) -> int:
        processes = self._executor._processes
        owned_processes = tuple(processes.values()) if processes is not None else ()
        terminated = 0
        for process in owned_processes:
            if process.is_alive():
                process.terminate()
                terminated += 1
        PooledWorkerExecutorResources.cancel_execution(self)
        return terminated


@dataclass(frozen=True)
class ThreadedWorkerExecutorResources(
    ContextsSnapshotMixin,
    PooledWorkerExecutorResources,
):
    """Thread workers share the prepared in-process execution graph."""


class WorkerExecutorFactory:
    """Create the worker resources matching the effective runtime config."""

    def __init__(
        self,
        *,
        log_file_base: str | None,
        progress_queue: ProgressQueue,
        cancellation: ExecutionCancellationSignal,
    ) -> None:
        self._log_file_base = log_file_base
        self._progress_queue = progress_queue
        self._cancellation = cancellation

    def create(
        self,
        *,
        runtime_environment: CompiledRuntimeEnvironmentPlan,
        actual_max_workers: int,
        prepared_worker_runner: PreparedForkWorkerLaneRunner | None = None,
    ) -> WorkerExecutorResources:
        multiprocessing_context = multiprocessing.get_context(
            runtime_environment.multiprocessing_start_method.value
        )
        if actual_max_workers == 1:
            configure_native_thread_count(1)
            return InlineWorkerExecutorResources(
                multiprocessing_context=multiprocessing_context,
                use_multiprocessing=not runtime_environment.use_threading,
                cancellation=self._cancellation,
            )
        if (
            not runtime_environment.use_threading
            and runtime_environment.multiprocessing_start_method.uses_fork
        ):
            if prepared_worker_runner is not None:
                return PreparedForkWorkerExecutorResources(
                    multiprocessing_context=multiprocessing_context,
                    use_multiprocessing=True,
                    _runner=prepared_worker_runner,
                    cancellation=self._cancellation,
                    log_file_base=self._log_file_base,
                    progress_queue=self._progress_queue,
                )
            return ForkInheritedWorkerExecutorResources(
                multiprocessing_context=multiprocessing_context,
                use_multiprocessing=True,
                _runner=ForkInheritedWorkerLaneRunner(multiprocessing_context),
            )
        if runtime_environment.use_threading:
            executor = concurrent.futures.ThreadPoolExecutor(
                max_workers=actual_max_workers
            )
            return ThreadedWorkerExecutorResources(
                multiprocessing_context=multiprocessing_context,
                use_multiprocessing=False,
                _executor=executor,
                cancellation=self._cancellation,
            )
        executor = self._process_pool_executor(
            multiprocessing_context,
            actual_max_workers,
        )
        return ProcessWorkerExecutorResources(
            multiprocessing_context=multiprocessing_context,
            use_multiprocessing=True,
            _executor=executor,
            cancellation=None,
        )

    def _process_pool_executor(
        self,
        multiprocessing_context: Any,
        actual_max_workers: int,
    ) -> concurrent.futures.ProcessPoolExecutor:
        if self._log_file_base is None:
            initializer: Callable[..., None] = _configure_worker_process
            initargs: tuple[Any, ...] = (self._progress_queue,)
        else:
            initializer = _configure_worker_process_with_log_file
            initargs = (self._log_file_base, self._progress_queue)
        return concurrent.futures.ProcessPoolExecutor(
            max_workers=actual_max_workers,
            mp_context=multiprocessing_context,
            initializer=initializer,
            initargs=initargs,
        )


def _configure_worker_process_runtime(
    progress_queue: ProgressQueue | None = None,
) -> int:
    """Prepare process-local signals, thread caps, and progress transport."""

    import logging
    import os

    WorkerExecutorResources.initialize_process_signals()

    worker_log_level_name = os.environ.get("OPENHCS_LOG_LEVEL", "INFO").upper()
    worker_log_levels = logging.getLevelNamesMapping()
    if worker_log_level_name not in worker_log_levels:
        raise ValueError(f"Unknown OPENHCS_LOG_LEVEL: {worker_log_level_name!r}")
    worker_log_level = worker_log_levels[worker_log_level_name]
    if not isinstance(worker_log_level, int):
        raise ValueError(f"Unknown OPENHCS_LOG_LEVEL: {worker_log_level_name!r}")

    if not OpenHCSProcessEnvironment.cpu_only_mode():
        os.environ.pop("OPENHCS_SUBPROCESS_NO_GPU", None)
        os.environ.pop("POLYSTORE_SUBPROCESS_NO_GPU", None)

    configure_native_thread_count(1)

    if progress_queue is not None:
        set_progress_queue(progress_queue)
    return worker_log_level


def _configure_worker_process(
    progress_queue: ProgressQueue | None = None,
) -> None:
    """Prepare process-local registries, standard logging, and progress transport."""

    import logging

    worker_log_level = _configure_worker_process_runtime(progress_queue)
    logging.basicConfig(level=worker_log_level)
    logging.getLogger().setLevel(worker_log_level)
    logging.getLogger("openhcs").setLevel(worker_log_level)


def _configure_worker_process_with_log_file(
    log_file_base: str,
    progress_queue: ProgressQueue | None = None,
) -> None:
    """Prepare process-local registries, file logging, and progress transport."""

    import logging

    worker_log_level = _configure_worker_process_runtime(progress_queue)
    _configure_worker_logging(log_file_base)
    logging.getLogger().setLevel(worker_log_level)
    logging.getLogger("openhcs").setLevel(worker_log_level)


# =============================================================================
# Worker protocol: the commands a parent sends and the replies a worker answers
# =============================================================================


@dataclass(frozen=True)
class PreparedForkWorkerExecutorResources(ForkInheritedWorkerExecutorResources):
    """Prepared process resources with isolated ownership for each execution."""

    _runner: PreparedForkWorkerLaneRunner = field(repr=False, compare=False)
    cancellation: ExecutionCancellationSignal
    progress_queue: ProgressQueue
    log_file_base: str | None = None
    _execution_bundle: CompiledExecutionBundle | None = field(
        default=None, init=False, repr=False, compare=False
    )
    _leased: list[WorkerProcess] = field(
        default_factory=list, init=False, repr=False, compare=False
    )
    _retire_workers: bool = field(default=False, init=False, repr=False, compare=False)

    def install_execution_bundle(
        self, execution_bundle: CompiledExecutionBundle
    ) -> None:
        object.__setattr__(self, "_execution_bundle", execution_bundle)

    def clear_execution_bundle(self) -> None:
        object.__setattr__(self, "_execution_bundle", None)

    @contextlib.contextmanager
    def execution_context(self):
        try:
            yield
        except BaseException:
            object.__setattr__(self, "_retire_workers", True)
            raise
        finally:
            self.shutdown_executor()

    def run_worker_lanes(
        self,
        *,
        pipeline_definition: List[AbstractStep],
        worker_lane_execution_plan: WorkerLaneExecutionPlan,
        parent_contexts: Mapping[str, ExecutingContext],
    ) -> Dict[str, ExecutionResult]:
        execution_bundle = self._execution_bundle
        if execution_bundle is None:
            raise RuntimeError(
                "Prepared workers require an installed execution bundle and cancellation scope."
            )
        self.cancellation.raise_if_requested("before prepared worker checkout")
        lane_items = list(worker_lane_execution_plan.active_lane_items())
        self._leased.extend(self._runner.acquire(len(lane_items)))
        submitted: list[WorkerProcess] = []
        for (worker_slot, lane_keys), worker in zip(
            lane_items, self._leased, strict=True
        ):
            self.cancellation.raise_if_requested("before prepared worker submission")
            payload = pickle.dumps(
                execution_bundle.for_transport_serialization(
                    context_keys=[
                        context_key
                        for _axis_id, context_keys in lane_keys
                        for context_key in context_keys
                    ],
                ),
                protocol=pickle.HIGHEST_PROTOCOL,
            )
            worker.send(
                ExecuteShippedLane(
                    lane_axis_context_keys=lane_keys,
                    lane_context=worker_lane_execution_plan.lane_context(worker_slot),
                    runtime_observation_mode=worker_lane_execution_plan.runtime_observation_mode,
                    bundle_payload=payload,
                    log_file_base=self.log_file_base,
                )
            )
            submitted.append(worker)
        results: Dict[str, ExecutionResult] = {}
        for lane_results in self.collect_results(submitted):
            results.update(lane_results)
            for result in lane_results.values():
                result.retire_workers_if_stopped(self)
                result.runtime_observation.merge_into(parent_contexts)
        self.cancellation.raise_if_requested("after prepared worker execution")
        return results

    @property
    def worker_processes(self) -> list[WorkerProcess]:
        return self._leased

    def collect_results(self, workers: Sequence[WorkerProcess]) -> Iterable[Any]:
        """Read results as workers finish, forwarding their progress meanwhile."""

        pending = {worker.connection: worker for worker in workers}
        while pending:
            for connection in wait_for_worker_connections(tuple(pending)):
                result = pending[connection].receive(self.progress_queue)
                if result is not None:
                    del pending[connection]
                    yield result.payload

    def cancel_execution(self) -> int:
        object.__setattr__(self, "_retire_workers", True)
        self.cancellation.request()
        terminated = 0
        for worker in self._leased:
            if worker.process.is_alive():
                worker.process.terminate()
                terminated += 1
        return terminated

    def shutdown_executor(self) -> None:
        if not self._leased:
            return
        workers = list(self._leased)
        self._leased.clear()
        retire = self._retire_workers
        if not retire:
            try:
                for worker in workers:
                    worker.send(FinishExecution())
                for _ in self.collect_results(workers):
                    pass
            except BaseException:
                self._runner.release(workers, retire=True)
                raise
        self._runner.release(workers, retire=retire)
