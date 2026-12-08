"""Worker-lane execution runners for compiled bundle execution."""

from __future__ import annotations

import concurrent.futures
import logging
import multiprocessing
from typing import Any, Callable

from openhcs.core.execution.native_threading import configure_native_thread_count
from openhcs.core.orchestrator.fork_worker_lane_runners import (
    ForkInheritedWorkerLaneRunner,
    PreparedForkWorkerLaneRunner,
)
from openhcs.core.orchestrator.worker_executor_resources import (
    ForkInheritedWorkerExecutorResources,
    InlineWorkerExecutorResources,
    PreparedForkWorkerExecutorResources,
    ProcessWorkerExecutorResources,
    ThreadedWorkerExecutorResources,
)
from openhcs.core.orchestrator.worker_lane_execution import _configure_worker_logging
from openhcs.core.orchestrator.worker_lane_runners import WorkerExecutorResources
from openhcs.core.progress.types import ProgressQueue, set_progress_queue
from openhcs.utils.environment import OpenHCSProcessEnvironment
from openhcs.core.orchestrator.cancellation import ExecutionCancellationSignal

logger = logging.getLogger(__name__)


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
