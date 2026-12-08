from __future__ import annotations

import multiprocessing
import os
import signal
import traceback
from collections.abc import Callable, Iterable
from contextlib import ExitStack
from dataclasses import dataclass, field
from itertools import chain, islice
from multiprocessing.connection import Connection, wait
from multiprocessing.process import BaseProcess

from openhcs.core.callable.callable_preparation import CallablePreparation
from openhcs.core.callable.processing_preparation import PreparationOperation


def _execute_cache_preparation(
    operations: tuple[PreparationOperation, ...], result_connection: Connection
) -> None:
    """Report completion while allowing the parent to terminate its exact worker."""

    signal.signal(signal.SIGTERM, signal.SIG_DFL)
    try:
        for operation in operations:
            operation.execute()
    except BaseException:
        result_connection.send(traceback.format_exc()[-4000:])
        raise
    else:
        result_connection.send(None)
    finally:
        result_connection.close()


@dataclass(slots=True)
class PreparationCacheWorker:
    """Own one cache process and its completion channel through cancellation."""

    process: BaseProcess
    result_connection: Connection
    closed: bool = field(default=False, init=False)

    @classmethod
    def start(
        cls, context, operations: tuple[PreparationOperation, ...]
    ) -> PreparationCacheWorker:
        receiver, sender = context.Pipe(duplex=False)
        process = context.Process(
            target=_execute_cache_preparation, args=(operations, sender)
        )
        try:
            process.start()
        except BaseException:
            receiver.close()
            process.close()
            raise
        finally:
            sender.close()
        return cls(process, receiver)

    def wait(self) -> None:
        try:
            error = self.result_connection.recv()
        except EOFError as error:
            self.process.join()
            raise RuntimeError(
                f"Cache preparation worker exited without a result (exit code {self.process.exitcode})"
            ) from error
        self.process.join()
        if error is not None:
            raise RuntimeError(error)
        if self.process.exitcode != 0:
            raise RuntimeError(
                f"Cache preparation worker failed (exit code {self.process.exitcode})"
            )

    def close(self) -> None:
        """Release this owned worker once, including after early slot retirement."""

        if self.closed:
            return
        try:
            if self.process.is_alive():
                self.process.terminate()
                self.process.join(timeout=0.25)
            if self.process.is_alive():
                self.process.kill()
                self.process.join(timeout=1.0)
            if self.process.is_alive():
                raise TimeoutError("Cache preparation worker did not terminate")
            self.process.join()
            self.process.close()
            self.closed = True
        finally:
            self.result_connection.close()


def _schedulable_cpu_count() -> int:
    """CPUs this process may run on.

    Linux exposes the scheduler's affinity set. macOS has no affinity API:
    every online CPU is schedulable there.
    """
    try:
        return len(os.sched_getaffinity(0))
    except AttributeError:
        return os.cpu_count() or 1


@dataclass(frozen=True, slots=True)
class PreparationCacheBatch:
    """Schedule derived cache operations without interpreting backend families.

    Stages run in order and each finishes before the next starts, so a later
    stage loads from the persistent cache what an earlier one compiled.
    """

    preparations: tuple[PreparationOperation, ...]
    hooks: tuple[PreparationOperation, ...] = ()

    @classmethod
    def from_callables(
        cls, callables: Iterable[Callable[..., object]]
    ) -> PreparationCacheBatch:
        """Registry kernels first, then the hooks that call them."""
        preparations = tuple(
            CallablePreparation.from_callable(func) for func in callables
        )
        sources = {
            operation.identity: operation
            for preparation in preparations
            for operation in preparation.cache_sources()
        }
        hooks = {
            operation.hook: operation
            for preparation in preparations
            for operation in preparation.hooks()
        }
        return cls(tuple(sources.values()), tuple(hooks.values()))

    def populate_child_caches(
        self,
        *,
        max_workers: int = 1,
        status_callback: Callable[[str], None] | None = None,
    ) -> None:
        """Isolate declared cache work, never parent process-local readiness."""
        if max_workers < 1:
            raise ValueError("Preparation worker budget must be positive.")
        if "fork" not in multiprocessing.get_all_start_methods():
            return
        worker_capacity = min(max_workers, _schedulable_cpu_count())
        context = multiprocessing.get_context("fork")
        registry_operations = {
            operation.identity: operation
            for preparation in self.preparations
            for operation in preparation.cache_operations()
        }
        hook_operations = dict.fromkeys(
            operation
            for hook in self.hooks
            for operation in hook.cache_operations()
            if operation.identity not in registry_operations
        )
        registries, hooks = (
            tuple(
                operation
                for operation in operations
                if operation.can_prepare_in_child()
            )
            for operations in (registry_operations.values(), hook_operations)
        )
        # A registry operation compiles for seconds, so each gets a child. A
        # hook mostly loads what the registries cached, and a child costs about
        # a second before it does anything: hooks share one child per CPU.
        report_status = (
            (lambda _message: None) if status_callback is None else status_callback
        )
        for tasks in (
            tuple((operation,) for operation in registries),
            tuple(hooks[index::worker_capacity] for index in range(worker_capacity)),
        ):
            self._run_children(
                context, tuple(filter(None, tasks)), worker_capacity, report_status
            )

    @staticmethod
    def _run_children(
        context,
        tasks: tuple[tuple[PreparationOperation, ...], ...],
        worker_capacity: int,
        status_callback: Callable[[str], None],
    ) -> None:
        """Run each task in its own child, or all in one child on a single CPU."""
        pending = (
            iter(filter(None, (tuple(chain.from_iterable(tasks)),)))
            if worker_capacity == 1
            else iter(tasks)
        )
        with ExitStack() as resources:
            workers: list[PreparationCacheWorker] = []
            while True:
                for operations in islice(pending, worker_capacity - len(workers)):
                    worker = PreparationCacheWorker.start(context, operations)
                    resources.callback(worker.close)
                    workers.append(worker)
                if not workers:
                    break
                ready = wait(tuple(worker.result_connection for worker in workers))
                for worker in tuple(workers):
                    if worker.result_connection in ready:
                        worker.wait()
                        status_callback(
                            f"Prepared kernel cache worker {worker.process.pid}"
                        )
                        worker.close()
                        workers.remove(worker)
