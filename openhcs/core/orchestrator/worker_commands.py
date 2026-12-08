from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any, Callable

from openhcs.core.orchestrator.worker_lanes import ForkInheritedWorkerExecutionState
from openhcs.core.progress.types import ProgressEvent, ProgressQueue, set_progress_queue


class WorkerReply(ABC):
    """One message a worker process sends to its parent."""

    @abstractmethod
    def settle(
        self,
        worker: WorkerProcess,
        progress_queue: ProgressQueue | None,
    ) -> WorkerResult | None:
        """Act on this reply in the parent; return the result it completes."""


@dataclass(frozen=True)
class WorkerResult(WorkerReply):
    """The result of the command the worker was serving."""

    payload: Any

    def settle(
        self,
        worker: WorkerProcess,
        progress_queue: ProgressQueue | None,
    ) -> WorkerResult:
        return self


@dataclass(frozen=True)
class WorkerFailure(WorkerReply):
    """The command the worker was serving raised."""

    error: str
    traceback: str

    @classmethod
    def from_exception(cls, exc: BaseException) -> WorkerFailure:
        import traceback

        return cls(error=str(exc), traceback=traceback.format_exc())

    def settle(
        self,
        worker: WorkerProcess,
        progress_queue: ProgressQueue | None,
    ) -> WorkerResult | None:
        raise RuntimeError(
            f"Worker lane {worker.slot} failed: {self.error}\n{self.traceback}"
        )


@dataclass(frozen=True)
class WorkerProgress(WorkerReply):
    """A progress event emitted while the worker serves a command."""

    event: ProgressEvent

    def settle(
        self,
        worker: WorkerProcess,
        progress_queue: ProgressQueue | None,
    ) -> WorkerResult | None:
        progress_queue.put(self.event)
        return None


class WorkerConnectionProgressQueue(ProgressQueue):
    """Write progress in the same ordered stream as this worker's result."""

    def __init__(self, connection: Any):
        self.connection = connection

    def put(self, event: ProgressEvent) -> None:
        self.connection.send(WorkerProgress(event))


class WorkerCommand(ABC):
    """One request a worker process serves."""

    @abstractmethod
    def serve(self, connection: Any) -> bool:
        """Carry out this request; return False to end the worker process."""


class AnsweredWorkerCommand(WorkerCommand):
    """A command the worker answers with exactly one result or failure."""

    def serve(self, connection: Any) -> bool:
        try:
            reply: WorkerReply = WorkerResult(self.run(connection))
        except Exception as exc:
            reply = WorkerFailure.from_exception(exc)
        connection.send(reply)
        return True

    @abstractmethod
    def run(self, connection: Any) -> object:
        """Carry out the command and return its result."""


@dataclass(frozen=True)
class PrepareWorker(AnsweredWorkerCommand):
    """Route this worker's progress through its connection, then report ready."""

    def run(self, connection: Any) -> None:
        set_progress_queue(WorkerConnectionProgressQueue(connection))


@dataclass(frozen=True)
class MapPartitions(AnsweredWorkerCommand):
    """Apply one function to this worker's share of a partitioned request list."""

    func: Callable[[object], object]
    indexed_requests: tuple[tuple[int, object], ...]

    def run(self, connection: Any) -> tuple[tuple[int, object], ...]:
        return tuple(
            (index, self.func(request)) for index, request in self.indexed_requests
        )


@dataclass(frozen=True)
class FinishExecution(AnsweredWorkerCommand):
    """Drop the execution bundle so the process can serve the next execution."""

    def run(self, connection: Any) -> None:
        ForkInheritedWorkerExecutionState.clear()


@dataclass(frozen=True)
class StopWorker(WorkerCommand):
    """End the worker process."""

    def serve(self, connection: Any) -> bool:
        return False


@dataclass(frozen=True)
class WorkerProcess:
    """One worker process a parent owns: its slot, process and connection."""

    slot: str
    process: Any
    connection: Any

    def send(self, command: WorkerCommand) -> None:
        self.connection.send(command)

    def receive(self, progress_queue: ProgressQueue | None = None) -> WorkerResult | None:
        """Read one reply; return the result it completes, if any."""

        try:
            reply = self.connection.recv()
        except EOFError as exc:
            self.process.join()
            raise RuntimeError(
                f"Worker lane {self.slot} exited without a result; "
                f"exitcode={self.process.exitcode}."
            ) from exc
        return reply.settle(self, progress_queue)

    def result(self, progress_queue: ProgressQueue | None = None) -> Any:
        """Read replies until the result of the command being served."""

        while (result := self.receive(progress_queue)) is None:
            pass
        return result.payload
