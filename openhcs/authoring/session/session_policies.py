"""Authoring session threading, dataset access, and renderer policy types."""

from __future__ import annotations

import os
import uuid
from abc import ABC, abstractmethod
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import TypeVar

from zmqruntime.messages import ExecutionRecord

from formbridge.contracts import AgentError
from openhcs.authoring.session.submission import SubmittedExecution
from openhcs.core.io.virtual_workspace_metadata_schema import METADATA_CONFIG

ResultT = TypeVar("ResultT")


class MainThread(ABC):
    """Where session work that touches ObjectState runs."""

    @abstractmethod
    def post(self, callback: Callable[[], None]) -> None: ...

    @abstractmethod
    def call(self, callback: Callable[[], ResultT]) -> ResultT: ...


class CallerThread(MainThread):
    """Run session work on the calling thread (a process with one owner thread)."""

    def post(self, callback: Callable[[], None]) -> None:
        callback()

    def call(self, callback: Callable[[], ResultT]) -> ResultT:
        return callback()


class DispatcherThread(MainThread):
    """Run session work through a UI-thread dispatcher (``post``/``call``)."""

    def __init__(self, dispatcher) -> None:
        self._dispatcher = dispatcher

    def post(self, callback: Callable[[], None]) -> None:
        self._dispatcher.post(callback)

    def call(self, callback: Callable[[], ResultT]) -> ResultT:
        return self._dispatcher.call(callback)


def _creates_files_in(directory: Path) -> bool:
    """Whether the filesystem lets this process create a file in ``directory``.

    Permission bits (``os.access``) do not see Windows ACLs or read-only
    shares; an actual creation does. One attempt answers: ``tempfile`` on
    Windows reads a refused creation as a name collision whenever ``os.access``
    passes and retries up to ``os.TMP_MAX`` (2**31 - 1) times. The probe file is
    removed at once, so it leaves nothing behind.
    """

    probe = Path(directory) / f".openhcs-write-probe-{uuid.uuid4().hex}"
    try:
        os.close(os.open(probe, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
    except OSError:
        return False
    probe.unlink()
    return True


class DatasetAccess(ABC):
    """Which dataset roots this session may read and initialize."""

    @abstractmethod
    def require_readable(self, root: Path) -> Path: ...

    def initializes_in_place(self, root: Path) -> bool:
        """Whether initialization may write dataset metadata into ``root``.

        When it may not (a read-only source, or one outside the writable
        roots), the session initializes a workspace mirrored from the source.
        """

        return all(
            _creates_files_in(directory)
            for directory in {
                Path(root),
                *(path.parent for path in METADATA_CONFIG.managed_paths(root)),
            }
        )

    @abstractmethod
    def require_writable(self, path: Path) -> Path: ...


class UnrestrictedDatasetAccess(DatasetAccess):
    """A desktop session reads and writes wherever its user can."""

    def require_readable(self, root: Path) -> Path:
        return root

    def require_writable(self, path: Path) -> Path:
        return path


class Operation(ABC):
    """What a session runs and a renderer presents; SessionOperation is the family."""


class Renderer(ABC):
    """What presents renderer operations (windows, dialogs, editors)."""

    @abstractmethod
    def presents(self, operation: type[Operation]) -> bool: ...

    @abstractmethod
    def present(self, operation: type[Operation], request: object) -> None: ...

    def unavailable_reason(
        self,
        operation: type[Operation],
        request: object,
    ) -> AgentError | None:
        """Why the renderer cannot present ``operation`` now (default: it can)."""

        del operation, request
        return None

    @abstractmethod
    def prompt(self, operation: type[Operation]) -> object | None:
        """Ask the user for a prompted operation's request (``None``: cancelled)."""


class NoRenderer(Renderer):
    """A headless session presents nothing."""

    def presents(self, operation: type[Operation]) -> bool:
        del operation
        return False

    def present(self, operation: type[Operation], request: object) -> None:
        raise RuntimeError(f"{operation.__name__} needs a renderer; none is attached.")

    def prompt(self, operation: type[Operation]) -> object | None:
        raise RuntimeError(f"{operation.__name__} needs a renderer to prompt for it.")


@dataclass(frozen=True, slots=True, kw_only=True)
class FinishedExecution(SubmittedExecution):
    """One ordinary execution: what was submitted and the server's record of it."""

    record: ExecutionRecord
