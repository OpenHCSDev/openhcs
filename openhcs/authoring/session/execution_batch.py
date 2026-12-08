"""Execution state owned by the Plate Manager workflow."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Iterable
from dataclasses import dataclass, replace

from openhcs.core.execution.execution_state import (
    TerminalExecutionStatus, ExecutionCompleted,
    parse_terminal_status,
)


@dataclass(frozen=True, slots=True)
class ExecutionBatchMember(ABC):
    """All runtime facts owned for one plate in the current batch."""

    execution_id: str | None = None

    @property
    @abstractmethod
    def current_terminal_status(self) -> type[TerminalExecutionStatus] | None:
        """Current row activity, distinct from this member's batch outcome."""

    @abstractmethod
    def active_plate_paths(self, plate_path: str) -> tuple[str, ...]:
        """Yield ``(plate_path,)`` when active, else ``()``."""

    def with_execution(self, execution_id: str) -> ExecutionBatchMember:
        return replace(self, execution_id=execution_id)

    def with_terminal_status(
        self,
        status: str | type[TerminalExecutionStatus],
    ) -> TerminatedExecutionBatchMember:
        return TerminatedExecutionBatchMember(
            execution_id=self.execution_id,
            terminal_status=parse_terminal_status(status),
        )

    def without_execution(self) -> ExecutionBatchMember:
        return replace(self, execution_id=None)

    @abstractmethod
    def supersede(self) -> ExecutionBatchMember:
        """End terminal row activity while retaining the completed batch outcome."""

    @abstractmethod
    def for_member_terminal_items(self, plate_path: str):
        """Handle member presence for ExecutionBatchRuntime.terminal_items."""


@dataclass(frozen=True, slots=True)
class ActiveExecutionBatchMember(ExecutionBatchMember):
    """A plate in the current batch that has not yet terminated."""

    @property
    def current_terminal_status(self) -> type[TerminalExecutionStatus] | None:
        return None

    def active_plate_paths(self, plate_path: str) -> tuple[str, ...]:
        return (plate_path,)

    def supersede(self) -> ExecutionBatchMember:
        raise RuntimeError("Cannot supersede an active execution batch member.")

    def for_member_terminal_items(self, plate_path: str):
        del plate_path
        return ()


@dataclass(frozen=True, slots=True)
class TerminatedExecutionBatchMember(ExecutionBatchMember):
    """A plate in the current batch that has reached a terminal outcome."""

    terminal_status: type[TerminalExecutionStatus] = ExecutionCompleted
    superseded: bool = False

    @property
    def current_terminal_status(self) -> type[TerminalExecutionStatus] | None:
        return None if self.superseded else self.terminal_status

    def active_plate_paths(self, plate_path: str) -> tuple[str, ...]:
        del plate_path
        return ()

    def supersede(self) -> ExecutionBatchMember:
        return replace(self, execution_id=None, superseded=True)

    def for_member_terminal_items(self, plate_path: str):
        yield (plate_path, self.terminal_status)


class ExecutionBatchRuntime:
    """Sole mutable authority for one manager execution batch."""

    def __init__(self) -> None:
        self._members_by_plate: dict[str, ExecutionBatchMember] = {}

    def begin_batch(self, plate_paths: Iterable[str]) -> None:
        self._members_by_plate = {
            plate_path: ActiveExecutionBatchMember()
            for plate_path in dict.fromkeys(str(path) for path in plate_paths)
        }

    def record_execution(self, plate_path: str, execution_id: str) -> None:
        """Associate the runtime identity returned for one batch member."""

        member = self._require_batch_member(plate_path)
        self._members_by_plate[plate_path] = member.with_execution(execution_id)

    def execution_id(self, plate_path: str) -> str | None:
        member = self._members_by_plate.get(plate_path)
        return None if member is None else member.execution_id

    def mark_terminal(
        self,
        plate_path: str,
        status: str | type[TerminalExecutionStatus],
    ) -> None:
        member = self._require_batch_member(plate_path)
        self._members_by_plate[plate_path] = member.with_terminal_status(status)

    def is_active(self, plate_path: str) -> bool:
        member = self._members_by_plate.get(plate_path)
        return member is not None and bool(member.active_plate_paths(plate_path))

    @property
    def active_plates(self) -> tuple[str, ...]:
        """Derive active members from batch membership and terminal outcomes."""

        return tuple(
            active_path
            for plate_path, member in self._members_by_plate.items()
            for active_path in member.active_plate_paths(plate_path)
        )

    def terminal_status(self, plate_path: str) -> type[TerminalExecutionStatus] | None:
        member = self._members_by_plate.get(plate_path)
        return None if member is None else member.current_terminal_status

    def supersede_terminal(self, plate_path: str) -> str | None:
        """End terminal row activity while retaining the completed batch outcome."""
        member = self._members_by_plate.get(plate_path)
        if member is None:
            return None
        self._members_by_plate[plate_path] = member.supersede()
        return member.execution_id

    def terminal_items(self) -> tuple[tuple[str, TerminalExecutionStatus], ...]:
        """Project terminal outcomes in stable batch order."""

        return tuple(_item for plate_path, member in self._members_by_plate.items() for _item in member.for_member_terminal_items(plate_path))

    def retire_execution(self, plate_path: str) -> str | None:
        """Retire one runtime identity while preserving its batch outcome."""

        member = self._members_by_plate.get(plate_path)
        if member is None:
            return None
        self._members_by_plate[plate_path] = member.without_execution()
        return member.execution_id

    def remove_plate(self, plate_path: str) -> str | None:
        """Remove one plate and every execution fact owned for it."""

        member = self._members_by_plate.pop(plate_path, None)
        return None if member is None else member.execution_id

    def clear_batch(self) -> None:
        self._members_by_plate.clear()

    def all_batch_terminal(self) -> bool:
        return all(not member.active for member in self._members_by_plate.values())

    def terminal_counts(self) -> tuple[int, int]:
        statuses = tuple(status for _plate_path, status in self.terminal_items())
        completed = sum(
            1 for status in statuses if status is ExecutionCompleted
        )
        failed = sum(status.answer_counts_as_failed() for status in statuses)
        return completed, failed

    def cancellable_plates(self) -> tuple[str, ...]:
        return self.active_plates

    def _require_batch_member(self, plate_path: str) -> ExecutionBatchMember:
        try:
            return self._members_by_plate[plate_path]
        except KeyError:
            raise KeyError(
                f"Plate {plate_path!r} is not a member of the active batch"
            ) from None
