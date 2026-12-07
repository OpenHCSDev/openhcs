"""Core debugger session projection semantics."""

from __future__ import annotations

from abc import ABC
from collections.abc import Callable
from dataclasses import dataclass
from typing import ClassVar, TypeVar

_ReasonT = TypeVar("_ReasonT")

from metaclass_registry import AutoRegisterMeta

from openhcs.core.execution.execution_state import (
    ExecutionCancelled,
    ExecutionCompleted,
    ExecutionFailed,
    TerminalExecutionStatus,
    parse_terminal_status,
)
from openhcs.core.debug.debug_runtime import (
    DebugSession,
    DebugSnapshot,
    DebugTerminalSummary,
    RegistryKeySkipIfNoKeyMixin2,
)
from openhcs.core.execution.execution_state import ManagerExecutionState


@dataclass(frozen=True)
class DebugSessionTargetState:
    """Current plate/pipeline target state required by debug controls."""

    current_plate_scope_id: str
    pipeline_scope_id: str
    initialized: bool
    compiled: bool
    terminal_status: str | None = None


@dataclass(frozen=True)
class DebugPauseBoundaryState:
    """Debug-pause markers visible to action projection and command dispatch."""

    pause_step_indices: tuple[int, ...] = ()

    @property
    def has_pause_boundaries(self) -> bool:
        return bool(self.pause_step_indices)


@dataclass(frozen=True)
class DebugSessionProjectionContext:
    """Complete target/session state needed to project debugger availability."""

    target: DebugSessionTargetState | None
    session: DebugSession | None
    manager_execution_state: ManagerExecutionState
    terminal_summary: DebugTerminalSummary | None = None
    pause_boundaries: DebugPauseBoundaryState = DebugPauseBoundaryState()
    snapshots: tuple[DebugSnapshot, ...] = ()

    @property
    def terminal_summary_matches_session(self) -> bool:
        if self.session is None or self.terminal_summary is None:
            return False
        return self.session.debug_session_id == self.terminal_summary.debug_session_id

    @property
    def active_session(self) -> DebugSession | None:
        if self.terminal_summary_matches_session:
            return None
        return self.session

    def snapshot_for_id(self, snapshot_id: str | None) -> DebugSnapshot | None:
        if snapshot_id is None:
            return None
        for snapshot in self.snapshots:
            if snapshot.snapshot_id == snapshot_id:
                return snapshot
        return None

    def matches_no_plate(self) -> bool:
        return self.target is None

    def matches_needs_initialization(self) -> bool:
        return self.target is not None and not self.target.initialized

    def matches_needs_compile(self) -> bool:
        return (
            self.target is not None
            and self.target.initialized
            and not self.target.compiled
        )

    def _target_is_compiled(self) -> bool:
        return (
            self.target is not None
            and self.target.initialized
            and self.target.compiled
        )

    def target_disabled_reason(
        self,
        *,
        missing_target: Callable[[], _ReasonT],
        uninitialized: Callable[[], _ReasonT],
        uncompiled: Callable[[], _ReasonT],
    ) -> _ReasonT | None:
        if self.target is None:
            return missing_target()
        if not self.target.initialized:
            return uninitialized()
        if not self.target.compiled:
            return uncompiled()
        return None

    def active_session_disabled_reason(
        self,
        make_reason: Callable[[], _ReasonT],
    ) -> _ReasonT | None:
        if self.active_session is None:
            return make_reason()
        return None

    def matches_pending_execution(self) -> bool:
        return (
            self._target_is_compiled()
            and self.active_session is None
            and self.manager_execution_state.busy
        )

    def matches_active_session(self) -> bool:
        return self._target_is_compiled() and self.active_session is not None

    def matches_terminal_status(
        self,
        terminal_status: type[TerminalExecutionStatus],
    ) -> bool:
        return (
            self.target is not None
            and self.target.initialized
            and self.target.compiled
            and self.active_session is None
            and self.terminal_summary is not None
            and parse_terminal_status(self.terminal_summary.terminal_status)
            is terminal_status
        )

    def matches_ready(self) -> bool:
        return (
            self._target_is_compiled()
            and self.active_session is None
            and self.terminal_summary is None
            and not self.manager_execution_state.busy
        )

    @property
    def phase(self) -> type[DebugSessionPhase]:
        return DebugSessionPhase.for_context(self)

    def for_context_from_context_3(self, command_type, cursor):
        """Handle context presence for DebugSessionPanelText.from_context."""
        if self.terminal_summary is not None:
            cursor = self.terminal_summary.cursor
            command_type = self.terminal_summary.command_type
        return (command_type, cursor)

    def for_context_label_for(self, owner) -> str:
        """Handle context presence for StartOrContinueDebugAction.label_for."""
        if self.active_session is not None:
            return 'Continue'
        target = self.target
        if target is not None and target.initialized and target.compiled:
            return 'Start Debug'
        return owner.label

    def for_context_target_scope_ids(self) -> tuple[str, ...]:
        """Handle context presence for DebugToolbarActionProjector.target_scope_ids."""
        if self.target is None:
            return ()
        return (self.target.pipeline_scope_id,)


class DebugSessionPhase(RegistryKeySkipIfNoKeyMixin2, ABC, metaclass=AutoRegisterMeta):
    """One debugger session phase; ``name`` is its spelling for UI and MCP."""

    __registry__: ClassVar[dict[str, type[DebugSessionPhase]]] = {}

    priority: ClassVar[int]
    detail: ClassVar[str]
    status_prefix: ClassVar[str] = ""
    is_terminal: ClassVar[bool] = False

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        raise NotImplementedError

    @classmethod
    def for_context(
        cls,
        context: DebugSessionProjectionContext,
    ) -> type[DebugSessionPhase]:
        for declaration in sorted(
            cls.__registry__.values(),
            key=lambda candidate: candidate.priority,
        ):
            if declaration.matches(context):
                return declaration
        raise ValueError("No debugger session phase matched the projection context.")

    @classmethod
    def handle_execution_pending_without_session(cls) -> bool:
        """Dispatch behavior for execution_pending_without_session."""
        return False


class NoPlateDebugSessionPhase(DebugSessionPhase):
    name = "no_plate"
    priority = 0
    title = "No Plate"
    detail = "Select a plate to debug."

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_no_plate()


class NeedsInitializationDebugSessionPhase(DebugSessionPhase):
    name = "needs_initialization"
    priority = 10
    title = "Needs Init"
    detail = "Initialize the selected plate before debugging."

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_needs_initialization()


class NeedsCompileDebugSessionPhase(DebugSessionPhase):
    name = "needs_compile"
    priority = 20
    title = "Needs Compile"
    detail = "Compile the selected plate before debugging."

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_needs_compile()


class PendingExecutionDebugSessionPhase(DebugSessionPhase):
    name = "pending_execution"
    priority = 30
    title = "Debug Starting"
    detail = "Debug execution is queued or starting."
    status_prefix = "Debug starting"

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_pending_execution()

    @classmethod
    def handle_execution_pending_without_session(cls) -> bool:
        return True


class ActiveDebugSessionPhase(DebugSessionPhase):
    name = "active_session"
    priority = 40
    title = "Debug Active"
    detail = "Debug session has an active cursor or paused worker."
    status_prefix = "Debug paused"

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_active_session()


class TerminalDebugSessionPhase(DebugSessionPhase):
    """Shared terminal debugger phase matching a terminal execution status."""

    terminal_status: ClassVar[type[TerminalExecutionStatus] | None] = None
    is_terminal = True

    @classmethod
    def require_terminal_status(cls) -> type[TerminalExecutionStatus]:
        if cls.terminal_status is None:
            raise TypeError(f"{cls.__name__} does not declare a terminal status.")
        return cls.terminal_status

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_terminal_status(cls.require_terminal_status())


class TerminalCompleteDebugSessionPhase(TerminalDebugSessionPhase):
    name = "terminal_complete"
    priority = 50
    title = "Debug Complete"
    detail = "Last debug command completed."
    status_prefix = "Debug complete"
    terminal_status = ExecutionCompleted


class TerminalFailedDebugSessionPhase(TerminalDebugSessionPhase):
    name = "terminal_failed"
    priority = 51
    title = "Debug Failed"
    detail = "Last debug command failed."
    status_prefix = "Debug failed"
    terminal_status = ExecutionFailed


class TerminalCancelledDebugSessionPhase(TerminalDebugSessionPhase):
    name = "terminal_cancelled"
    priority = 52
    title = "Debug Cancelled"
    detail = "Last debug command was cancelled."
    status_prefix = "Debug cancelled"
    terminal_status = ExecutionCancelled


class ReadyDebugSessionPhase(DebugSessionPhase):
    name = "ready"
    priority = 100
    title = "Ready"
    detail = "Debug controls are ready."

    @classmethod
    def matches(cls, context: DebugSessionProjectionContext) -> bool:
        return context.matches_ready()
