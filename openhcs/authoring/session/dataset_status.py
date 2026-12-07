"""Plate list status presenter for Plate Manager rows."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Optional

from openhcs.constants.constants import OrchestratorState
from openhcs.core.progress.projection import SubjectRuntimeProjection
from openhcs.core.execution.execution_state import (
    TerminalExecutionStatus,
)


class OrchestratorStatePresence(ABC):
    """Presence family for orchestrator_state in PlateStatusPresenter.build_status_prefix."""

    @abstractmethod
    def for_orchestrator_state_build_status_prefix(self) -> str:
        """Apply orchestrator_state presence in PlateStatusPresenter.build_status_prefix."""
        ...

    @classmethod
    def from_optional(cls, value: Optional[type[OrchestratorState]]) -> OrchestratorStatePresence:
        return AbsentOrchestratorStatePresence() if value is None else HeldOrchestratorStatePresence(value)


@dataclass(frozen=True)
class AbsentOrchestratorStatePresence(OrchestratorStatePresence):
    """Absent `OrchestratorStatePresence` carrying no value."""

    def for_orchestrator_state_build_status_prefix(self) -> str:
        return ''


@dataclass(frozen=True)
class HeldOrchestratorStatePresence(OrchestratorStatePresence):
    """Held `OrchestratorStatePresence` carrying its present value."""

    value: type[OrchestratorState]

    def for_orchestrator_state_build_status_prefix(self) -> str:
        return self.value.status_prefix


class TerminalStatusPresence(ABC):
    """Presence family for terminal_status in AbsentRuntimeProjectionPresence.for_runtime_projection_build_status_prefix."""

    @abstractmethod
    def for_terminal_status_for_runtime_projection_build_status_prefix(self, orchestrator_state: OrchestratorStatePresence) -> str:
        """Apply terminal_status presence in AbsentRuntimeProjectionPresence.for_runtime_projection_build_status_prefix."""
        ...

    @classmethod
    def from_optional(cls, value: Optional[type[TerminalExecutionStatus]]) -> TerminalStatusPresence:
        return AbsentTerminalStatusPresence() if value is None else HeldTerminalStatusPresence(value)


@dataclass(frozen=True)
class AbsentTerminalStatusPresence(TerminalStatusPresence):
    """Absent `TerminalStatusPresence` carrying no value."""

    def for_terminal_status_for_runtime_projection_build_status_prefix(self, orchestrator_state: OrchestratorStatePresence) -> str:
        return orchestrator_state.for_orchestrator_state_build_status_prefix()


@dataclass(frozen=True)
class HeldTerminalStatusPresence(TerminalStatusPresence):
    """Held `TerminalStatusPresence` carrying its present value."""

    value: type[TerminalExecutionStatus]

    def for_terminal_status_for_runtime_projection_build_status_prefix(self, orchestrator_state: OrchestratorStatePresence) -> str:
        return self.value.status_prefix


class RuntimeProjectionPresence(ABC):
    """Presence family for runtime_projection in PlateStatusPresenter.build_status_prefix."""

    @abstractmethod
    def for_runtime_projection_build_status_prefix(self, is_execution_active: bool, is_init_pending: bool, is_compile_pending: bool, terminal_status: TerminalStatusPresence, orchestrator_state: OrchestratorStatePresence, owner: type[PlateStatusPresenter]) -> str:
        """Apply runtime_projection presence in PlateStatusPresenter.build_status_prefix."""
        ...

    @classmethod
    def from_optional(cls, value: Optional[SubjectRuntimeProjection]) -> RuntimeProjectionPresence:
        return AbsentRuntimeProjectionPresence() if value is None else HeldRuntimeProjectionPresence(value)


@dataclass(frozen=True)
class AbsentRuntimeProjectionPresence(RuntimeProjectionPresence):
    """Absent `RuntimeProjectionPresence` carrying no value."""

    def for_runtime_projection_build_status_prefix(self, is_execution_active: bool, is_init_pending: bool, is_compile_pending: bool, terminal_status: TerminalStatusPresence, orchestrator_state: OrchestratorStatePresence, owner: type[PlateStatusPresenter]) -> str:
        if is_execution_active:
            return '⏳ Pending'
        if is_init_pending:
            return '⏳ Init'
        if is_compile_pending:
            return '⏳ Compile'
        return terminal_status.for_terminal_status_for_runtime_projection_build_status_prefix(orchestrator_state)


@dataclass(frozen=True)
class HeldRuntimeProjectionPresence(RuntimeProjectionPresence):
    """Held `RuntimeProjectionPresence` carrying its present value."""

    value: SubjectRuntimeProjection

    def for_runtime_projection_build_status_prefix(self, is_execution_active: bool, is_init_pending: bool, is_compile_pending: bool, terminal_status: TerminalStatusPresence, orchestrator_state: OrchestratorStatePresence, owner: type[PlateStatusPresenter]) -> str:
        return owner._format_runtime_plate_status(self.value)


class PlateStatusPresenter:
    """Render deterministic plate status text from execution + orchestrator signals."""

    @classmethod
    def build_status_prefix(
        cls,
        *,
        orchestrator_state: OrchestratorStatePresence,
        is_init_pending: bool,
        is_compile_pending: bool,
        is_execution_active: bool,
        terminal_status: Optional[type[TerminalExecutionStatus]],
        runtime_projection: RuntimeProjectionPresence,
    ) -> str:
        # Runtime projection is canonical whenever present.
        return runtime_projection.for_runtime_projection_build_status_prefix(is_execution_active, is_init_pending, is_compile_pending, TerminalStatusPresence.from_optional(terminal_status), orchestrator_state, cls)

    @staticmethod
    def _format_runtime_plate_status(plate: SubjectRuntimeProjection) -> str:
        return plate.formatted_status
