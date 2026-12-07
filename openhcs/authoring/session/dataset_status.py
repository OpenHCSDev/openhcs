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
        runtime_projection: Optional[SubjectRuntimeProjection],
    ) -> str:
        # Runtime projection is canonical whenever present.
        if runtime_projection is not None:
            return cls._format_runtime_plate_status(runtime_projection)

        if is_execution_active:
            return "⏳ Pending"

        if is_init_pending:
            return "⏳ Init"
        if is_compile_pending:
            return "⏳ Compile"

        if terminal_status is not None:
            return terminal_status.status_prefix

        return orchestrator_state.for_orchestrator_state_build_status_prefix()

    @staticmethod
    def _format_runtime_plate_status(plate: SubjectRuntimeProjection) -> str:
        return plate.formatted_status
