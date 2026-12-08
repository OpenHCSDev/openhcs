"""Plate list status presenter for Plate Manager rows."""

from __future__ import annotations

from openhcs._presence import OptionalPresence
from openhcs.constants.constants import OrchestratorState
from openhcs.core.progress.projection import SubjectRuntimeProjection
from openhcs.core.execution.execution_state import (
    TerminalExecutionStatus,
)


class PlateStatusPresenter:
    """Render deterministic plate status text from execution + orchestrator signals."""

    @classmethod
    def build_status_prefix(
        cls,
        *,
        orchestrator_state: type[OrchestratorState] | None,
        is_init_pending: bool,
        is_compile_pending: bool,
        is_execution_active: bool,
        terminal_status: type[TerminalExecutionStatus] | None,
        runtime_projection: SubjectRuntimeProjection | None,
    ) -> str:
        # Runtime projection is canonical whenever present.
        for projection in OptionalPresence.from_optional(runtime_projection):
            return cls._format_runtime_plate_status(projection)
        if is_execution_active:
            return "⏳ Pending"
        if is_init_pending:
            return "⏳ Init"
        if is_compile_pending:
            return "⏳ Compile"
        for status in OptionalPresence.from_optional(terminal_status):
            return status.status_prefix
        for state in OptionalPresence.from_optional(orchestrator_state):
            return state.status_prefix
        return ""

    @staticmethod
    def _format_runtime_plate_status(plate: SubjectRuntimeProjection) -> str:
        return plate.formatted_status
