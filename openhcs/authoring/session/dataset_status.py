"""Plate list status presenter for Plate Manager rows."""

from __future__ import annotations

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
        if runtime_projection is not None:
            projection = runtime_projection
            return cls._format_runtime_plate_status(projection)
        if is_execution_active:
            return "⏳ Pending"
        if is_init_pending:
            return "⏳ Init"
        if is_compile_pending:
            return "⏳ Compile"
        if terminal_status is not None:
            status = terminal_status
            return status.status_prefix
        return "" if orchestrator_state is None else orchestrator_state.status_prefix

    @staticmethod
    def _format_runtime_plate_status(plate: SubjectRuntimeProjection) -> str:
        return plate.formatted_status
