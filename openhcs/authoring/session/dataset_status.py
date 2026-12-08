"""Plate list status presenter for Plate Manager rows."""

from __future__ import annotations


class PlateStatusPresenter:
    """Render deterministic plate status text from non-runtime orchestrator flags."""

    @classmethod
    def pending_status_prefix(
        cls,
        *,
        is_init_pending: bool,
        is_compile_pending: bool,
        is_execution_active: bool,
    ) -> str | None:
        if is_execution_active:
            return "⏳ Pending"
        if is_init_pending:
            return "⏳ Init"
        if is_compile_pending:
            return "⏳ Compile"
        return None
