from __future__ import annotations

from collections.abc import Callable
from enum import Enum


class ManagerExecutionState(str, Enum):
    """Plate-manager state with member-owned execution policies."""

    suppresses_stop_failure: bool
    stop_pending: bool
    busy: bool
    run_button_text: str
    allows_auto_add_output: bool
    implicit_stop_force: bool | None

    IDLE = (
        "idle",
        True,
        False,
        False,
        "Run",
        lambda compiled: compiled,
        False,
        None,
    )
    RUNNING = (
        "running",
        False,
        False,
        True,
        "Stop",
        lambda _compiled: True,
        True,
        False,
    )
    STOPPING = (
        "stopping",
        True,
        True,
        True,
        "Stop",
        lambda _compiled: False,
        False,
        None,
    )
    FORCE_KILL_READY = (
        "force_kill_ready",
        True,
        True,
        True,
        "Force Kill",
        lambda _compiled: True,
        False,
        True,
    )

    def __new__(
        cls,
        value: str,
        suppresses_stop_failure: bool,
        stop_pending: bool,
        busy: bool,
        run_button_text: str,
        run_button_enabled: Callable[[bool], bool],
        allows_auto_add_output: bool,
        implicit_stop_force: bool | None,
    ) -> ManagerExecutionState:
        member = str.__new__(cls, value)
        member._value_ = value
        member.suppresses_stop_failure = suppresses_stop_failure
        member.stop_pending = stop_pending
        member.busy = busy
        member.run_button_text = run_button_text
        member._run_button_enabled = run_button_enabled
        member.allows_auto_add_output = allows_auto_add_output
        member.implicit_stop_force = implicit_stop_force
        return member

    def run_button_enabled(self, has_compiled_plate: bool) -> bool:
        """Execute this state's run/stop control availability leaf."""

        return self._run_button_enabled(has_compiled_plate)

    def stop_request(
        self,
        force: bool | None = None,
    ) -> tuple[ManagerExecutionState, bool]:
        """Resolve one stop command and its resulting manager state."""

        requested_force = self.implicit_stop_force if force is None else force
        if requested_force is None:
            raise RuntimeError(f"Execution state {self.value!r} does not accept Stop")
        next_state = (
            ManagerExecutionState.STOPPING
            if requested_force
            else ManagerExecutionState.FORCE_KILL_READY
        )
        return next_state, requested_force
