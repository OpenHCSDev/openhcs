from __future__ import annotations

from dataclasses import dataclass
from typing import Mapping, Sequence

from metaclass_registry.strategies import (
    AlwaysMatchesContextMixin,
    MostDerivedContextStrategyMixin,
)

from openhcs.core.progress.projection import (
    FailedSubjectRuntimeState,
    SubjectRuntimeState,
)
from openhcs.core.progress.types import ProgressEvent


@dataclass(frozen=True)
class RuntimeTreeEventStatusContext:
    event: ProgressEvent | None
    missing_status: str
    active_status: str
    success_status: str
    missing_state: type[SubjectRuntimeState]
    active_state: type[SubjectRuntimeState]
    success_state: type[SubjectRuntimeState]

    @property
    def missing_event(self) -> bool:
        return self.event is None

    @property
    def is_failed_event(self) -> bool:
        return self.event is not None and self.event.is_failure()

    @property
    def is_success_terminal_event(self) -> bool:
        return self.event is not None and self.event.is_success_terminal()

    def active_event_status_percent_state(self) -> tuple[str, float, type[SubjectRuntimeState]]:
        """Project active status, percent, and runtime state from the present progress event."""
        if self.event is None:
            raise ValueError("Active event status requires a progress event.")
        return (self.active_status, self.event.percent, self.active_state)

    def failed_event_status_percent_state(self) -> tuple[str, float, type[SubjectRuntimeState]]:
        """Project failure status, percent, and runtime state from the present progress event."""
        if self.event is None:
            raise ValueError("Failed event status requires a progress event.")
        return ("❌ Failed", self.event.percent, FailedSubjectRuntimeState)

    def success_event_status_percent_state(self) -> tuple[str, float, type[SubjectRuntimeState]]:
        """Project success status, percent, and runtime state from the present progress event."""
        if self.event is None:
            raise ValueError("Success event status requires a progress event.")
        return (self.success_status, self.event.percent, self.success_state)


class RuntimeTreeEventStatusStrategy(
    MostDerivedContextStrategyMixin[RuntimeTreeEventStatusContext],
):
    """Core strategy for projecting a node status from a progress event."""

    def status_percent_state(
        self,
        context: RuntimeTreeEventStatusContext,
    ) -> tuple[str, float, type[SubjectRuntimeState]]:
        raise NotImplementedError


class ActiveEventStatus(
    AlwaysMatchesContextMixin[RuntimeTreeEventStatusContext],
    RuntimeTreeEventStatusStrategy,
):
    strategy_key = "active"

    def status_percent_state(
        self,
        context: RuntimeTreeEventStatusContext,
    ) -> tuple[str, float, type[SubjectRuntimeState]]:
        return context.active_event_status_percent_state()


class MissingEventStatus(ActiveEventStatus):
    strategy_key = "missing"

    def matches(self, context: RuntimeTreeEventStatusContext) -> bool:
        return context.missing_event

    def status_percent_state(
        self,
        context: RuntimeTreeEventStatusContext,
    ) -> tuple[str, float, type[SubjectRuntimeState]]:
        return context.missing_status, 0.0, context.missing_state


class FailedEventStatus(ActiveEventStatus):
    strategy_key = "failed"

    def matches(self, context: RuntimeTreeEventStatusContext) -> bool:
        return context.is_failed_event

    def status_percent_state(
        self,
        context: RuntimeTreeEventStatusContext,
    ) -> tuple[str, float, type[SubjectRuntimeState]]:
        return context.failed_event_status_percent_state()


class SuccessTerminalEventStatus(ActiveEventStatus):
    strategy_key = "success_terminal"

    def matches(self, context: RuntimeTreeEventStatusContext) -> bool:
        return context.is_success_terminal_event

    def status_percent_state(
        self,
        context: RuntimeTreeEventStatusContext,
    ) -> tuple[str, float, type[SubjectRuntimeState]]:
        return context.success_event_status_percent_state()


@dataclass(frozen=True)
class RuntimeTreeStepStatusContext:
    step_event: ProgressEvent | None

    @property
    def has_step_event(self) -> bool:
        return self.step_event is not None

    @property
    def is_failed_step_event(self) -> bool:
        return self.step_event is not None and self.step_event.is_failure()

    def active_step_name_status_percent(self) -> tuple[str, str, float]:
        """Project active step status text and percent from the present step event."""
        if self.step_event is None:
            raise ValueError("Active step status requires a progress event.")
        return (
            self.step_event.step_name,
            f"{self.step_event.completed}/{self.step_event.total} groups",
            self.step_event.percent,
        )

    def failed_step_name_status_percent(self) -> tuple[str, str, float]:
        """Project failed step status text and percent from the present step event."""
        if self.step_event is None:
            raise ValueError("Failed step status requires a progress event.")
        return (self.step_event.step_name, "❌ Failed", self.step_event.percent)


class RuntimeTreeStepStatusStrategy(
    MostDerivedContextStrategyMixin[RuntimeTreeStepStatusContext],
):
    """Core strategy for projecting the active step child status."""

    def step_name_status_percent(
        self,
        *,
        context: RuntimeTreeStepStatusContext,
        fallback_step_name: str,
    ) -> tuple[str, str, float]:
        raise NotImplementedError


class MissingStepStatus(
    AlwaysMatchesContextMixin[RuntimeTreeStepStatusContext],
    RuntimeTreeStepStatusStrategy,
):
    strategy_key = "missing"

    def step_name_status_percent(
        self,
        *,
        context: RuntimeTreeStepStatusContext,
        fallback_step_name: str,
    ) -> tuple[str, str, float]:
        del context
        return fallback_step_name, "⏳ Starting", 0.0


class ActiveStepStatus(MissingStepStatus):
    strategy_key = "active"

    def matches(self, context: RuntimeTreeStepStatusContext) -> bool:
        return context.has_step_event

    def step_name_status_percent(
        self,
        *,
        context: RuntimeTreeStepStatusContext,
        fallback_step_name: str,
    ) -> tuple[str, str, float]:
        del fallback_step_name
        return context.active_step_name_status_percent()


class FailedStepStatus(ActiveStepStatus):
    strategy_key = "failed"

    def matches(self, context: RuntimeTreeStepStatusContext) -> bool:
        return context.is_failed_step_event

    def step_name_status_percent(
        self,
        *,
        context: RuntimeTreeStepStatusContext,
        fallback_step_name: str,
    ) -> tuple[str, str, float]:
        del fallback_step_name
        return context.failed_step_name_status_percent()


@dataclass(frozen=True)
class RuntimeTreeExecutionModeContext:
    execution_id: str
    subject_id: str
    events: Sequence[ProgressEvent]
    worker_assignments: Mapping[tuple[str, str], Mapping[str, Sequence[str]]]

    @property
    def has_worker_topology(self) -> bool:
        return (self.execution_id, self.subject_id) in self.worker_assignments

    @property
    def has_compile_event(self) -> bool:
        return any(
            event.stream.handle_has_compile_event()
            for event in self.events
        )

    @property
    def has_execution_event(self) -> bool:
        return any(
            event.phase.is_execution() for event in self.events
        )


class RuntimeTreeExecutionModeStrategy(
    MostDerivedContextStrategyMixin[RuntimeTreeExecutionModeContext],
):
    """Core strategy for classifying a progress snapshot as execution-mode."""

    def is_execution_mode(self, context: RuntimeTreeExecutionModeContext) -> bool:
        raise NotImplementedError


class CompileModeSnapshot(
    AlwaysMatchesContextMixin[RuntimeTreeExecutionModeContext],
    RuntimeTreeExecutionModeStrategy,
):
    strategy_key = "compile"

    def is_execution_mode(self, context: RuntimeTreeExecutionModeContext) -> bool:
        del context
        return True


class ExecutionEventSnapshot(CompileModeSnapshot):
    strategy_key = "execution_event"

    def matches(self, context: RuntimeTreeExecutionModeContext) -> bool:
        return context.has_execution_event


class InitOnlyExecutionSnapshot(CompileModeSnapshot):
    strategy_key = "init_only_execution"

    def matches(self, context: RuntimeTreeExecutionModeContext) -> bool:
        return (
            context.has_worker_topology
            and not context.has_compile_event
            and not context.has_execution_event
        )
