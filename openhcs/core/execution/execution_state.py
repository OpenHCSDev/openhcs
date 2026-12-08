"""Shared execution state vocabulary for workflow status projection."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import asdict, dataclass, fields
from enum import Enum
from pathlib import Path
from typing import Any, ClassVar

from metaclass_registry import AutoRegisterMeta
from zmqruntime.messages import MessageFields

from openhcs._registry import KeyedAutoRegistry
from openhcs.constants.constants import (
    OrchestratorCompleted,
    OrchestratorExecFailed,
    OrchestratorReady,
    OrchestratorState,
)


@dataclass(frozen=True)
class ExecutionOutputSummary:
    """Typed OpenHCS output-plate fields embedded in a runtime result summary."""

    EXECUTION_RECORD_KEY: ClassVar[str] = "output_summary"

    output_dataset_root: str | None = None
    auto_add_output_dataset: bool | None = None

    def __post_init__(self) -> None:
        if self.output_dataset_root is not None and not isinstance(
            self.output_dataset_root,
            str,
        ):
            raise TypeError("output_dataset_root must be a string or None")
        if self.auto_add_output_dataset is not None and not isinstance(
            self.auto_add_output_dataset,
            bool,
        ):
            raise TypeError(
                "auto_add_output_dataset must be a bool or None"
            )

    @classmethod
    def from_results_summary(
        cls,
        summary: Mapping[str, Any],
    ) -> ExecutionOutputSummary:
        return cls(
            **{
                declared_field.name: summary[declared_field.name]
                for declared_field in fields(cls)
                if declared_field.name in summary
            }
        )

    def auto_add_output_root(self) -> str | None:
        """Return the output dataset root to auto-add, or None when disabled/empty."""
        if self.auto_add_output_dataset is None:
            raise RuntimeError(
                "Missing auto-add flag in completion result; expected from compile context."
            )
        if not self.auto_add_output_dataset or not self.output_dataset_root:
            return None
        return str(self.output_dataset_root)

    def results_summary_fields(self) -> dict[str, object]:
        """Project only declared output-plate values for wire enrichment."""

        return {key: value for key, value in asdict(self).items() if value is not None}

    @property
    def is_present(self) -> bool:
        return any(value is not None for value in asdict(self).values())


@dataclass(frozen=True)
class ExecutionCompletionPayload:
    """One typed terminal result passed from polling through UI presentation."""

    status: type[TerminalExecutionStatus]
    execution_id: str | None
    results: Mapping[str, Any]
    output_dataset: ExecutionOutputSummary
    traceback_text: str
    message: str

    @classmethod
    def completed(
        cls,
        status: type[TerminalExecutionStatus],
        execution_id: str | None,
        execution_payload: Mapping[str, Any],
    ) -> ExecutionCompletionPayload:
        """Decode the successful runtime payload shape."""

        raw_results = execution_payload.get(MessageFields.RESULTS_SUMMARY, {})
        results = dict(raw_results) if isinstance(raw_results, Mapping) else {}
        return cls(
            status=status,
            execution_id=execution_id,
            results=results,
            output_dataset=ExecutionOutputSummary.from_results_summary(results),
            traceback_text="",
            message="Execution completed",
        )

    @classmethod
    def failed(
        cls,
        status: type[TerminalExecutionStatus],
        execution_id: str | None,
        execution_payload: Mapping[str, Any],
    ) -> ExecutionCompletionPayload:
        """Decode the failed runtime payload shape."""

        return cls(
            status=status,
            execution_id=execution_id,
            results={},
            output_dataset=ExecutionOutputSummary(),
            traceback_text=str(execution_payload.get(MessageFields.TRACEBACK, "")),
            message=str(execution_payload.get(MessageFields.ERROR, "Unknown error")),
        )

    @classmethod
    def cancelled(
        cls,
        status: type[TerminalExecutionStatus],
        execution_id: str | None,
        execution_payload: Mapping[str, Any],
    ) -> ExecutionCompletionPayload:
        """Build the local cancellation completion shape."""

        del execution_payload
        return cls(
            status=status,
            execution_id=execution_id,
            results={},
            output_dataset=ExecutionOutputSummary(),
            traceback_text="",
            message="Execution was cancelled",
        )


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


class TerminalExecutionStatus(KeyedAutoRegistry, registry_key="name"):
    """Terminal workflow status shared by UI, MCP, and dev-client polling.

    Each status is a subclass; ``name`` is its spelling on the wire, and
    ``serialized_aliases`` are other runtime spellings it is read from.
    """

    status_prefix: ClassVar[str]

    counts_as_failed: ClassVar[bool]
    orchestrator_state: ClassVar[type[OrchestratorState]]
    emit_failure: ClassVar[bool]
    auto_add_output_dataset: ClassVar[bool]
    serialized_aliases: ClassVar[frozenset[str]] = frozenset()

    @staticmethod
    def named(value: str) -> type[TerminalExecutionStatus]:
        """The status spelled ``value`` or one of its aliases."""
        for status in TerminalExecutionStatus.__registry__.values():
            if value == status.name or value in status.serialized_aliases:
                return status
        raise ValueError(f"{value!r} is not a terminal execution status.")

    @classmethod
    @abstractmethod
    def completion_payload(
        cls,
        *,
        execution_id: str | None,
        execution_payload: Mapping[str, Any],
    ) -> ExecutionCompletionPayload:
        """Decode this status's runtime payload into the terminal result."""

    @classmethod
    def answer_auto_add_output_dataset(cls, owner, scope_id: str, completion: ExecutionCompletionPayload, logger) -> None:
        """Answer auto_add_output_dataset branch on openhcs.core.execution.execution_state.TerminalExecutionStatus."""
        pass

    @classmethod
    def answer_counts_as_failed(cls):
        """Answer counts_as_failed branch on openhcs.core.execution.execution_state.TerminalExecutionStatus."""
        return 1

    @classmethod
    def answer_emit_failure(cls, completion: ExecutionCompletionPayload, owner, scope_id: str, ErrorReported) -> None:
        """Answer emit_failure branch on openhcs.core.execution.execution_state.TerminalExecutionStatus."""
        pass

    @classmethod
    def collect_consolidation_summary(
        cls,
        scope_id: str,
        config,
        summary_paths: list[str],
        names: list[str],
        logger,
    ) -> None:
        """Collect this dataset's summary path when its terminal status produced one."""
        del scope_id, config, summary_paths, names, logger


class ExecutionCompleted(TerminalExecutionStatus):
    name = "complete"
    counts_as_failed = False
    orchestrator_state = OrchestratorCompleted
    status_prefix = "✅ Complete"
    emit_failure = False
    auto_add_output_dataset = True

    @classmethod
    def completion_payload(cls, *, execution_id, execution_payload):
        return ExecutionCompletionPayload.completed(cls, execution_id, execution_payload)

    @classmethod
    def answer_auto_add_output_dataset(cls, owner, scope_id: str, completion: ExecutionCompletionPayload, logger) -> None:
        if owner.execution_state.allows_auto_add_output:
            owner._add_output_dataset(scope_id, completion)
        else:
            logger.info('Skipping output dataset (execution_state=%s)', owner.execution_state)

    @classmethod
    def answer_counts_as_failed(cls):
        return 0

    @classmethod
    def collect_consolidation_summary(
        cls,
        scope_id: str,
        config,
        summary_paths: list[str],
        names: list[str],
        logger,
    ) -> None:
        path_config = config.path_planning_config
        analysis_config = config.analysis_consolidation_config
        root = Path(scope_id)
        base = (
            Path(path_config.global_output_folder)
            if path_config.global_output_folder
            else root.parent
        )
        output_root = base / f"{root.name}{path_config.output_dir_suffix}"
        results_path = Path(config.materialization_results_path)
        results_dir = (
            results_path if results_path.is_absolute() else output_root / results_path
        )
        summary_path = results_dir / analysis_config.output_filename
        if summary_path.exists():
            summary_paths.append(str(summary_path))
            names.append(output_root.name)
        else:
            logger.warning("No summary found for %s at %s", root, summary_path)


class ExecutionFailed(TerminalExecutionStatus):
    name = "failed"
    counts_as_failed = True
    orchestrator_state = OrchestratorExecFailed
    status_prefix = "❌ Exec Failed"
    emit_failure = True
    auto_add_output_dataset = False
    serialized_aliases = frozenset({"error"})

    @classmethod
    def completion_payload(cls, *, execution_id, execution_payload):
        return ExecutionCompletionPayload.failed(cls, execution_id, execution_payload)

    @classmethod
    def answer_emit_failure(cls, completion: ExecutionCompletionPayload, owner, scope_id: str, ErrorReported) -> None:
        detail = completion.traceback_text or completion.message
        separator = ':\n\n' if completion.traceback_text else ': '
        owner.publish(ErrorReported(f'Execution failed for {scope_id}{separator}{detail}'))


class ExecutionCancelled(TerminalExecutionStatus):
    name = "cancelled"
    counts_as_failed = True
    orchestrator_state = OrchestratorReady
    status_prefix = "✗ Cancelled"
    emit_failure = False
    auto_add_output_dataset = False

    @classmethod
    def completion_payload(cls, *, execution_id, execution_payload):
        return ExecutionCompletionPayload.cancelled(cls, execution_id, execution_payload)


def parse_terminal_status(
    status: str | type[TerminalExecutionStatus],
) -> type[TerminalExecutionStatus]:
    """Return the terminal status for a UI/runtime status value."""
    if isinstance(status, type):
        return status
    return TerminalExecutionStatus.named(status)
