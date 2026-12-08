"""
Execution result types for pipeline orchestration.

This module defines typed execution results to replace dict-based results,
following OpenHCS standards for explicit contracts and type safety.
"""
from __future__ import annotations


import copyreg
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field, replace
from types import MappingProxyType
from typing import ClassVar, Mapping


from openhcs.constants.constants import Backend
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.progress.types import AxisErrorProgressPhase, CancelledProgressPhase, CancelledProgressStatus, ErrorProgressStatus
from openhcs.core.artifact_store.runtime_stores import RuntimeArtifactQuery
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.artifact_store.runtime_stores import StoredRuntimeValue
from openhcs.core.progress.types import ProgressPhase, ProgressStatus

class RuntimeExecutionTransportSerialization:
    """Pickle reducers required for worker-to-parent execution results."""

    @staticmethod
    def mapping_proxy_from_dict(value: dict) -> MappingProxyType:
        """Rebuild an immutable mapping view from transport state."""
        return MappingProxyType(value)

    @staticmethod
    def reduce_mapping_proxy(
        value: MappingProxyType,
    ) -> tuple[object, tuple[dict]]:
        """Serialize immutable mapping views as immutable mapping views."""
        return RuntimeExecutionTransportSerialization.mapping_proxy_from_dict, (
            dict(value),
        )

    @classmethod
    def register(cls) -> None:
        """Install execution-result transport reducers in this interpreter."""
        copyreg.pickle(type(MappingProxyType({})), cls.reduce_mapping_proxy)


RuntimeExecutionTransportSerialization.register()


@dataclass(frozen=True)
class RuntimeContextObservation:
    """Runtime records produced for one compiled execution context."""

    context_key: str
    records: tuple[StoredRuntimeValue, ...]
    outputs: StepExecutionObservation = field(default_factory=StepExecutionObservation.empty)

    @classmethod
    def from_context(
        cls,
        *,
        context_key: str,
        context: ProcessingContext,
        records: tuple[StoredRuntimeValue, ...],
        runtime_observation_mode: type[RuntimeObservationMode],
        outputs: StepExecutionObservation,
    ) -> RuntimeContextObservation:
        """Retain requested records beside the completed output projections."""
        return cls(
            context_key=context_key,
            records=runtime_observation_mode.retain_records(records, context),
            outputs=outputs,
        )


@dataclass(frozen=True)
class RuntimeExecutionObservation:
    """Runtime records returned from worker-owned execution contexts."""

    contexts: tuple[RuntimeContextObservation, ...] = field(default_factory=tuple)

    @classmethod
    def from_completed_outputs(
        cls, contexts: Mapping[str, ExecutingContext]
    ) -> RuntimeExecutionObservation:
        """Project saved facts independently of retained runtime pixel records."""
        return cls(contexts=tuple(
            RuntimeContextObservation(
                context_key=context_key,
                records=(),
                outputs=context.completed_step_outputs,
            )
            for context_key, context in contexts.items()
            if not context.completed_step_outputs.is_empty
        ))

    def merge_into(self, execution_contexts: Mapping[str, ExecutingContext]) -> None:
        """Merge returned runtime records into parent-owned compiled contexts."""
        for context_observation in self.contexts:
            context = execution_contexts[context_observation.context_key]
            store = context.runtime_value_store
            store.merge_observed_values(context_observation.records)
            context.record_completed_step_outputs(context_observation.outputs)


class RuntimeObservationMode(ABC):
    """Which worker runtime records are returned to the parent; each mode keeps its own."""

    @staticmethod
    def from_parent_requirement(required: bool) -> type[RuntimeObservationMode]:
        """Select the mode implied by compiled parent-side execution needs."""

        return MergeAllRuntimeRecords if required else OmitRuntimeRecords

    @staticmethod
    def for_compiled_bundle(
        bundle: CompiledExecutionBundle,
    ) -> type[RuntimeObservationMode]:
        """Consolidation carries rendered tables; only dataset-scoped inputs need records."""

        if bundle.requires_parent_runtime_observation:
            return MergeDatasetInputRecords
        return OmitRuntimeRecords

    @classmethod
    def including_parent_requirement(
        cls,
        required: bool,
    ) -> type[RuntimeObservationMode]:
        """Return this mode strengthened by an additional retention requirement."""

        return MergeAllRuntimeRecords if required else cls

    @staticmethod
    @abstractmethod
    def retain_records(
        records: tuple[StoredRuntimeValue, ...],
        context: ProcessingContext,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Keep records consumed by the selected parent-side execution route."""

    @classmethod
    def handle_execute_single_axis_static(cls, lane_context, context):
        """Dispatch behavior for _execute_single_axis_static."""
        return lane_context.debug_execution_policy.handle_handle_execute_single_axis_static(context)


class MergeAllRuntimeRecords(RuntimeObservationMode):
    """Return every worker record to the parent.

    Workers keep each record to the end, so consumed inputs are never released.
    """

    @staticmethod
    def retain_records(records, context):
        return records

    @classmethod
    def handle_execute_single_axis_static(cls, lane_context, context):
        return False


class MergeDatasetInputRecords(RuntimeObservationMode):
    """Return only the records dataset-scoped steps read as inputs."""

    @staticmethod
    def retain_records(records, context):
        selected_addresses = set()
        for plan in context.step_plans.values():
            if not plan.execution_scope.requires_parent_runtime_observation:
                continue
            for invocation in plan.compiled_function_pattern.default_group.invocations:
                input_edges = {
                    edge.spec.ref(): edge
                    for edge in invocation.select_inputs(plan.artifact_inputs).values()
                    if edge.storage_plan is not None
                }
                for spec in invocation.contract.artifact_inputs:
                    edge = input_edges.get(spec.ref())
                    if edge is None:
                        continue
                    selected_addresses.update(
                        (record.key, record.location)
                        for record in RuntimeArtifactQuery.records_for_input_edge(
                            edge,
                            records,
                            axis_id=context.require_axis_id(),
                            backend=Backend.MEMORY.value,
                        )
                    )
        return tuple(
            record
            for record in records
            if (record.key, record.location) in selected_addresses
        )


class OmitRuntimeRecords(RuntimeObservationMode):
    """Return no worker records."""

    @staticmethod
    def retain_records(records, context):
        return ()


@dataclass(frozen=True)
class ExecutionResult(ABC):
    """Outcome of executing one axis value's compiled contexts."""

    stops_lane: ClassVar[bool] = False

    axis_id: str
    runtime_observation: RuntimeExecutionObservation = field(
        default_factory=RuntimeExecutionObservation
    )

    def describe(self) -> str:
        """Return this outcome as one line of text."""
        return type(self).__name__

    def collect_failure_line(self, axis_id: str, failures: list[str]) -> None:
        """Append a failure summary line when this outcome did not succeed."""
        failures.append(f"{axis_id}: {self.describe()}")

    def collect_unsuccessful_axis(
        self, axis_id: str, unsuccessful: dict[str, str]
    ) -> None:
        """Record this axis description in ``unsuccessful`` when not successful."""
        unsuccessful[axis_id] = self.describe()

    def record_execution_success(
        self, axis_id: str, target: dict[str, bool]
    ) -> None:
        """Record whether this axis succeeded in a serialized status mapping."""
        target[axis_id] = False

    def retire_workers_if_stopped(self, resources: object) -> None:
        """Mark worker resources for retirement when this outcome stopped."""
        object.__setattr__(resources, "_retire_workers", True)

    def handle_combination_stop(
        self,
        *,
        axis_id: str,
        context_key: str,
        total_steps: int,
        lane_context: object,
        runtime_observations: Sequence[object],
        logger: object,
        progress_step_name: str,
    ) -> ExecutionStopped | None:
        """Emit failure progress and return a stopped combination outcome, or ``None``."""
        del axis_id, context_key, total_steps, lane_context, runtime_observations
        del logger, progress_step_name
        return None

    def without_runtime_observation(self) -> ExecutionResult:
        """Return this outcome without the worker runtime records it carries."""
        return replace(self, runtime_observation=RuntimeExecutionObservation())


@dataclass(frozen=True)
class ExecutionSucceeded(ExecutionResult):
    """Every compiled context of the axis ran to completion."""

    def collect_failure_line(self, axis_id: str, failures: list[str]) -> None:
        del axis_id, failures

    def collect_unsuccessful_axis(
        self, axis_id: str, unsuccessful: dict[str, str]
    ) -> None:
        del axis_id, unsuccessful

    def record_execution_success(
        self, axis_id: str, target: dict[str, bool]
    ) -> None:
        target[axis_id] = True

    def retire_workers_if_stopped(self, resources: object) -> None:
        del resources


@dataclass(frozen=True, kw_only=True)
class ExecutionStopped(ExecutionResult):
    """Execution of the axis ended before completion."""

    progress_phase: ClassVar[type[ProgressPhase]]
    progress_status: ClassVar[type[ProgressStatus]]

    error_message: str
    failed_combination: str | None = None

    def describe(self) -> str:
        return f"{type(self).__name__}: {self.error_message}"

    def handle_combination_stop(
        self,
        *,
        axis_id: str,
        context_key: str,
        total_steps: int,
        lane_context: object,
        runtime_observations: Sequence[object],
        logger: object,
        progress_step_name: str,
    ) -> ExecutionStopped:
        logger.error(
            f"🔄 WORKER: Combination {context_key} failed for axis {axis_id}"
        )
        lane_context.emit(
            axis_id=axis_id,
            step_name=progress_step_name,
            phase=self.progress_phase,
            status=self.progress_status,
            completed=0,
            total=total_steps,
            percent=0.0,
            message=self.error_message,
        )
        return self.at_combination(
            context_key,
            RuntimeExecutionObservation(contexts=tuple(runtime_observations)),
        )

    def at_combination(
        self,
        context_key: str,
        runtime_observation: RuntimeExecutionObservation,
    ) -> ExecutionStopped:
        """Attribute this stop to one compiled context with the axis's records."""
        return replace(
            self,
            failed_combination=context_key,
            runtime_observation=runtime_observation,
        )


@dataclass(frozen=True, kw_only=True)
class ExecutionFailed(ExecutionStopped):
    """A step raised while executing the axis."""

    progress_phase = AxisErrorProgressPhase
    progress_status = ErrorProgressStatus


@dataclass(frozen=True, kw_only=True)
class ExecutionCancelled(ExecutionStopped):
    """Execution was cancelled cooperatively."""

    stops_lane = True
    progress_phase = CancelledProgressPhase
    progress_status = CancelledProgressStatus
