from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import ClassVar, Mapping, Optional

from openhcs.constants.constants import (
    Backend,
    OrchestratorCompleted,
    OrchestratorExecFailed,
)
from openhcs.core.artifact_store.runtime_artifact_records import (
    RuntimeArtifactBatch,
    RuntimeArtifactLocation,
    RuntimeArtifactQuery,
)
from openhcs.core.artifacts.kinds import SpecialArtifactType
from openhcs.core.context.processing_context import CompiledContext
from openhcs.core.execution.compiled_execution import CompiledExecutionBundle
from openhcs.core.orchestrator.execution_result import (
    ExecutionResult,
    RuntimeExecutionObservation,
    RuntimeObservationMode,
)
from openhcs.core.orchestrator.fork_worker_lane_runners import PreparedForkWorkerLaneRunner
from openhcs.core.pipeline.funcstep_contract_validator import FuncStepContractValidator
from openhcs.runtime.viewer.viewer_contract_types import ViewerControlResponse


@dataclass(frozen=True)
class BundleExecutionExtras:
    """Diagnostics captured at the parent-owned execution boundary."""

    EXECUTION_RECORD_KEY: ClassVar[str] = "bundle_execution_extras"
    RESULTS_SUMMARY_KEY: ClassVar[str] = "viewer_states_by_port"

    viewer_states_by_port: Mapping[int, ViewerControlResponse]
    runtime_observation: RuntimeExecutionObservation = field(
        default_factory=RuntimeExecutionObservation
    )


class BundleExecutionResults(dict[str, ExecutionResult]):
    """Axis results plus parent-owned diagnostics from one compiled execution.

    ``executed_contexts`` are the parent's execution contexts, holding the
    runtime records merged back from the workers.
    """

    def __init__(
        self,
        results: Mapping[str, ExecutionResult] | None = None,
        *,
        extras: BundleExecutionExtras | None = None,
        executed_contexts: Mapping[str, ExecutingContext] | None = None,
    ) -> None:
        super().__init__(results or {})
        self.extras = extras or BundleExecutionExtras(
            viewer_states_by_port=MappingProxyType({})
        )
        self.executed_contexts = MappingProxyType(dict(executed_contexts or {}))

    def _failure_lines(self) -> list[str]:
        failures: list[str] = []
        for axis_id, result in self.items():
            result.collect_failure_line(axis_id, failures)
        return failures

    def is_success(self) -> bool:
        """Whether every returned axis completed successfully."""
        return not self._failure_lines()

    def require_success(self) -> None:
        """Reject failed axes at terminal boundaries without dropping their outputs."""
        failures = self._failure_lines()
        if failures:
            raise RuntimeError("Unsuccessful execution axes: " + "; ".join(failures))

    @property
    def runtime_observations(self) -> tuple[RuntimeExecutionObservation, ...]:
        return (
            *tuple(result.runtime_observation for result in self.values()),
            self.extras.runtime_observation,
        )


@dataclass(frozen=True, kw_only=True)
class BundleExecutionTargetFields:
    """Shared compiled bundle, observation mode, and optional fork worker runner."""

    execution_bundle: CompiledExecutionBundle
    runtime_observation_mode: type[RuntimeObservationMode]
    prepared_worker_runner: PreparedForkWorkerLaneRunner | None = None


def validate_dataset_scoped_contexts(
    compiled_contexts: Mapping[str, CompiledContext],
) -> tuple[int, ...]:
    """Validate dataset-scoped lifecycle invariants shared by compilation contexts."""

    memberships = {
        context_key: tuple(
            step_index
            for step_index, step_plan in sorted(context.step_plans.items())
            if step_plan.execution_scope.is_plate
        )
        for context_key, context in compiled_contexts.items()
    }
    distinct_memberships = frozenset(memberships.values())
    if len(distinct_memberships) != 1:
        raise ValueError(
            "Dataset-scoped step membership drifted between compiled contexts: "
            f"{memberships!r}."
        )
    (dataset_step_indexes,) = distinct_memberships
    if not dataset_step_indexes:
        return ()

    first_dataset_index = dataset_step_indexes[0]
    axis_successors = {
        context_key: tuple(
            step_plan.step_name
            for step_index, step_plan in sorted(context.step_plans.items())
            if step_index > first_dataset_index
            and step_plan.execution_scope.is_axis
        )
        for context_key, context in compiled_contexts.items()
    }
    contexts_with_axis_successors = {
        context_key: successors
        for context_key, successors in axis_successors.items()
        if successors
    }
    if contexts_with_axis_successors:
        raise ValueError(
            "Dataset-scoped FunctionSteps must be terminal; axis-scoped successors "
            "are not executable after dataset-scoped processing: "
            f"{contexts_with_axis_successors!r}."
        )

    for step_index in dataset_step_indexes:
        baseline_invocations: tuple[CompiledFunctionInvocation, ...] | None = None
        baseline_source_binding_plan: CompiledSourceBindingPlan | None = None
        metadata_owners = 0
        for context_key, context in compiled_contexts.items():
            step_plan = context.step_plans[step_index]
            _validate_dataset_step_plan(step_plan)
            invocations = step_plan.compiled_function_pattern.default_group.invocations
            if baseline_invocations is None:
                baseline_invocations = invocations
                baseline_source_binding_plan = step_plan.source_binding_plan
            else:
                if invocations != baseline_invocations:
                    raise ValueError(
                        "Dataset-scoped compiled invocations drifted between contexts "
                        f"for step {step_index} ({step_plan.step_name!r}); context "
                        f"{context_key!r} differs."
                    )
                if step_plan.source_binding_plan != baseline_source_binding_plan:
                    raise ValueError(
                        "Dataset-scoped source-binding plan drifted between contexts "
                        f"for step {step_index} ({step_plan.step_name!r}); context "
                        f"{context_key!r} differs."
                    )
            if step_plan.create_openhcs_metadata:
                metadata_owners += 1
        if metadata_owners != 1:
            raise ValueError(
                f"Dataset-scoped step {step_index} requires exactly one "
                f"metadata-writer output owner, got {metadata_owners}."
            )
    return dataset_step_indexes


def _validate_dataset_step_plan(step_plan: CompiledStepPlan) -> None:
    pattern = step_plan.compiled_function_pattern
    if pattern is None:
        raise ValueError(
            f"Dataset-scoped step {step_plan.step_name!r} has no compiled pattern."
        )
    if pattern.is_grouped or len(pattern.groups) != 1:
        raise ValueError(
            f"Dataset-scoped step {step_plan.step_name!r} must use one default group."
        )
    FuncStepContractValidator.validate_compiled_step_plan(step_plan)
    for invocation in pattern.default_group.invocations:
        _validate_dataset_invocation(invocation, step_plan)


def _validate_dataset_invocation(
    invocation: CompiledFunctionInvocation,
    step_plan: CompiledStepPlan,
) -> None:
    contract = invocation.contract
    FuncStepContractValidator.validate_dataset_callable_contracts(
        (contract,),
        step_plan.step_name,
    )
    if invocation.runtime_parameter_bindings:
        raise ValueError(
            f"Dataset-scoped callable {contract.function_name!r} cannot declare "
            "axis runtime parameter bindings."
        )
    declared_outputs = tuple(contract.artifact_outputs)
    if (
        len(declared_outputs) != 1
        or declared_outputs[0].artifact_type is not SpecialArtifactType
    ):
        raise ValueError(
            f"Dataset-scoped callable {contract.function_name!r} must declare "
            "exactly one SpecialArtifactType output."
        )

    declared_input_refs = contract.artifact_inputs.ref_set()
    selected_input_refs = tuple(
        edge.spec.ref() for edge in invocation.artifact_input_edges
    )
    undeclared_input_refs = tuple(
        ref for ref in selected_input_refs if ref not in declared_input_refs
    )
    missing_required_input_refs = tuple(
        spec.ref()
        for spec in contract.artifact_inputs
        if spec.required and spec.ref() not in selected_input_refs
    )
    if undeclared_input_refs or missing_required_input_refs:
        raise ValueError(
            f"Dataset-scoped invocation {invocation.key!r} artifact input refs drifted "
            f"from its module contract; undeclared={undeclared_input_refs!r}, "
            f"missing_required={missing_required_input_refs!r}."
        )

    invocation.select_inputs(step_plan.artifact_inputs)
    selected_output_refs = tuple(
        plan.ref() for plan in invocation.artifact_output_plans
    )
    expected_output_refs = tuple(spec.ref() for spec in declared_outputs)
    if selected_output_refs != expected_output_refs:
        raise ValueError(
            f"Dataset-scoped invocation {invocation.key!r} compiled outputs drifted "
            f"from declarations; expected={expected_output_refs!r}, "
            f"actual={selected_output_refs!r}."
        )


def _runtime_record_snapshot(
    executing_contexts: Mapping[str, ExecutingContext],
) -> Mapping[str, tuple[StoredRuntimeValue, ...]]:
    records: OrderedDict[
        str,
        OrderedDict[tuple[object, RuntimeArtifactLocation], StoredRuntimeValue],
    ] = OrderedDict()
    for context in executing_contexts.values():
        for record in context.runtime_value_store.values():
            axis_id = record.key.scope.axis_id
            records.setdefault(axis_id, OrderedDict()).setdefault(
                (record.key, record.location),
                record,
            )
    return MappingProxyType(
        {
            axis_id: tuple(axis_records.values())
            for axis_id, axis_records in records.items()
        }
    )


def _dataset_output_owner(
    executing_contexts: Mapping[str, ExecutingContext],
    step_index: int,
) -> tuple[ExecutingContext, CompiledStepPlan]:
    owners = tuple(
        (context, context.step_plans[step_index])
        for context in executing_contexts.values()
        if context.step_plans[step_index].owns_runtime_outputs
    )
    if len(owners) != 1:
        raise ValueError(
            f"Dataset-scoped step {step_index} requires exactly one output owner, "
            f"got {len(owners)}."
        )
    return owners[0]


def _dataset_artifact_batch(
    *,
    executing_contexts: Mapping[str, ExecutingContext],
    step_index: int,
    invocation_position: int,
    contract: CallableContract,
    records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
    source_binding_plan: CompiledSourceBindingPlan,
    source_image_set_identity_policy: SourceImageSetIdentityPolicy,
) -> RuntimeArtifactBatch:
    selected: OrderedDict[
        str,
        OrderedDict[tuple[object, RuntimeArtifactLocation], StoredRuntimeValue],
    ] = OrderedDict()
    for context in executing_contexts.values():
        selected.setdefault(context.require_axis_id(), OrderedDict())

    for input_spec in contract.artifact_inputs:
        selected_for_spec = 0
        for context in executing_contexts.values():
            axis_id = context.require_axis_id()
            step_plan = context.step_plans[step_index]
            invocation = step_plan.compiled_function_pattern.default_group.invocations[
                invocation_position
            ]
            selected_input_edges = {
                edge.spec.ref(): edge
                for edge in invocation.select_inputs(step_plan.artifact_inputs).values()
                if edge.reads_stored_records
            }
            input_ref = input_spec.ref()
            if input_ref not in selected_input_edges:
                continue
            input_edge = selected_input_edges[input_ref]
            matches = RuntimeArtifactQuery.records_for_input_edge(
                input_edge,
                records_by_axis.get(axis_id, ()),
                axis_id=axis_id,
                backend=Backend.MEMORY.value,
            )
            for record in matches:
                selected[axis_id].setdefault(
                    (record.key, record.location),
                    record,
                )
            selected_for_spec += len(matches)
        if input_spec.required and selected_for_spec == 0:
            raise ValueError(
                f"Dataset-scoped callable {contract.function_name!r} is missing required "
                f"input {input_spec.artifact_type.value}:"
                f"{input_spec.name!r}."
            )

    return RuntimeArtifactBatch(
        input_specs=contract.artifact_inputs,
        records_by_axis={
            axis_id: tuple(axis_records.values())
            for axis_id, axis_records in selected.items()
        },
        source_binding_plan=source_binding_plan,
        source_image_set_identity_policy=source_image_set_identity_policy,
    )


def _records_with_output(
    records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]],
    record: StoredRuntimeValue,
) -> Mapping[str, tuple[StoredRuntimeValue, ...]]:
    updated = OrderedDict(records_by_axis)
    axis_id = record.key.scope.axis_id
    existing = OrderedDict(
        ((item.key, item.location), item) for item in updated.get(axis_id, ())
    )
    existing[(record.key, record.location)] = record
    updated[axis_id] = tuple(existing.values())
    return MappingProxyType(dict(updated))


def actual_max_workers(
    execution_bundle: CompiledExecutionBundle,
    max_workers: Optional[int],
) -> int:
    """Resolve execution capacity from the compiled lane assignment plan."""

    active_lane_count = sum(
        bool(axis_ids) for axis_ids in execution_bundle.worker_assignments.values()
    )
    if not active_lane_count:
        active_lane_count = min(
            len(execution_bundle.axis_ids),
            execution_bundle.runtime_environment.configured_num_workers,
        )
    requested_workers = max_workers if max_workers is not None else active_lane_count
    return max(min(requested_workers, active_lane_count), 1)


def project_execution_state(
    orchestrator: PipelineOrchestrator,
    execution_results: BundleExecutionResults,
) -> None:
    """Project worker-lane results back into orchestrator lifecycle state."""

    if execution_results.is_success():
        orchestrator._state = OrchestratorCompleted
    else:
        orchestrator._state = OrchestratorExecFailed
