from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType
from typing import Mapping

from openhcs.constants.constants import Backend
from openhcs.core.artifact_store.runtime_artifact_batch import (
    RuntimeArtifactBatch,
    replace_runtime_artifact_payload,
)
from openhcs.core.artifact_store.runtime_artifact_records import RuntimeArtifactLocation
from openhcs.core.artifact_store.runtime_artifact_values import RuntimeValue
from openhcs.core.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from openhcs.core.callable.runtime_batch_executors import RuntimeBatchExecutionDomain
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.orchestrator.bundle_dataset_validation import validate_dataset_scoped_contexts
from openhcs.core.orchestrator.bundle_execution_results import (
    _dataset_artifact_batch,
    _dataset_output_owner,
    _records_with_output,
    _runtime_record_snapshot,
)
from openhcs.core.orchestrator.bundle_visualizer_lifecycle import (
    DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS,
    _emit_execution_progress,
)
from openhcs.core.orchestrator.execution_result import (
    MergeAllRuntimeRecords,
    RuntimeContextObservation,
    RuntimeExecutionObservation,
)
from openhcs.core.progress.types import (
    BackgroundProgressHeartbeat,
    ProgressExecutionContext,
    ProgressQueue,
    RunningProgressPhase,
    RunningProgressStatus,
    StartedProgressStatus,
    StepCompletedProgressPhase,
    StepStartedProgressPhase,
    SuccessProgressStatus,
)
from openhcs.core.steps.function_artifact_materialization import ArtifactMaterializationTargetPlan
from openhcs.core.steps.metadata_targets import OpenHCSMetadataTarget


def execute_dataset_scoped_steps(
    executing_contexts: Mapping[str, ExecutingContext],
    *,
    progress_queue: ProgressQueue,
    progress_context: ProgressExecutionContext,
    heartbeat_interval_seconds: float = DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS,
    executor_resources: WorkerExecutorResources | None = None,
) -> RuntimeExecutionObservation:
    """Invoke dataset-scoped FunctionSteps once from merged runtime records."""

    observation_cursors = {
        context_key: context.runtime_value_store.observation_cursor()
        for context_key, context in executing_contexts.items()
    }
    dataset_step_indexes = validate_dataset_scoped_contexts(executing_contexts)
    total_steps = max(next(iter(executing_contexts.values())).step_plans) + 1
    records_by_axis = _runtime_record_snapshot(executing_contexts)
    observations_by_context = {key: [] for key in executing_contexts}
    for step_index in dataset_step_indexes:
        owner_context, owner_plan = _dataset_output_owner(
            executing_contexts,
            step_index,
        )
        with (
            owner_context.runtime_step_scope(),
            _DatasetStepProgressHeartbeat(
                progress_queue=progress_queue,
                progress_context=progress_context,
                step_index=step_index,
                step_name=owner_plan.step_name,
                total_steps=total_steps,
                interval_seconds=heartbeat_interval_seconds,
            ),
        ):
            owner_invocations = (
                owner_plan.compiled_function_pattern.default_group.invocations
            )
            for invocation_position, owner_invocation in enumerate(owner_invocations):
                contract = owner_invocation.contract
                output_plans = tuple(
                    owner_invocation.select_outputs(
                        owner_plan.artifact_outputs
                    ).values()
                )
                (output_plan,) = output_plans
                resolved_output_plan = output_plan.for_group(
                    output_plan.require_single_group_key()
                )
                batch = _dataset_artifact_batch(
                    executing_contexts=executing_contexts,
                    step_index=step_index,
                    invocation_position=invocation_position,
                    contract=contract,
                    records_by_axis=records_by_axis,
                    source_binding_plan=owner_plan.source_binding_plan,
                    source_image_set_identity_policy=(
                        owner_context.source_image_set_identity_policy
                    ),
                )
                kwargs = owner_invocation.kwargs_dict
                batch_parameter = RuntimeArtifactBatch.require_parameter_name()
                runtime_kwargs: dict[str, object] = {batch_parameter: batch}
                context_parameter = owner_invocation.contract.runtime_context_parameter
                if context_parameter is not None:
                    runtime_kwargs[context_parameter] = owner_context
                conflicting_parameters = kwargs.keys() & runtime_kwargs.keys()
                if conflicting_parameters:
                    raise ValueError(
                        f"Dataset-scoped callable "
                        f"{owner_invocation.contract.function_name!r} cannot provide "
                        "runtime-owned kwargs "
                        f"{tuple(sorted(conflicting_parameters))!r}."
                    )
                runtime_callable = contract.resolve_runtime_callable()
                partition_executor = contract.runtime_batch_executor(
                    RuntimeBatchExecutionDomain.ARTIFACT_PARTITIONS
                )
                if partition_executor is not None and executor_resources is not None:
                    result = partition_executor(
                        RuntimeArtifactPartitionBatchRequest.from_contract(
                            contract,
                            artifact_batch=batch,
                            kwargs=kwargs,
                            runtime_context=(
                                owner_context if context_parameter is not None else None
                            ),
                            map_partition_invocations=(
                                executor_resources.map_partition_invocations
                            ),
                        )
                    )
                else:
                    result = runtime_callable(**kwargs, **runtime_kwargs)
                owner_axis_id = owner_context.require_axis_id()
                runtime_value = RuntimeValue.normalize(
                    resolved_output_plan,
                    result,
                    axis_id=owner_axis_id,
                )
                location = RuntimeArtifactLocation(
                    path=resolved_output_plan.path,
                    backend=Backend.MEMORY.value,
                )
                record = owner_context.runtime_value_store.replace(
                    runtime_value,
                    path=location.path,
                    backend=location.backend,
                )
                replace_runtime_artifact_payload(
                    owner_context.filemanager,
                    runtime_value.data,
                    location,
                )
                records_by_axis = _records_with_output(records_by_axis, record)

            materializations = ArtifactMaterializationTargetPlan.materialize(
                owner_context,
                owner_plan.require_function_execution_ready(),
            )
            projection_entries = OpenHCSMetadataTarget.observe_for_step(
                owner_context,
                owner_plan.require_function_execution_ready(),
                artifact_materializations=materializations,
            )
            owner_context_key = next(
                key
                for key, context in executing_contexts.items()
                if context is owner_context
            )
            observation = StepExecutionObservation.combine(
                (
                    StepExecutionObservation.combine(
                        item.observation(owner_plan, owner_context)
                        for item in materializations
                    ),
                    StepExecutionObservation(
                        materialized_locations_by_address=MappingProxyType({}),
                        source_projection_entries_by_target=projection_entries,
                    ),
                )
            )
            owner_context.record_completed_step_outputs(observation)
            observations_by_context[owner_context_key].append(observation)
        _emit_execution_progress(
            progress_queue=progress_queue,
            progress_context=progress_context,
            step_name=owner_plan.step_name,
            phase=StepCompletedProgressPhase,
            status=SuccessProgressStatus,
            completed=step_index + 1,
            total=total_steps,
            percent=((step_index + 1) / total_steps) * 100.0,
        )

    return RuntimeExecutionObservation(
        contexts=tuple(
            RuntimeContextObservation.from_context(
                context_key=context_key,
                context=context,
                records=records,
                runtime_observation_mode=MergeAllRuntimeRecords,
                outputs=StepExecutionObservation.combine(
                    observations_by_context[context_key]
                ),
            )
            for context_key, context in executing_contexts.items()
            if (
                records := context.runtime_value_store.observed_values_after(
                    observation_cursors[context_key]
                )
            )
        )
    )


@dataclass(kw_only=True)
class _DatasetStepProgressHeartbeat(BackgroundProgressHeartbeat):
    """Keep one compiler-owned dataset-scoped step visible while it is executing."""

    progress_queue: ProgressQueue
    progress_context: ProgressExecutionContext
    step_index: int
    step_name: str
    total_steps: int
    interval_seconds: float = DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS

    def _on_enter(self) -> None:
        self._emit(StepStartedProgressPhase, StartedProgressStatus)

    def _on_tick(self) -> None:
        self._emit(RunningProgressPhase, RunningProgressStatus)

    def _emit(self, phase: type[ProgressPhase], status: type[ProgressStatus]) -> None:
        _emit_execution_progress(
            progress_queue=self.progress_queue,
            progress_context=self.progress_context,
            step_name=self.step_name,
            phase=phase,
            status=status,
            completed=self.step_index,
            total=self.total_steps,
            percent=(self.step_index / self.total_steps) * 100.0,
        )
