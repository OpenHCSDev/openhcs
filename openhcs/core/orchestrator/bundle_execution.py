"""Execution of a compiled bundle for :class:`PipelineOrchestrator`."""

from __future__ import annotations

import logging
from concurrent.futures.process import BrokenProcessPool
from dataclasses import dataclass
from types import MappingProxyType
from typing import (
    Dict,
    List,
    Mapping,
    Optional,
)

from openhcs.constants.constants import (
    Backend,
    OrchestratorExecFailed,
    OrchestratorExecuting,
    OrchestratorReady,
)
from openhcs.core.artifact_store.runtime_artifact_records import (
    RuntimeArtifactBatch,
    RuntimeArtifactLocation,
    replace_runtime_artifact_payload,
)
from openhcs.core.callable.runtime_batch_executors import RuntimeBatchExecutionDomain
from openhcs.core.debug.debug_execution_policies import DebugExecutionPolicy
from openhcs.core.orchestrator.bundle_dataset_validation import (
    BundleExecutionExtras,
    BundleExecutionResults,
    BundleExecutionTargetFields,
    _dataset_artifact_batch,
    _dataset_output_owner,
    _records_with_output,
    _runtime_record_snapshot,
    actual_max_workers,
    project_execution_state,
    validate_dataset_scoped_contexts,
)
from openhcs.core.orchestrator.bundle_visualizer_lifecycle import (
    DATASET_STEP_PROGRESS_HEARTBEAT_SECONDS,
    _emit_execution_progress,
    bootstrap_execution_visualizers,
    settle_viewer_state,
    stop_execution_visualizers,
)
from openhcs.core.steps.metadata_targets import OpenHCSMetadataTarget
from openhcs.core.util.post_execute import PostExecuteHook
from openhcs.core.orchestrator.cancellation import ExecutionCancelledError
from openhcs.core.orchestrator.execution_result import (
    RuntimeContextObservation,
    RuntimeExecutionObservation,
    MergeAllRuntimeRecords,
    OmitRuntimeRecords,
)
from openhcs.core.orchestrator.worker_execution import WorkerExecutorFactory
from openhcs.core.orchestrator.worker_lanes import WorkerLaneExecutionPlan
from openhcs.core.progress.types import ProgressExecutionContext, set_progress_queue
from openhcs.core.callable.runtime_batch_contracts import RuntimeArtifactPartitionBatchRequest
from openhcs.core.artifact_store.runtime_artifact_values import RuntimeValue
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.steps.function_artifact_materialization import (
    ArtifactMaterializationTargetPlan,
)
from openhcs.core.progress.types import (
    BackgroundProgressHeartbeat,
    RunningProgressPhase,
    RunningProgressStatus,
    StartedProgressStatus,
    StepCompletedProgressPhase,
    StepStartedProgressPhase,
    SuccessProgressPhase,
    SuccessProgressStatus,
)
from openhcs.core.execution.execution_visualizer import ExecutionVisualizerABC
from openhcs.core.progress.types import ProgressQueue
from openhcs.core.context.processing_context import CompiledContext
from openhcs.core.execution.compiled_execution import CompiledRuntimeEnvironmentPlan
from openhcs.core.steps.abstract import AbstractStep


logger = logging.getLogger(__name__)


@dataclass(frozen=True, kw_only=True)
class BundleExecutionRequest(BundleExecutionTargetFields, ProgressExecutionContext):
    """Public execute-compiled-bundle call normalized into one request record."""

    max_workers: Optional[int]
    visualizer: ExecutionVisualizerABC | None
    log_file_base: Optional[str]
    progress_queue: ProgressQueue
    debug_execution_policy: DebugExecutionPolicy

    def bootstrap_visualizers(
        self,
        *,
        orchestrator: PipelineOrchestrator,
        validated: ValidatedBundleExecution,
    ) -> list[ExecutionVisualizerABC]:
        if self.visualizer is not None:
            return []
        return bootstrap_execution_visualizers(
            orchestrator=orchestrator,
            compiled_contexts=validated.compiled_contexts,
            progress_queue=validated.progress_queue,
            progress_context=validated,
        )

    @property
    def pipeline_definition(self) -> List[AbstractStep]:
        return list(self.execution_bundle.pipeline_definition)

    @property
    def compiled_contexts(self) -> Dict[str, CompiledContext]:
        return dict(self.execution_bundle.runtime_contexts)


@dataclass(frozen=True)
class ValidatedBundleExecution(ProgressExecutionContext):
    """Validated execution inputs plus defaults derived from orchestrator state."""

    pipeline_definition: List[AbstractStep]
    compiled_contexts: Dict[str, CompiledContext]
    actual_max_workers: int
    progress_queue: ProgressQueue
    runtime_environment: CompiledRuntimeEnvironmentPlan

    def worker_lane_execution_plan(
        self,
        *,
        request: BundleExecutionRequest,
        worker_assignment_plan: WorkerAssignmentPlan,
    ) -> WorkerLaneExecutionPlan:
        return WorkerLaneExecutionPlan(
            execution_id=self.execution_id,
            subject_id=self.subject_id,
            debug_execution_policy=request.debug_execution_policy,
            assignments=worker_assignment_plan,
            runtime_observation_mode=request.runtime_observation_mode,
        )


def execute_bundle_request(
    orchestrator: PipelineOrchestrator,
    request: BundleExecutionRequest,
) -> BundleExecutionResults:
    """Execute compiled contexts through the runtime worker lanes."""

    validated = validate_bundle_execution(orchestrator, request)
    if validated is None:
        return BundleExecutionResults()

    cancellation = orchestrator._execution_cancellation.begin()
    try:
        cancellation.raise_if_requested("before viewer bootstrap")
        visualizers = request.bootstrap_visualizers(
            orchestrator=orchestrator,
            validated=validated,
        )
    except BaseException:
        orchestrator._execution_cancellation.finish(cancellation)
        raise

    set_progress_queue(validated.progress_queue)
    executing_contexts = {
        context_key: context.executing()
        for context_key, context in validated.compiled_contexts.items()
    }
    try:
        orchestrator._state = OrchestratorExecuting
        logger.info(
            f"Starting execution for {len(validated.compiled_contexts)} axis values "
            f"with max_workers={validated.actual_max_workers}."
        )

        executor_resources = WorkerExecutorFactory(
            log_file_base=request.log_file_base,
            progress_queue=validated.progress_queue,
            cancellation=cancellation,
        ).create(
            runtime_environment=validated.runtime_environment,
            actual_max_workers=validated.actual_max_workers,
            prepared_worker_runner=request.prepared_worker_runner,
        )

        execution_bundle = request.execution_bundle

        execution_results = BundleExecutionResults()
        dataset_runtime_observation = RuntimeExecutionObservation()
        try:
            executor_resources.install_execution_bundle(execution_bundle)
            orchestrator._executor_resources = executor_resources
            try:
                with executor_resources.execution_context():
                    worker_assignment_plan = executor_resources.plan_worker_lanes(
                        actual_max_workers=validated.actual_max_workers,
                        execution_bundle=execution_bundle,
                        worker_assignments=execution_bundle.worker_assignments,
                    )
                    worker_lane_execution_plan = validated.worker_lane_execution_plan(
                        request=request,
                        worker_assignment_plan=worker_assignment_plan,
                    )
                    lane_results = executor_resources.run_worker_lanes(
                        pipeline_definition=validated.pipeline_definition,
                        worker_lane_execution_plan=worker_lane_execution_plan,
                        parent_contexts=executing_contexts,
                    )
                    # Lanes finish in any order; results follow the compiled axis order.
                    execution_results = BundleExecutionResults(
                        {
                            axis_id: lane_results[axis_id]
                            for axis_id in sorted(
                                lane_results, key=execution_bundle.axis_ids.index
                            )
                        }
                    )
                    if any(
                        result.stops_lane for result in execution_results.values()
                    ):
                        raise ExecutionCancelledError(
                            "Execution cancelled during worker execution"
                        )
                    cancellation.raise_if_requested("after worker execution")
                    if execution_results.is_success():
                        dataset_runtime_observation = execute_dataset_scoped_steps(
                            executing_contexts,
                            progress_queue=validated.progress_queue,
                            progress_context=validated,
                            executor_resources=(
                                executor_resources
                                if validated.actual_max_workers > 1
                                else None
                            ),
                        )
                    executor_resources.shutdown_executor()
            except BrokenProcessPool as exc:
                logger.warning(
                    "ORCHESTRATOR: Executor context exit failed due to broken process "
                    f"pool (workers were killed externally): {exc}"
                )
                if not execution_results or execution_results.is_success():
                    # A failed dataset-scoped partition/finalizer after successful axes
                    # must not become a successful pipeline without its output.
                    raise
            finally:
                executor_resources.clear_execution_bundle()
                executor_resources.release_parent_runtime_resources(execution_bundle)
                orchestrator._executor_resources = None

            if execution_results.is_success():
                PostExecuteHook.run_all(
                    executing_contexts,
                    execution_results,
                    dataset_runtime_observation,
                )
        finally:
            OpenHCSMetadataTarget.finalize_completed_dataset(
                executing_contexts,
                runtime_observations=(
                    RuntimeExecutionObservation.from_completed_outputs(
                        executing_contexts
                    ),
                ),
            )
        if execution_results.is_success():
            viewer_states_by_port = settle_viewer_state(
                visualizers,
                progress_queue=validated.progress_queue,
                progress_context=validated,
            )
        else:
            viewer_states_by_port = MappingProxyType({})
        project_execution_state(orchestrator, execution_results)
        if execution_results.is_success():
            _emit_execution_progress(
                progress_queue=validated.progress_queue,
                progress_context=validated,
                step_name="pipeline",
                phase=SuccessProgressPhase,
                status=SuccessProgressStatus,
                completed=len(validated.pipeline_definition),
                total=len(validated.pipeline_definition),
                percent=100.0,
            )
        return BundleExecutionResults(
            execution_results,
            extras=BundleExecutionExtras(
                viewer_states_by_port=viewer_states_by_port,
                runtime_observation=dataset_runtime_observation,
            ),
            executed_contexts=executing_contexts,
        )
    except ExecutionCancelledError:
        orchestrator._state = OrchestratorReady
        logger.info("Compiled bundle execution cancelled")
        raise
    except Exception as exc:
        orchestrator._state = OrchestratorExecFailed
        logger.error(f"Failed to execute compiled bundle: {exc}")
        raise
    finally:
        try:
            stop_execution_visualizers(visualizers)
        finally:
            try:
                set_progress_queue(None)
            finally:
                orchestrator._execution_cancellation.finish(cancellation)


def validate_bundle_execution(
    orchestrator: PipelineOrchestrator,
    request: BundleExecutionRequest,
) -> ValidatedBundleExecution | None:
    """Validate execute-compiled-bundle invariants before worker setup."""

    pipeline_definition = request.pipeline_definition
    compiled_contexts = request.compiled_contexts
    if not orchestrator.is_initialized():
        raise RuntimeError("Orchestrator must be initialized before executing.")
    if not pipeline_definition:
        raise ValueError("A valid (stateless) pipeline definition must be provided.")
    if not compiled_contexts:
        logger.warning("No compiled contexts provided for execution.")
        return None
    dataset_step_indexes = validate_dataset_scoped_contexts(compiled_contexts)
    if (
        dataset_step_indexes
        and request.runtime_observation_mode is OmitRuntimeRecords
    ):
        raise ValueError(
            "Dataset-scoped FunctionSteps require a runtime observation mode "
            "that returns records, so compiled artifact inputs are available "
            "after worker execution."
        )
    runtime_environment = request.execution_bundle.runtime_environment
    return ValidatedBundleExecution(
        execution_id=request.execution_id,
        subject_id=request.subject_id,
        pipeline_definition=pipeline_definition,
        compiled_contexts=compiled_contexts,
        actual_max_workers=actual_max_workers(
            request.execution_bundle,
            request.max_workers,
        ),
        progress_queue=request.progress_queue,
        runtime_environment=runtime_environment,
    )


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
