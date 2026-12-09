"""Execution of a compiled bundle for :class:`PipelineOrchestrator`."""

from __future__ import annotations

import logging
from concurrent.futures.process import BrokenProcessPool
from dataclasses import dataclass
from types import MappingProxyType
from typing import (
    Dict,
    List,
    Optional,
)

from openhcs.core.debug.debug_execution_policies import DebugExecutionPolicy
from openhcs.core.execution.orchestrator_states import (
    OrchestratorExecFailed,
    OrchestratorExecuting,
    OrchestratorReady,
)
from openhcs.core.orchestrator.bundle_dataset_validation import validate_dataset_scoped_contexts
from openhcs.core.orchestrator.bundle_execution_results import (
    BundleExecutionExtras,
    BundleExecutionResults,
    BundleExecutionTargetFields,
    actual_max_workers,
    project_execution_state,
)
from openhcs.core.orchestrator.bundle_visualizer_lifecycle import (
    _emit_execution_progress,
    bootstrap_execution_visualizers,
    settle_viewer_state,
    stop_execution_visualizers,
)
from openhcs.core.orchestrator.dataset_step_execution import execute_dataset_scoped_steps
from openhcs.core.steps.metadata_targets import OpenHCSMetadataTarget
from openhcs.core.util.post_execute import PostExecuteHook
from openhcs.core.orchestrator.cancellation import ExecutionCancelledError
from openhcs.core.orchestrator.execution_result import (
    RuntimeExecutionObservation,
    OmitRuntimeRecords,
)
from openhcs.core.orchestrator.worker_execution import WorkerExecutorFactory
from openhcs.core.orchestrator.worker_lanes import WorkerLaneExecutionPlan
from openhcs.core.progress.types import ProgressExecutionContext, set_progress_queue
from openhcs.core.progress.types import (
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
