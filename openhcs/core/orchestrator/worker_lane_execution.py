from __future__ import annotations

import logging
import pickle
from dataclasses import dataclass
from typing import Any, Dict, Iterable, List, Mapping

from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.execution.step_plan_components import FrameworkDeviceAssignment
from openhcs.core.orchestrator.cancellation import (
    ExecutionCancellationSignal,
    ExecutionCancelledError,
)
from openhcs.core.orchestrator.execution_result import (
    ExecutionCancelled,
    ExecutionFailed,
    ExecutionSucceeded,
    MergeAllRuntimeRecords,
    RuntimeContextObservation,
    RuntimeExecutionObservation,
    RuntimeObservationMode,
)
from openhcs.core.orchestrator.worker_commands import AnsweredWorkerCommand
from openhcs.core.orchestrator.worker_lanes import (
    ForkInheritedWorkerExecutionState,
    WorkerLaneExecutionContext,
)
from openhcs.core.orchestrator.worker_profiling import CProfileWorkerProfilingPolicy
from openhcs.core.payload.runtime_profile import RuntimeProfileLogger
from openhcs.core.progress.live_measurements import LiveMeasurementProgressPayload
from openhcs.core.progress.runtime_artifacts import RuntimeArtifactProgressPayload
from openhcs.core.progress.types import (
    AxisCompletedProgressPhase,
    AxisStartedProgressPhase,
    ProgressContextPayload,
    StartedProgressStatus,
    StepCompletedProgressPhase,
    StepStartedProgressPhase,
    SuccessProgressStatus,
)
from openhcs.core.steps.function_artifact_materialization import preview_reused_step_outputs

logger = logging.getLogger(__name__)


PIPELINE_PROGRESS_STEP_NAME = "pipeline"


def _runtime_observation_progress_context(
    records: tuple[StoredRuntimeValue, ...],
    *,
    materialized_locations_by_address: Mapping[
        RuntimeArtifactAddress, tuple[RuntimeArtifactLocation, ...]
    ],
) -> dict | None:
    """Project one RuntimeValueStore observation delta through owned payloads."""

    return ProgressContextPayload.context_of(
        RuntimeArtifactProgressPayload.from_records(records),
        LiveMeasurementProgressPayload.from_records(
            records,
            materialized_locations_by_address=materialized_locations_by_address,
        ),
    )


def _configure_worker_logging(log_file_base: str) -> None:
    """Configure worker-process logging under the parent execution log prefix."""

    import logging
    import os
    import time

    worker_pid = os.getpid()
    worker_timestamp = int(time.time() * 1000000)
    worker_id = f"{worker_pid}_{worker_timestamp}"
    worker_log_file = f"{log_file_base}_worker_{worker_id}.log"

    root_logger = logging.getLogger()
    for handler in tuple(root_logger.handlers):
        root_logger.removeHandler(handler)
        handler.close()

    file_handler = logging.FileHandler(worker_log_file, encoding="utf-8")
    file_handler.setFormatter(
        logging.Formatter("%(asctime)s - %(name)s - %(levelname)s - %(message)s")
    )
    root_logger.addHandler(file_handler)
    root_logger.setLevel(logging.INFO)

    logging.getLogger("openhcs").setLevel(logging.INFO)


@dataclass(frozen=True)
class ExecuteInheritedLane(AnsweredWorkerCommand):
    """Execute one lane against the execution bundle this process holds."""

    lane_axis_context_keys: list[tuple[str, list[str]]]
    lane_context: WorkerLaneExecutionContext
    runtime_observation_mode: type[RuntimeObservationMode]

    def run(self, connection: Any) -> Dict[str, ExecutionResult]:
        execution_bundle = ForkInheritedWorkerExecutionState.require_current()
        return execute_worker_lane(
            pipeline_definition=list(execution_bundle.pipeline_definition),
            lane_axis_contexts=ForkInheritedWorkerExecutionState.resolve_lane_contexts(
                self.lane_axis_context_keys
            ),
            lane_context=self.lane_context,
            runtime_observation_mode=self.runtime_observation_mode,
        )


@dataclass(frozen=True)
class ExecuteShippedLane(ExecuteInheritedLane):
    """Install a pickled execution bundle, then execute one lane against it."""

    bundle_payload: bytes
    log_file_base: str | None

    def run(self, connection: Any) -> Dict[str, ExecutionResult]:
        if self.log_file_base is not None:
            _configure_worker_logging(self.log_file_base)
        ForkInheritedWorkerExecutionState.install(pickle.loads(self.bundle_payload))
        return ExecuteInheritedLane.run(self, connection)


def _execute_axis_with_sequential_combinations(
    pipeline_definition: List[AbstractStep],
    axis_contexts: TransportAxisContexts,
    lane_context: WorkerLaneExecutionContext,
    runtime_observation_mode: type[RuntimeObservationMode],
    cancellation: ExecutionCancellationSignal | None = None,
    release_axis_resources: bool = True,
) -> ExecutionResult:
    """Execute all sequential combinations for a single axis in order."""

    if not axis_contexts:
        raise ValueError(
            "axis_contexts cannot be empty - this indicates a bug in the caller"
        )

    _, first_context = axis_contexts[0]
    axis_id = first_context.axis_id
    total_steps = len(pipeline_definition)
    completed_axis_steps = _completed_axis_step_count(first_context, total_steps)

    lane_context.emit(
        axis_id=axis_id,
        step_name=PIPELINE_PROGRESS_STEP_NAME,
        phase=AxisStartedProgressPhase,
        status=StartedProgressStatus,
        completed=0,
        total=total_steps,
        percent=0.0,
    )

    runtime_observations: list[RuntimeContextObservation] = []
    for context_key, compiled_context in axis_contexts:
        if cancellation is not None:
            try:
                cancellation.raise_if_requested(f"before context {context_key}")
            except ExecutionCancelledError as exc:
                return ExecutionCancelled(
                    axis_id=axis_id,
                    error_message=str(exc),
                    runtime_observation=RuntimeExecutionObservation(
                        contexts=tuple(runtime_observations),
                    ),
                )
        context = compiled_context.executing(lane_context)
        try:
            result = _execute_single_axis_static(
                pipeline_definition,
                context,
                lane_context,
                context_key=context_key,
                cancellation=cancellation,
                runtime_observation_mode=runtime_observation_mode,
            )
            observation = RuntimeContextObservation.from_context(
                context_key=context_key,
                context=context,
                records=tuple(context.runtime_value_store.observed_values),
                runtime_observation_mode=runtime_observation_mode,
                outputs=StepExecutionObservation.combine(
                    item.outputs for item in result.runtime_observation.contexts
                ),
            )
        finally:
            # Required records and table projections now belong to the
            # observation. This execution ends here: release its image cache
            # and records now instead of waiting for the context to be collected.
            context.release_execution_image_cache()
            if release_axis_resources:
                _release_runtime_resources((context,), owner=f"axis {axis_id}")
            context.runtime_value_store.clear()
        if observation.records or not observation.outputs.is_empty:
            runtime_observations.append(observation)

        stopped = result.stopped_for_combination(
            context_key,
            runtime_observations,
        )
        if stopped is not None:
            logger.error(
                f"🔄 WORKER: Combination {context_key} failed for axis {axis_id}"
            )
            lane_context.emit(
                axis_id=axis_id,
                step_name=PIPELINE_PROGRESS_STEP_NAME,
                phase=stopped.progress_phase,
                status=stopped.progress_status,
                completed=0,
                total=total_steps,
                percent=0.0,
                message=stopped.error_message,
            )
            return stopped

    lane_context.emit(
        axis_id=axis_id,
        step_name=PIPELINE_PROGRESS_STEP_NAME,
        phase=AxisCompletedProgressPhase,
        status=SuccessProgressStatus,
        completed=completed_axis_steps,
        total=total_steps,
        percent=(completed_axis_steps / total_steps) * 100.0,
    )
    return ExecutionSucceeded(
        axis_id=axis_id,
        runtime_observation=RuntimeExecutionObservation(
            contexts=tuple(runtime_observations),
        ),
    )


def _release_runtime_resources(
    contexts: Iterable[CompiledContext],
    *,
    owner: str,
) -> None:
    """Attempt every independent teardown stage at its process ownership boundary."""

    from polystore.base import reset_memory_backend

    context_values = tuple(contexts)
    try:
        reset_memory_backend()
    except Exception as cleanup_error:
        logger.warning(
            "Failed to reset the memory backend after %s: %s",
            owner,
            cleanup_error,
        )
    try:
        FrameworkDeviceAssignment.merge(
            tuple(
                step_plan.device_assignment
                for context in context_values
                for step_plan in context.step_plans.values()
            )
        ).cleanup_loaded()
    except Exception as cleanup_error:
        logger.warning(
            "Failed to cleanup the compiled GPU footprint after %s: %s",
            owner,
            cleanup_error,
        )


def _completed_axis_step_count(
    context: CompiledContext,
    total_steps: int,
) -> int:
    """Return the pipeline position where terminal dataset-scoped processing begins."""

    return min(
        (
            step_index
            for step_index, step_plan in context.step_plans.items()
            if step_plan.execution_scope.is_plate
        ),
        default=total_steps,
    )


def _execute_single_axis_static(
    pipeline_definition: List[AbstractStep],
    context: ExecutingContext,
    lane_context: WorkerLaneExecutionContext,
    *,
    context_key: str,
    cancellation: ExecutionCancellationSignal | None = None,
    runtime_observation_mode: type[RuntimeObservationMode] = MergeAllRuntimeRecords,
) -> ExecutionResult:
    """Execute one compiled axis context against the compiled pipeline."""

    axis_id = context.axis_id
    total_steps = len(pipeline_definition)

    if not pipeline_definition:
        error_msg = f"Empty pipeline_definition for axis {axis_id}"
        logger.error(error_msg)
        raise RuntimeError(error_msg)

    runtime_value_store = context.runtime_value_store
    # Full-value observations, debug replay and viewer histories own their
    # original retention contract. Ordinary execution can retire dead inputs
    # only after the step's output/progress consumers have completed.
    release_consumed = (
        runtime_observation_mode.handle_execute_single_axis_static(lane_context, context)
    )
    checkpoint_refs = (
        frozenset(
            output.ref().for_plan_type(ArtifactInputPlan)
            for plan in context.step_plans.values()
            if plan.requires_main_flow_checkpoint(context.step_plans)
            for output in plan.artifact_outputs.values()
        )
        if release_consumed
        else frozenset()
    )

    try:
        for step_index, step in enumerate(pipeline_definition):
            if cancellation is not None:
                cancellation.raise_if_requested(f"before step {step_index + 1}")
            step_plan = context.step_plans[step_index]
            compiled_pattern = step_plan.compiled_function_pattern
            if (
                compiled_pattern is not None
                and compiled_pattern.execution_scope.is_plate
            ):
                continue
            step_name = step_plan.step_name
            if not lane_context.debug_execution_policy.should_execute_step(step_index):
                if lane_context.debug_execution_policy.should_reuse_step_outputs(
                    step_index
                ):
                    observation_cursor = runtime_value_store.observation_cursor()
                    lane_context.debug_execution_policy.prepare_reused_step_outputs(
                        step_index=step_index,
                        step_name=step_name,
                        step_scope_id=step_plan.step_scope_id,
                        context=context,
                        artifact_outputs=step_plan.artifact_outputs,
                    )
                    observed_records = runtime_value_store.observed_values_after(
                        observation_cursor
                    )
                    reused_outputs = preview_reused_step_outputs(
                        step_plan,
                        context,
                        observed_records,
                    )
                    runtime_progress_context = _runtime_observation_progress_context(
                        observed_records,
                        materialized_locations_by_address=reused_outputs.materialized_locations_by_address,
                    )
                    context.record_completed_step_outputs(reused_outputs)
                    lane_context.emit(
                        axis_id=axis_id,
                        step_name=step_name,
                        phase=StepCompletedProgressPhase,
                        status=SuccessProgressStatus,
                        completed=step_index + 1,
                        total=total_steps,
                        percent=((step_index + 1) / total_steps) * 100.0,
                        message="Reused warm debug artifacts",
                        context=runtime_progress_context,
                    )
                continue

            lane_context.emit(
                axis_id=axis_id,
                step_name=step_name,
                phase=StepStartedProgressPhase,
                status=StartedProgressStatus,
                completed=step_index,
                total=total_steps,
                percent=(step_index / total_steps) * 100.0,
            )

            observation_cursor = runtime_value_store.observation_cursor()
            step_observation = step.process(context, step_index)
            context.record_completed_step_outputs(step_observation)
            observed_records = runtime_value_store.observed_values_after(
                observation_cursor
            )
            runtime_progress_context = _runtime_observation_progress_context(
                observed_records,
                materialized_locations_by_address=step_observation.materialized_locations_by_address,
            )

            lane_context.emit(
                axis_id=axis_id,
                step_name=step_name,
                phase=StepCompletedProgressPhase,
                status=SuccessProgressStatus,
                completed=step_index + 1,
                total=total_steps,
                percent=((step_index + 1) / total_steps) * 100.0,
                context=runtime_progress_context,
            )
            if lane_context.debug_execution_policy.step_stop_strategy().should_stop_after_step(
                step_index=step_index,
                step_name=step_name,
            ):
                break
            del observed_records
            if release_consumed:
                step_plan.release_unconsumed_values(
                    runtime_value_store,
                    checkpoint_refs,
                    runtime_observation_mode,
                    context,
                )

    except ExecutionCancelledError as exc:
        return ExecutionCancelled(
            axis_id=axis_id,
            error_message=str(exc),
            runtime_observation=RuntimeExecutionObservation.from_completed_outputs(
                {context_key: context}
            ),
        )
    except Exception as exc:
        logger.exception(
            "Axis %s failed while retaining completed output facts", axis_id
        )
        return ExecutionFailed(
            axis_id=axis_id,
            failed_combination=context_key,
            error_message=str(exc),
            runtime_observation=RuntimeExecutionObservation.from_completed_outputs(
                {context_key: context}
            ),
        )

    return ExecutionSucceeded(
        axis_id=axis_id,
        runtime_observation=RuntimeExecutionObservation.from_completed_outputs(
            {context_key: context}
        ),
    )


def execute_worker_lane(
    pipeline_definition: List[AbstractStep],
    lane_axis_contexts: WorkerLaneAxisContexts,
    lane_context: WorkerLaneExecutionContext,
    runtime_observation_mode: type[RuntimeObservationMode],
    cancellation: ExecutionCancellationSignal | None = None,
    release_axis_resources: bool = True,
) -> Dict[str, ExecutionResult]:
    """Execute a deterministic worker lane: its partitions in order, in one slot."""

    with CProfileWorkerProfilingPolicy.from_environment().profile(
        lane_context
    ), RuntimeProfileLogger.run(
        execution_id=lane_context.execution_id,
        worker_slot=lane_context.worker_slot,
        owned_partition_values=tuple(lane_context.owned_partition_values),
    ):
        lane_results: Dict[str, ExecutionResult] = {}
        for axis_id, axis_contexts in lane_axis_contexts:
            if cancellation is not None:
                try:
                    cancellation.raise_if_requested(f"before axis {axis_id}")
                except ExecutionCancelledError as exc:
                    lane_results[axis_id] = ExecutionCancelled(
                        axis_id=axis_id,
                        error_message=str(exc),
                    )
                    break
            lane_results[axis_id] = _execute_axis_with_sequential_combinations(
                pipeline_definition=pipeline_definition,
                axis_contexts=axis_contexts,
                lane_context=lane_context,
                runtime_observation_mode=runtime_observation_mode,
                cancellation=cancellation,
                release_axis_resources=release_axis_resources,
            )
            if lane_results[axis_id].stops_lane:
                break
        return lane_results
