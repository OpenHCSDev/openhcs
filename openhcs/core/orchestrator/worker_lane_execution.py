from __future__ import annotations

import logging
import pickle
from dataclasses import dataclass
from typing import Any, Dict, List

from openhcs.core.orchestrator.cancellation import (
    ExecutionCancellationSignal,
    ExecutionCancelledError,
)
from openhcs.core.orchestrator.execution_result import (
    ExecutionCancelled,
    RuntimeObservationMode,
)
from openhcs.core.orchestrator.worker_commands import AnsweredWorkerCommand
from openhcs.core.orchestrator.worker_lane_axis_execution import _execute_axis_with_sequential_combinations
from openhcs.core.orchestrator.worker_lanes import (
    ForkInheritedWorkerExecutionState,
    WorkerLaneExecutionContext,
)
from openhcs.core.orchestrator.worker_profiling import CProfileWorkerProfilingPolicy
from openhcs.core.payload.runtime_profile import RuntimeProfileLogger

logger = logging.getLogger(__name__)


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
