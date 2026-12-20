"""Compiler-to-control-to-Artifact-view integration."""

from __future__ import annotations

import asyncio
import multiprocessing
import threading
import time
from collections import OrderedDict
from contextlib import contextmanager

from arraypipe.artifact_store.runtime_artifact_batch import RuntimeArtifactAddress
from arraypipe.artifact_store.runtime_artifact_records import RuntimeArtifactLocation
from arraypipe.artifact_store.runtime_artifact_values import ArtifactKey, RuntimeValue
from arraypipe.artifact_store.runtime_stores import RuntimeValueStore
from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.plans import ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.axes.component_group_scope import RuntimeExecutionAxisScope
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.array_callable.compiled_function_group import CompiledFunctionGroup
from arraypipe.array_callable.compiled_function_pattern import CompiledFunctionPattern
from arraypipe.array_callable.function_pattern_syntax import (
    DEFAULT_GROUP_KEY,
    FunctionInvocationKey,
)
from arraypipe.array_callable.function_patterns import CompiledFunctionInvocation
from arraypipe.config.pipeline_config import GlobalPipelineConfig, PipelineConfig
from arraypipe.array_pipeline.compiled_execution import CompiledExecutionBundle
from arraypipe.array_pipeline.compiled_step_plan import CompiledStepPlan
from arraypipe.execution.session_events import RuntimeArtifactAvailable
from arraypipe.callable.function_contracts import artifact_outputs
from arraypipe.progress.runtime_artifacts import RuntimeArtifactProgressPayload
from arraypipe.progress.types import (
    ProgressEvent,
    StepCompletedProgressPhase,
    SuccessProgressStatus,
)
from arraypipe.runtime.zmq.zmq_compilation import (
    ZMQCompilationResult,
    ZMQCompileArtifactRecord,
)
from arraypipe.runtime.zmq.zmq_control import (
    handle_zmq_control_message,
    ZMQControlRequestContext,
)
from arraypipe.runtime.zmq.zmq_execution_client import ZMQExecutionClient
from arraypipe.orchestrator.compiled_invocation import CompiledBundleInvocation
from arraypipe.runtime.zmq.zmq_execution_server import ZMQExecutionServer
from arraypipe.runtime.zmq.zmq_execution_signature import ExecutionConfigBundle
from arraypipe.session.compilation import CompiledDataset, wait_for_compile
from arraypipe.session.progress_notifications import RuntimeArtifactAvailableNotification
from arraypipe.session.session import Session
from arraypipe.session.session_policies import CallerThread
from arraypipe.array_pipeline.artifact_inspection import (
    CompiledArtifactInspectionRequest,
    CompiledArtifactInspectionResponse,
)
from zmqruntime import TcpDataControlPortPairAuthority
from zmqruntime.config import TransportMode

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG, OpenHCSZMQConfig
from arraypipe.qt.windows.dual_editor_tabs import ArtifactPlanViewModel
from objectstate.object_state import ObjectStateRegistry
from zmqruntime.messages import ExecutionRecord
from tests.context_support import (
    executing_context,
)


@contextmanager
def _live_artifact_server(record: ZMQCompileArtifactRecord):
    port = TcpDataControlPortPairAuthority.acquire(
        OPENHCS_ZMQ_CONFIG,
    ).data_port
    server = ZMQExecutionServer(
        port=port,
        host="127.0.0.1",
        transport_mode=TransportMode.TCP,
    )
    server._compiled_artifacts[record.execution_id] = record

    def pump_server() -> None:
        while server.is_running():
            server.process_messages()
            time.sleep(0.01)

    server.start()
    server_thread = threading.Thread(target=pump_server, daemon=True)
    server_thread.start()
    client = ZMQExecutionClient(
        port=port,
        host="127.0.0.1",
        persistent=True,
        transport_mode=TransportMode.TCP,
    )
    try:
        assert client.connect(timeout=5.0)
        yield server, client
    finally:
        client.disconnect()
        server.stop()
        server_thread.join(timeout=2.0)


def _emit_spawned_runtime_observation(worker_queue) -> None:
    store = RuntimeValueStore()
    cursor = store.observation_cursor()
    store.record(
        RuntimeValue(
            key=ArtifactKey(
                name="ResultImage",
                artifact_type=ImageArtifactType,
                scope=RuntimeExecutionAxisScope.for_axis("A01").unscoped(),
            ),
            data=b"pixels",
        ),
        path="/memory/ResultImage.pkl",
        backend="memory",
    )
    context = RuntimeArtifactProgressPayload.from_records(
        store.observed_values_after(cursor)
    ).to_context()
    worker_queue.put(
        ProgressEvent(
            execution_id="run-1",
            subject_id="/plates/one",
            axis_id="A01",
            step_name="Produce",
            phase=StepCompletedProgressPhase,
            status=SuccessProgressStatus,
            percent=100.0,
            completed=1,
            total=1,
            timestamp=time.time(),
            pid=0,
            worker_slot="worker_0",
            owned_partition_values=["A01"],
            context=context,
        )
    )


def _compiled_record() -> tuple[ZMQCompileArtifactRecord, ArtifactOutputPlan]:
    output_spec = ArtifactSpec.output("ResultImage", ImageArtifactType)

    @artifact_outputs(output_spec)
    def produce(image):
        return image

    output_plan = ArtifactOutputPlan(
        name=output_spec.name,
        path="/memory/ResultImage.pkl",
        artifact_type=output_spec.artifact_type,
        producer_step_index=0,
        producer_step_name="Produce",
    )
    invocation = CompiledFunctionInvocation(
        key=FunctionInvocationKey(function_name="produce", group_key=DEFAULT_GROUP_KEY, position=0),
        contract=CallableContract.from_callable(produce),
        artifact_output_plans=(output_plan,),
    )
    pattern = CompiledFunctionPattern(
        groups=(
            CompiledFunctionGroup(
                group_key=DEFAULT_GROUP_KEY,
                invocations=(invocation,),
            ),
        ),
        is_grouped=False,
    )
    step_plan = CompiledStepPlan(
        step_index=0,
        step_name="Produce",
        axis_id="A01",
        artifact_inputs=OrderedDict(),
        artifact_outputs=OrderedDict(((output_plan.ref(), output_plan),)),
        compiled_function_pattern=pattern,
    )
    context = executing_context(step_plans={0: step_plan}, axis_id="A01", dataset_root="/plates/one", output_dataset_root="/plates/one_output")
    bundle = CompiledExecutionBundle(
        pipeline_definition=(),
        runtime_contexts={"A01": context},
        transport_contexts={"A01": context},
        worker_assignments={},
        runtime_environment=object(),
    )
    return (
        ZMQCompileArtifactRecord(
            configs=ExecutionConfigBundle(
                GlobalPipelineConfig(), PipelineConfig()
            ),
            execution_id="compile-1",
            subject_id="/plates/one",
            compilation_signature="request",
            debug_replay_signature="debug",
            compilation=ZMQCompilationResult(
                invocation=CompiledBundleInvocation(bundle),
            ),
        ),
        output_plan,
    )


def test_compiled_bundle_populates_static_view_then_runtime_enriches_same_row() -> None:
    record, output_plan = _compiled_record()
    context = ZMQControlRequestContext(compiled_artifacts={record.execution_id: record})

    class RoutedClient:
        def wait_for_completion(self, execution_id):
            return {"status": "complete", "execution_id": execution_id}

        def get_compiled_artifact_inspection(self, execution_id):
            request = CompiledArtifactInspectionRequest(execution_id)
            response = handle_zmq_control_message(
                request.to_dict(),
                context,
            )
            return CompiledArtifactInspectionResponse.from_control_response(
                response
            ).inspection

    inspection = asyncio.run(
        wait_for_compile(
            RoutedClient(), execution_id="compile-1", scope_id="/plates/one"
        )
    )
    state = CompiledDataset(
        compile_artifact_id="compile-1",
        steps=(),
        inspection=inspection,
    )
    static_model = ArtifactPlanViewModel.from_inspection(
        state.inspection,
        step_index=0,
    )

    address = RuntimeArtifactAddress(
        key=ArtifactKey(
            name=output_plan.name,
            artifact_type=output_plan.artifact_type,
            scope=RuntimeExecutionAxisScope.for_axis("A01").unscoped(),
        ),
        location=RuntimeArtifactLocation(
            path=output_plan.path,
            backend="memory",
        ),
        value_type="ndarray",
    )
    event = ProgressEvent(
        execution_id="run-1",
        subject_id="/plates/one",
        axis_id="A01",
        step_name="Produce",
        phase=StepCompletedProgressPhase,
        status=SuccessProgressStatus,
        percent=100.0,
        completed=1,
        total=1,
        timestamp=1.0,
        pid=1,
        context=RuntimeArtifactProgressPayload((address,)).to_context(),
    )
    enriched = static_model.with_runtime_notification(
        RuntimeArtifactAvailableNotification(
            event=event,
            payload=RuntimeArtifactProgressPayload.from_context(event.context),
        )
    )

    assert len(static_model.rows) == 1
    assert static_model.rows[0].plan == output_plan
    assert static_model.rows[0].runtime_location == ""
    assert enriched.rows[0].runtime_location == "memory:/memory/ResultImage.pkl"
    assert enriched.rows[0].value_type == "ndarray"


def test_artifact_ui_inspection_crosses_live_zmq_from_server_compiled_record() -> None:
    record, output_plan = _compiled_record()

    with _live_artifact_server(record) as (_server, client):
        inspection = client.get_compiled_artifact_inspection(record.execution_id)

    model = ArtifactPlanViewModel.from_inspection(inspection, step_index=0)

    assert inspection.compile_artifact_id == record.execution_id
    assert inspection.subject_id == record.subject_id
    assert len(model.rows) == 1
    assert model.rows[0].plan == output_plan
    assert model.rows[0].runtime_location == ""


def test_spawned_worker_runtime_observation_crosses_server_zmq_to_artifact_ui() -> None:
    record, _output_plan = _compiled_record()

    with _live_artifact_server(record) as (server, client):
        inspection = client.get_compiled_artifact_inspection(record.execution_id)
        model = {
            "value": ArtifactPlanViewModel.from_inspection(inspection, step_index=0)
        }
        notifications: list[RuntimeArtifactAvailableNotification] = []
        available = threading.Event()

        def apply_runtime_notification(record) -> None:
            if not isinstance(record.event, RuntimeArtifactAvailable):
                return
            notification = record.event.notification
            notifications.append(notification)
            model["value"] = model["value"].with_runtime_notification(notification)
            available.set()

        ObjectStateRegistry.clear()
        session = Session(
            transport_config=OpenHCSZMQConfig(persistent=False),
            global_config=GlobalPipelineConfig(),
            main_thread=CallerThread(),
        )
        session.event_log.subscribe(apply_runtime_notification)
        client.progress_callback = session.on_progress
        client.enable_progress_stream()
        time.sleep(0.15)

        server._worker_assignments_by_execution["run-1"] = {"worker_0": ["A01"]}
        # The server publishes progress only for executions it admitted.
        server.active_executions["run-1"] = ExecutionRecord(
            execution_id="run-1",
            subject_id="/plates/one",
            client_address=None,
            status="running",
        )
        multiprocessing_context = multiprocessing.get_context("spawn")
        worker_queue = multiprocessing_context.Queue()
        progress_forwarder = threading.Thread(
            target=server._forward_worker_progress,
            args=(worker_queue,),
            daemon=True,
        )
        worker_process = multiprocessing_context.Process(
            target=_emit_spawned_runtime_observation,
            args=(worker_queue,),
        )
        progress_forwarder.start()
        worker_process.start()
        try:
            worker_process.join(timeout=20.0)
            assert not worker_process.is_alive()
            assert worker_process.exitcode == 0
        finally:
            if worker_process.is_alive():
                worker_process.terminate()
                worker_process.join(timeout=5.0)
            worker_queue.put(None)
            progress_forwarder.join(timeout=5.0)
            worker_queue.close()
            worker_queue.join_thread()
            server._worker_assignments_by_execution.pop("run-1", None)
            server.active_executions.pop("run-1", None)

        assert available.wait(timeout=5.0)
        tracked = session.progress_tracker.get_events("run-1")
        session.close()
        ObjectStateRegistry.clear()

    assert len(notifications) == 1
    assert list(tracked) == [notifications[0].event]
    assert notifications[0].event.worker_assignments == {"worker_0": ["A01"]}
    assert model["value"].rows[0].runtime_location == ("memory:/memory/ResultImage.pkl")
    assert model["value"].rows[0].value_type == "bytes"
