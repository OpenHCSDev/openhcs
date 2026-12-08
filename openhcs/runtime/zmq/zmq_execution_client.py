"""OpenHCS execution client built on zmqruntime ExecutionClient."""

from __future__ import annotations

import logging
import subprocess
import sys
import time
from collections.abc import Callable, Iterator, Mapping
from contextlib import AbstractContextManager, contextmanager, nullcontext
from dataclasses import dataclass, replace
from enum import Enum
from pathlib import Path
from typing import Any

from arraybridge.libraries import ArrayLibrary
from typing_extensions import override
from zmqruntime import (
    EndpointApplicationCompatibility,
    OperationDeadline,
)
from zmqruntime.client import EndpointProcess
from zmqruntime.config import TransportMode
from zmqruntime.execution import (
    ExecutionSubmissionResponse,
    ExecutionWaitResult,
)
from zmqruntime.messages import (
    CancelRequest,
    EndpointLaunch,
    ExecuteRequest,
    ExecutionRecord,
    PongResponse,
    StatusRequest,
)
from zmqruntime.process_launch import BackgroundProcessLaunchPolicy
from zmqruntime.startup import (
    EndpointStartupObserver,
    EndpointStartupStatusCallback,
    EndpointStartupStatusMonitor,
)
from zmqruntime.transport import TransportEndpoint

from openhcs.core.debug.debug_control_messages import (
    DebugArtifactExportRequest,
    DebugSnapshotReadResponse,
    DebugWorkerCommandRequest,
    DebugWorkerCommandResponse,
)
from openhcs.core.debug.debug_types import (
    DebugArtifactExportResponse,
    DebugRuntimeInspectionRequest,
    DebugRuntimeInspectionResponse,
    DebugSnapshotReadRequest,
)
from openhcs.core.util.artifact_inspection import (
    CompiledArtifactInspection,
    CompiledArtifactInspectionRequest,
    CompiledArtifactInspectionResponse,
)
from openhcs.core.debug.debug_runtime import DebugExecutionConfig
from openhcs.core.execution.execution_state import ExecutionOutputSummary
from openhcs.core.util.xdg_paths import get_openhcs_data_dir, get_openhcs_log_dir
from openhcs.processing.custom_functions.manager import CustomFunctionManager
from openhcs.runtime.runtime_util.import_authority import (
    ImportRootEndpoint,
    OpenHCSRuntimeImportAuthority,
)
from openhcs.runtime.zmq.function_catalog_execution_client import FunctionCatalogExecutionClient
from openhcs.runtime.zmq.zmq_application import OPENHCS_ENDPOINT_APPLICATION
from openhcs.runtime.zmq.zmq_config import (
    OPENHCS_ZMQ_CONFIG,
    OpenHCSZMQConfig,
    require_bindable_address,
)

from openhcs.core.debug.debug_runtime import DebugCommandType
from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec
from openhcs.runtime.zmq.zmq_execution_submission import (
    OpenHCSExecutionSubmission,
    ZMQClientResponseView,
    ZMQConfigParamsBoundary,
    ZMQExecutionRequestBuilder,
    _pycodify_config_source,
)

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class ExecutionRuntimeLaunchPlan:
    """Canonical native launch destinations, projected before any write."""

    runtime_dir: Path
    log_file: Path
    startup_status_file: Path
    storage_dir: Path
    registry_cache_dir: Path
    transport_write_paths: tuple[Path, ...]

    @classmethod
    def resolve(
        cls, endpoint: TransportEndpoint, config: OpenHCSZMQConfig
    ) -> ExecutionRuntimeLaunchPlan:
        """Project existing destination owners without writing or warming."""
        from metaclass_registry.cache import get_cache_file_path


        log_file = get_openhcs_log_dir(create=False) / (
            f"openhcs_zmq_server_port_{endpoint.port}_{time.time_ns()}.log"
        )
        declaration = endpoint.transport_mode.declaration
        ports = endpoint.port_pair(config).ports
        sockets = tuple(
            path
            for port in ports
            if (path := declaration.socket_path(port, config)) is not None
        )
        return cls(
            runtime_dir=get_openhcs_data_dir(create=False),
            log_file=log_file,
            startup_status_file=log_file.with_suffix(".startup.jsonl"),
            storage_dir=CustomFunctionManager.default_storage_directory(),
            registry_cache_dir=get_cache_file_path("", create=False),
            transport_write_paths=(
                *(declaration.startup_lock_path(port, config) for port in ports),
                *sockets,
            ),
        )

    def writable_paths(self) -> tuple[Path, ...]:
        return (
            self.runtime_dir,
            self.log_file,
            self.startup_status_file,
            self.storage_dir,
            self.registry_cache_dir,
            *self.transport_write_paths,
        )

    def spawn(
        self,
        endpoint: TransportEndpoint,
        config: OpenHCSZMQConfig,
        *,
        persistent: bool,
        launch: EndpointLaunch,
    ) -> subprocess.Popen:
        """Materialize this admitted plan through the canonical process policy.

        Reservation and child-incarnation publication remain with the native
        ExecutionClient. This operation consumes its selected paths; it does
        not resolve another launch plan or acquire another transport owner.
        """
        self.runtime_dir.mkdir(parents=True, exist_ok=True)
        self.log_file.parent.mkdir(parents=True, exist_ok=True)
        self.startup_status_file.unlink(missing_ok=True)
        server_config = replace(
            config,
            default_port=endpoint.port,
            persistent=persistent,
            transport_mode=endpoint.transport_mode,
        )
        launch_policy = BackgroundProcessLaunchPolicy.current(detached=persistent)
        # The execution server is a multiprocessing parent. Preserve the
        # interpreter identity used by its worker bootstrap; Windows window
        # suppression belongs to the launch policy's creation flags.
        cmd = [
            sys.executable,
            "-B",
            "-X",
            "faulthandler",
            *OpenHCSRuntimeImportAuthority.current().module_process_arguments(
                "openhcs.runtime.zmq.zmq_execution_server_launcher"
            ),
            "--log-file-path",
            str(self.log_file),
            "--startup-status-path",
            str(self.startup_status_file),
            "--config-source",
            _pycodify_config_source(server_config),
            "--launch",
            launch.to_argument(),
        ]
        root_logger = logging.getLogger()
        current_log_level = root_logger.getEffectiveLevel()
        log_level_name = logging.getLevelName(current_log_level)
        logger.debug(
            "Spawning ZMQ server with log level: %s (numeric: %s)",
            log_level_name,
            current_log_level,
        )
        cmd.extend(["--log-level", log_level_name])
        with self.log_file.open("w", encoding="utf-8") as log_stream:
            return subprocess.Popen(
                cmd,
                stdout=log_stream,
                stderr=subprocess.STDOUT,
                cwd=self.runtime_dir,
                env=ArrayLibrary.child_environment(),
                **launch_policy.popen_arguments(),
            )


_COMPILED_PIPELINE_POLL_INTERVAL_SECONDS = 0.05


class ZMQPipelineRunPhase(Enum):
    """Source-owned boundaries for one compiled pipeline execution."""

    SUBMIT_COMPILE = "submit_compile"
    WAIT_COMPILE = "wait_compile"
    SUBMIT_EXECUTION = "submit_execution"
    WAIT_EXECUTION = "wait_execution"


@dataclass(frozen=True)
class ZMQCompiledPipelineRun:
    """Completed ordinary pipeline run using a server-retained compile artifact."""

    compile_artifact_id: str
    execution_id: str
    request: ZMQExecutionRequestBuilder
    compile_record: ExecutionRecord
    execution_record: ExecutionRecord
    completion_observed_at: float

    @property
    def results_summary(self) -> Mapping[str, Any]:
        """Project the completed wait response's ordinary result summary."""

        return dict(self.execution_record.results_summary or {})

    @property
    def output_dataset(self) -> ExecutionOutputSummary:
        """Decode output-dataset metadata through its typed summary."""

        return ExecutionOutputSummary.from_results_summary(self.results_summary)


def run_compiled_pipeline(
    client: ZMQExecutionClient,
    submission: OpenHCSExecutionSubmission,
    *,
    phase_context: (
        Callable[[ZMQPipelineRunPhase], AbstractContextManager[None]] | None
    ) = None,
) -> ZMQCompiledPipelineRun:
    """Compile and execute one ordinary document with an optional phase observer."""

    def phase_scope(phase: ZMQPipelineRunPhase) -> AbstractContextManager[None]:
        return nullcontext() if phase_context is None else phase_context(phase)

    with phase_scope(ZMQPipelineRunPhase.SUBMIT_COMPILE):
        request = ZMQExecutionRequestBuilder.from_task(submission)
        compile_response = ExecutionSubmissionResponse.from_wire(
            client.submit_prepared_pipeline(request.compile_request())
        )
    if not compile_response.accepted:
        raise RuntimeError(
            compile_response.require_failure_text("OpenHCS ZMQ compile submission")
        )
    compile_artifact_id = compile_response.require_execution_id(
        "OpenHCS ZMQ compile submission"
    )
    with phase_scope(ZMQPipelineRunPhase.WAIT_COMPILE):
        compile_wait_response = client.wait_for_completion(
            compile_artifact_id,
            poll_interval=_COMPILED_PIPELINE_POLL_INTERVAL_SECONDS,
        )
    compile_record = ExecutionWaitResult.from_wire(
        compile_wait_response
    ).require_completed_execution(
        "OpenHCS ZMQ compilation failed", expected_execution_id=compile_artifact_id
    )

    execution_request = request.with_compile_artifact_id(compile_artifact_id)
    with phase_scope(ZMQPipelineRunPhase.SUBMIT_EXECUTION):
        execution_response = ExecutionSubmissionResponse.from_wire(
            client.submit_prepared_pipeline(execution_request)
        )
    if not execution_response.accepted:
        raise RuntimeError(
            execution_response.require_failure_text("OpenHCS ZMQ execution submission")
        )
    execution_id = execution_response.require_execution_id(
        "OpenHCS ZMQ execution submission"
    )
    with phase_scope(ZMQPipelineRunPhase.WAIT_EXECUTION):
        completion_response = client.wait_for_completion(
            execution_id,
            poll_interval=_COMPILED_PIPELINE_POLL_INTERVAL_SECONDS,
        )
        completion_observed_at = time.time()
    execution_record = ExecutionWaitResult.from_wire(
        completion_response
    ).require_completed_execution(
        "OpenHCS ZMQ execution failed", expected_execution_id=execution_id
    )
    return ZMQCompiledPipelineRun(
        compile_artifact_id=compile_artifact_id,
        execution_id=execution_id,
        request=execution_request,
        compile_record=compile_record,
        execution_record=execution_record,
        completion_observed_at=completion_observed_at,
    )


class ZMQExecutionClient(ImportRootEndpoint, FunctionCatalogExecutionClient):
    """ZMQ client for OpenHCS pipeline execution with progress streaming."""

    @classmethod
    def for_connection(
        cls,
        connection: ExecutionConnectionSpec,
        config: OpenHCSZMQConfig,
    ) -> ZMQExecutionClient:
        """The execution client for this exact connection."""
        return cls(
            port=connection.port,
            host=connection.host,
            persistent=connection.persistent,
            transport_mode=connection.transport_mode,
            config=config,
        )

    config: OpenHCSZMQConfig

    def __init__(
        self,
        port: int | None = None,
        host: str | None = None,
        persistent: bool | None = None,
        progress_callback=None,
        transport_mode: TransportMode | None = None,
        config: OpenHCSZMQConfig = OPENHCS_ZMQ_CONFIG,
        connection_status_callback: EndpointStartupStatusCallback | None = None,
    ):
        endpoint = config.client_endpoint(
            port, host=host, transport_mode=transport_mode
        )
        self._startup_status_path: Path | None = None
        self._runtime_launch_plan: ExecutionRuntimeLaunchPlan | None = None
        super().__init__(
            endpoint.port,
            endpoint.host,
            config.persistent if persistent is None else persistent,
            progress_callback=progress_callback,
            transport_mode=endpoint.transport_mode,
            config=config,
            connection_status_callback=connection_status_callback,
        )

    @classmethod
    @contextmanager
    def with_private_server(
        cls,
        *,
        progress_callback=None,
        config: OpenHCSZMQConfig = OPENHCS_ZMQ_CONFIG,
    ) -> Iterator[ZMQExecutionClient]:
        """A connected client on a server it started at an address of its own.

        The server stops when the block ends. The address comes from the
        transport, so no other process is given it: a run that needs its own
        server uses this instead of picking a free port.
        """

        private_endpoint = config.transport_mode.declaration.private_endpoint
        with private_endpoint(config) as private_config:
            client = cls(
                persistent=False,
                progress_callback=progress_callback,
                config=private_config,
            )
            if not client.connect():
                raise RuntimeError("The private execution server did not start")
            try:
                yield client
            finally:
                client.disconnect()

    def connect(
        self,
        timeout: float | None = None,
        *,
        operation_deadline: OperationDeadline | None = None,
    ):
        """Connect using the OpenHCS endpoint's declared startup deadline."""

        for url in (
            self.endpoint.data_url(self.config),
            self.endpoint.control_url(self.config),
        ):
            require_bindable_address(url)
        return super().connect(
            timeout=(
                self.config.client_connect_timeout_seconds
                if timeout is None
                else timeout
            ),
            operation_deadline=operation_deadline,
        )

    def endpoint_compatibility(self) -> EndpointApplicationCompatibility:
        """Compare the local OpenHCS declaration with the connected endpoint."""


        handshake = self.connected_endpoint
        if handshake is None:
            raise RuntimeError("ZMQ endpoint compatibility requires a connection")
        return OPENHCS_ENDPOINT_APPLICATION.compatibility_with(handshake.application)

    def serialize_task(
        self,
        task: OpenHCSExecutionSubmission,
        config=None,
    ) -> ExecuteRequest:
        return self.serialize_prepared_request(ZMQExecutionRequestBuilder.from_task(task))

    def serialize_prepared_request(
        self, request_builder: ZMQExecutionRequestBuilder
    ) -> ExecuteRequest:
        request = request_builder.request()
        request_payload = request_builder.request_payload
        logger.info(
            "Serialize task: subject=%s compile_only=%s artifact_id=%s pipeline_sha=%s config_sha=%s",
            request_builder.identity.subject_id,
            request_builder.compile_control.compile_only,
            request_builder.compile_control.compile_artifact_id,
            request_payload.pipeline_sha,
            request_builder.config_projection.config_sha,
        )
        return request

    def submit_pipeline(
        self,
        submission: OpenHCSExecutionSubmission,
    ):
        return self._submit_submission(
            lambda: self.serialize_task(submission),
            timeout_ms=self.config.submission_timeout_ms,
        )

    def submit_prepared_pipeline(
        self,
        request: ZMQExecutionRequestBuilder,
    ):
        """Submit the exact declaration already admitted for a compiled run."""
        return self._submit_submission(
            lambda: self.serialize_prepared_request(request),
            timeout_ms=self.config.execution_submission_timeout_ms,
        )

    def submit_prepared_pipeline_with_timeout(
        self,
        request: ZMQExecutionRequestBuilder,
        *,
        timeout_ms: int,
    ):
        """Submit the exact declaration already admitted for a compiled run with an explicit timeout."""
        return self._submit_submission(
            lambda: self.serialize_prepared_request(request),
            timeout_ms=timeout_ms,
        )

    def submit_debug_pipeline(
        self,
        submission: OpenHCSExecutionSubmission,
        *,
        debug_config: DebugExecutionConfig,
    ):
        config_params_boundary = ZMQConfigParamsBoundary.from_optional(
            submission.config_params
        ).with_updates(debug_config.to_config_params())
        return self._submit_submission(
            lambda: self.serialize_task(
                submission.with_config_params(config_params_boundary.params)
            ),
            timeout_ms=self.config.submission_timeout_ms,
        )

    def submit_compile(
        self,
        submission: OpenHCSExecutionSubmission,
    ):
        return self._submit_submission(
            lambda: self.serialize_task(submission.compile_request()),
            timeout_ms=self.config.submission_timeout_ms,
        )

    def execute_pipeline(
        self,
        submission: OpenHCSExecutionSubmission,
    ):
        response = self.submit_pipeline(submission)
        response_view = ZMQClientResponseView(response)
        if response_view.accepted():
            return self.wait_for_completion(response_view.execution_id())
        return response

    def get_status(
        self,
        execution_id=None,
    ):
        return self._send_control_request(
            StatusRequest(execution_id=execution_id or None).to_dict(),
            timeout_ms=self.config.control_timeout_ms,
        )

    def cancel_execution(
        self,
        execution_id: str,
    ):
        """Request cancellation through the ordinary bounded control channel."""
        request = CancelRequest(execution_id)
        validation_error = request.validate()
        if validation_error is not None:
            raise ValueError(validation_error)
        return self._send_control_request(
            request.to_dict(),
            timeout_ms=self.config.control_timeout_ms,
        )

    def _submit_submission(
        self,
        build_request: Callable[[], ExecuteRequest],
        *,
        timeout_ms: int,
    ):
        config: OpenHCSZMQConfig = self.config
        deadline = OperationDeadline.after_milliseconds(
            timeout_ms,
            operation="execution submission",
        )
        try:
            if not self.is_connected() and not self.connect(
                timeout=config.client_connect_timeout_seconds,
                operation_deadline=deadline,
            ):
                if deadline.expired():
                    raise deadline.timeout_error()
                raise RuntimeError("Failed to connect to execution server")
            self.require_compatible_endpoint()
            self._ensure_progress_subscription(
                timeout_ms=deadline.remaining_milliseconds()
            )
            request = build_request().to_dict()
            request_timeout_ms = deadline.remaining_milliseconds()
        except TimeoutError as exc:
            raise TimeoutError(
                "Execution submission preparation did not finish within "
                f"{timeout_ms}ms; no execute request was sent."
            ) from exc
        return self._send_control_request(
            request,
            timeout_ms=request_timeout_ms,
        )

    def get_debug_snapshot(
        self,
        *,
        debug_session_id: str,
        snapshot_id: str,
        snapshot_store_ref: str,
        snapshot_store_backend: str | None = None,
    ):

        if not self.is_connected() and not self.connect():
            raise RuntimeError("Failed to connect to execution server")
        request = DebugSnapshotReadRequest(
            debug_session_id=debug_session_id,
            snapshot_id=snapshot_id,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )
        response = self._send_control_request(
            request.to_dict()
        )
        return DebugSnapshotReadResponse.from_control_response(response).snapshot

    def get_compiled_artifact_inspection(
        self,
        compile_artifact_id: str,
    ) -> CompiledArtifactInspection:
        """Read the compiler-owned artifact inspection projection."""


        if not self.is_connected() and not self.connect():
            raise RuntimeError("Failed to connect to execution server")
        request = CompiledArtifactInspectionRequest(
            compile_artifact_id=compile_artifact_id
        )
        response = self._send_control_request(request.to_dict())
        return CompiledArtifactInspectionResponse.from_control_response(
            response
        ).inspection

    def send_debug_worker_command(
        self,
        *,
        debug_session_id: str,
        command_type: type[DebugCommandType],
    ):

        if not self.is_connected() and not self.connect():
            raise RuntimeError("Failed to connect to execution server")
        request = DebugWorkerCommandRequest(
            debug_session_id=debug_session_id,
            command_type=command_type,
        )
        response = self._send_control_request(
            request.to_dict()
        )
        return DebugWorkerCommandResponse.from_control_response(response)

    def get_debug_runtime_inspection(
        self,
        *,
        debug_session_id: str,
    ):

        if not self.is_connected() and not self.connect():
            raise RuntimeError("Failed to connect to execution server")
        request = DebugRuntimeInspectionRequest(debug_session_id=debug_session_id)
        response = self._send_control_request(
            request.to_dict()
        )
        return DebugRuntimeInspectionResponse.from_control_response(response).view_model

    def export_debug_artifact(
        self,
        *,
        debug_session_id: str,
        artifact_ref,
        export_root: str,
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
    ):

        if not self.is_connected() and not self.connect():
            raise RuntimeError("Failed to connect to execution server")
        request = DebugArtifactExportRequest(
            debug_session_id=debug_session_id,
            artifact_ref=artifact_ref,
            export_root=export_root,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )
        response = self._send_control_request(
            request.to_dict()
        )
        return DebugArtifactExportResponse.from_control_response(response)

    @override
    def _spawn_server_process(self) -> subprocess.Popen:
        plan = self.runtime_launch_plan()
        self._runtime_launch_plan = None
        self._startup_status_path = plan.startup_status_file
        return plan.spawn(
            self.endpoint,
            self.config,
            persistent=self.persistent,
            launch=self.launch(),
        )

    def runtime_launch_plan(self) -> ExecutionRuntimeLaunchPlan:
        """Resolve owner defaults without creating directories or warming."""
        if self._runtime_launch_plan is None:
            self._runtime_launch_plan = ExecutionRuntimeLaunchPlan.resolve(
                self.endpoint, self.config
            )
        return self._runtime_launch_plan

    @override
    def _endpoint_startup_observer(
        self, process: EndpointProcess
    ) -> EndpointStartupObserver:
        """Supply the execution child's journal to the inherited readiness owner."""
        return EndpointStartupStatusMonitor(
            self._startup_status_path,
            status_emitter=self._emit_connection_status,
            process_has_exited=lambda: process.exit() is not None,
        )

    @override
    def _endpoint_ready_observed(self, endpoint: PongResponse) -> None:
        """Release the domain journal only after the typed handshake is ready."""
        if self._startup_status_path is not None:
            self._startup_status_path.unlink(missing_ok=True)

    @override
    def send_data(self, data):
        pass

    def __enter__(self):
        self.connect()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.disconnect()
