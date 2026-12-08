"""Debug execution policies, snapshot stores, and progress event sinks."""

from __future__ import annotations

import dataclasses
import json
from abc import ABC, abstractmethod
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Callable, ClassVar, Mapping
from uuid import uuid4

from metaclass_registry import AutoRegisterMeta
from python_introspect import project_dataclass

from openhcs.authoring.session.events import StatusReported
from openhcs.core.artifacts.plans import ArtifactPlan, ArtifactSpecRef
from openhcs.core.debug.debug_runtime import (
    DebugArtifactHydrationContext,
    DebugBoundary,
    DebugCommandType,
    DebugEvent,
    DebugEventSink,
    DebugExecutionConfig,
    DebugExecutionContext,
    DebugInvocationExecutionStrategy,
    DebugPausedWorkerController,
    DebugSinkInstallRequest,
    DebugSnapshot,
    DebugSnapshotStore,
    DebugStepStopStrategy,
    DebugWarmReplayArtifactReusePlan,
    NeverStopDebugInvocationExecutionStrategy,
    NeverStopDebugStepStrategy,
)
from openhcs.core.debug.debug_types import (
    DebugCursor,
    DebugSessionExecutionFieldsMixin,
    DebugSessionRequest,
    SnapshotStoreRefSnapshotStoreBackendMixin,
)
from openhcs.core.payload.vfs_protocol import FileManagerLike
from openhcs.core.progress.types import (
    PatternGroupProgressPhase,
    ProgressContextPayload,
    ProgressExecutionContext,
    emit_event,
)


@dataclass(frozen=True, kw_only=True)
class DebugProgressContext(
    SnapshotStoreRefSnapshotStoreBackendMixin,
    ProgressContextPayload,
):
    """Small debug context intended for ProgressEvent.context transport."""

    context_key: ClassVar[str] = "debug"

    debug_session_id: str
    snapshot_id: str | None
    cursor: DebugCursor
    event_type: type[DebugBoundary]

    def with_snapshot_id_present(self) -> DebugProgressContext | None:
        """Return this context only when it references a persisted snapshot id."""
        return None if self.snapshot_id is None else self

    def has_snapshot_location(self) -> bool:
        """Whether this debug context identifies a persisted snapshot location."""
        return self.snapshot_store_ref is not None and self.snapshot_id is not None

    def load_snapshot_for_inspector(self, inspector, service_adapter):
        """Load the snapshot referenced by this context into ``inspector``."""
        if self.snapshot_store_backend is None:
            return inspector.load_snapshot(
                root_path=self.snapshot_store_ref,
                debug_session_id=self.debug_session_id,
                snapshot_id=self.snapshot_id,
            )
        return inspector.load_snapshot_from_store(
            store=FileManagerDebugSnapshotStore(
                filemanager=service_adapter.get_file_manager(),
                backend=self.snapshot_store_backend,
                root_path=self.snapshot_store_ref,
                debug_session_id=self.debug_session_id,
            ),
            snapshot_id=self.snapshot_id,
        )

    def read_snapshot(self, zmq_client: object) -> DebugSnapshot | None:
        """Fetch the server-side debug snapshot referenced by this context, if readable."""
        if self.snapshot_store_ref is None or self.snapshot_id is None:
            return None
        return zmq_client.get_debug_snapshot(
            debug_session_id=self.debug_session_id,
            snapshot_id=self.snapshot_id,
            snapshot_store_ref=self.snapshot_store_ref,
            snapshot_store_backend=self.snapshot_store_backend,
        )

    @classmethod
    def from_event(
        cls,
        *,
        debug_session_id: str,
        event: DebugEvent,
        snapshot_id: str | None = None,
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
    ) -> DebugProgressContext:
        if not debug_session_id:
            raise ValueError("debug_session_id cannot be empty.")
        return cls(
            debug_session_id=debug_session_id,
            snapshot_id=snapshot_id,
            cursor=event.cursor,
            event_type=event.event_type,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )


@dataclass(frozen=True, kw_only=True)
class SnapshotIdSnapshotStoreRefMixin(SnapshotStoreRefSnapshotStoreBackendMixin):
    """Shared snapshot_id, snapshot_store_ref, snapshot_store_backend declarations."""

    snapshot_id: str | None = None


@dataclass(frozen=True, kw_only=True)
class DebugProgressEventRequest(SnapshotIdSnapshotStoreRefMixin, DebugSessionRequest):
    """Request for one lightweight ProgressEvent announcing debug state."""

    debug_event: DebugEvent
    progress_context: ProgressExecutionContext
    completed: int = 0
    total: int = 1
    percent: float = 0.0

    @property
    def required_non_empty_values(self) -> tuple[tuple[str, str | None], ...]:
        return (
            ("debug_session_id", self.debug_session_id),
            *(
                (
                    field.name,
                    getattr(
                        self.progress_context,
                        field.name,
                    )
                )
                for field in dataclasses.fields(
                    ProgressExecutionContext
                )
            ),
        )

    def debug_progress_context(self) -> DebugProgressContext:
        return DebugProgressContext.from_event(
            debug_session_id=self.debug_session_id,
            event=self.debug_event,
            snapshot_id=self.snapshot_id,
            snapshot_store_ref=self.snapshot_store_ref,
            snapshot_store_backend=self.snapshot_store_backend,
        )

    def to_progress_event(self) -> ProgressEvent:
        if self.debug_event.axis_id is None:
            raise ValueError("DebugProgressEventRequest requires debug_event.axis_id.")
        return self.progress_context.event(
            axis_id=self.debug_event.axis_id,
            step_name=self.debug_event.step_name,
            phase=PatternGroupProgressPhase,
            status=self.debug_event.event_type.progress_status,
            percent=self.percent,
            completed=self.completed,
            total=self.total,
            message=self.debug_event.event_type.name,
            context=self.debug_progress_context().to_context(),
            error=self.debug_event.exception,
            traceback=self.debug_event.traceback_text,
        )


@dataclass(frozen=True, kw_only=True)
class DebugSessionIdAxisIdMixin:
    """Shared debug_session_id, axis_id, command_type declarations."""

    debug_session_id: str
    axis_id: str | None = None
    command_type: type[DebugCommandType] | None = None
    cursor: DebugCursor | None = None


@dataclass(frozen=True, kw_only=True)
class DebugSession(
    DebugSessionExecutionFieldsMixin,
    DebugSessionIdAxisIdMixin,
):
    """Controller identity for one short-lived debug/test-mode execution."""

    execution_id: str | None = None
    subject_id: str | None = None
    breakpoints: tuple[DebugCursor, ...] = ()
    dirty_from_cursor: DebugCursor | None = None

    @classmethod
    def create(
        cls,
        *,
        execution_id: str | None = None,
        subject_id: str | None = None,
        axis_id: str | None = None,
        command_type: type[DebugCommandType] | None = None,
    ) -> DebugSession:
        return cls(
            debug_session_id=str(uuid4()),
            execution_id=execution_id,
            subject_id=subject_id,
            axis_id=axis_id,
            command_type=command_type,
        )

    def with_command(self, command_type: type[DebugCommandType]) -> DebugSession:
        return replace(self, command_type=command_type)

    def with_snapshot_store(
        self,
        *,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
        axis_id: str | None = None,
    ) -> DebugSession:
        return replace(
            self,
            axis_id=self.axis_id if axis_id is None else axis_id,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
        )

    def with_cursor(self, cursor: DebugCursor) -> DebugSession:
        return replace(self, cursor=cursor)

    def has_cursor(self) -> bool:
        return self.cursor is not None

    def has_dirty_from_cursor(self) -> bool:
        return self.dirty_from_cursor is not None

    def mark_dirty_from_cursor(self) -> DebugSession:
        if self.cursor is None:
            return self
        return replace(self, dirty_from_cursor=self.cursor)

    def for_session_from_session(self, owner: type[DebugTerminalSummary], terminal_status: str, completed_at_unix: float | None):
        """Handle session presence for DebugTerminalSummary.from_session."""
        if self.subject_id is None:
            raise ValueError('DebugTerminalSummary requires session.subject_id.')
        return project_dataclass(owner, self, terminal_status=terminal_status, completed_at_unix=completed_at_unix)

    def for_sessions_scope_id_pipeline_changed(self, owner) -> None:
        """Handle sessions[scope_id] presence for Session.pipeline_changed."""
        if self.dirty_from_cursor is not None:
            owner.publish(StatusReported('Debug snapshots downstream of the current cursor are dirty.'))


@dataclass(frozen=True, kw_only=True)
class DebugTerminalSummary(DebugSessionIdAxisIdMixin, SnapshotIdSnapshotStoreRefMixin):
    """Terminal UI/debug summary for one completed debug session."""

    subject_id: str
    terminal_status: str
    step_name: str | None = None
    callable_name: str | None = None
    completed_at_unix: float | None = None

    @property
    def command_type_name(self) -> str | None:
        """Return the command type's serialized name when recorded."""
        return None if self.command_type is None else self.command_type.name

    @classmethod
    def from_session(
        cls,
        session: DebugSession,
        *,
        terminal_status: str,
        completed_at_unix: float | None = None,
    ) -> DebugTerminalSummary:
        return session.for_session_from_session(cls, terminal_status, completed_at_unix)

    def with_snapshot(
        self,
        *,
        snapshot: DebugSnapshot,
        snapshot_id: str | None,
        snapshot_store_ref: str | None,
        snapshot_store_backend: str | None,
    ) -> DebugTerminalSummary:
        return replace(
            self,
            snapshot_id=snapshot_id,
            snapshot_store_ref=snapshot_store_ref,
            snapshot_store_backend=snapshot_store_backend,
            cursor=snapshot.cursor,
            axis_id=snapshot.axis_id,
            step_name=snapshot.step_name,
            callable_name=snapshot.callable_name,
        )


class DebugExecutionPolicy(ABC, metaclass=AutoRegisterMeta):
    """Nominal policy for installing per-run debug behavior on contexts."""

    __registry_key__ = "policy_kind"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[DebugExecutionPolicy]]] = {}

    policy_kind: ClassVar[str | None] = None

    @classmethod
    def from_config_params(
        cls,
        config_params: Mapping[str, Any] | None,
    ) -> DebugExecutionPolicy:
        payload = (
            None
            if not config_params
            else config_params.get(DebugExecutionConfig.CONFIG_PARAMS_KEY)
        )
        if payload is None:
            return NoOpDebugExecutionPolicy()
        return ProgressDebugExecutionPolicy(DebugExecutionConfig.from_payload(payload))

    @classmethod
    def from_config(
        cls,
        config: DebugExecutionConfig | None,
    ) -> DebugExecutionPolicy:
        if config is None:
            return NoOpDebugExecutionPolicy()
        return ProgressDebugExecutionPolicy(config)

    @abstractmethod
    def install_context_sink(
        self,
        request: DebugSinkInstallRequest,
    ) -> None:
        """Install this policy's debug sink on a worker context."""

    def step_stop_strategy(self) -> DebugStepStopStrategy:
        """Return the command-specific step-stop strategy for this policy."""

        return NeverStopDebugStepStrategy()

    def should_execute_step(self, step_index: int) -> bool:
        """Return whether a pipeline step should execute for this debug run."""

        del step_index
        return True

    def should_reuse_step_outputs(self, step_index: int) -> bool:
        """Return whether skipped step outputs are expected to be materialized."""

        del step_index
        return False

    def prepare_reused_step_outputs(
        self,
        *,
        step_index: int,
        step_name: str,
        step_scope_id: str | None,
        context: object,
        artifact_outputs: Mapping[ArtifactSpecRef, ArtifactPlan],
    ) -> None:
        """Validate/hydrate outputs for a skipped warm-replay step."""

        del step_index, step_name, step_scope_id, context, artifact_outputs

    @abstractmethod
    def axis_filter_for_available(
        self,
        available_axis_ids: tuple[str, ...],
    ) -> list[str]:
        """Return the axis IDs this execution policy should compile/run."""

    def compile_worker_count(self, configured_num_workers: int) -> int:
        """Return the worker count the compiler should use for assignments."""

        return configured_num_workers

    def compiled_runtime_environment(
        self,
        runtime_environment: CompiledRuntimeEnvironmentPlan,
    ) -> CompiledRuntimeEnvironmentPlan:
        """Return the runtime environment plan selected by this policy."""

        return runtime_environment

    def allows_early_memory_release(self, context) -> bool:
        """Whether this policy allows releasing intermediate memory early."""
        del context
        return False


class NoOpDebugExecutionPolicy(DebugExecutionPolicy):
    """Debug execution policy for normal non-debug runs."""

    policy_kind = "noop"

    def install_context_sink(
        self,
        request: DebugSinkInstallRequest,
    ) -> None:
        del request

    def axis_filter_for_available(
        self,
        available_axis_ids: tuple[str, ...],
    ) -> list[str]:
        return list(available_axis_ids)

    def allows_early_memory_release(self, context) -> bool:
        return not any(
            plan.visualize or plan.streaming_configs
            for plan in context.step_plans.values()
        )


@dataclass(frozen=True)
class ProgressDebugExecutionPolicy(DebugExecutionPolicy):
    """Debug execution policy that emits runtime events as ProgressEvents."""

    policy_kind = "progress"

    config: DebugExecutionConfig

    def install_context_sink(
        self,
        request: DebugSinkInstallRequest,
    ) -> None:
        invocation_strategy = DebugInvocationExecutionStrategy.for_config(self.config)
        pause_controller = self.config.replay_mode.pause_controller_for(
            self.config.debug_session_id
        )
        if pause_controller is not None:
            pause_controller.bind_context(request.context)

        if self.config.snapshot_store_ref is not None:
            debug_event_sink: DebugEventSink = LocalSnapshotProgressDebugEventSink(
                debug_session_id=self.config.debug_session_id,
                progress_context=request.progress_context,
                emit_progress=emit_event,
                snapshot_store=self.snapshot_store_for_context(request.context),
                snapshot_store_ref=self.config.snapshot_store_ref,
                snapshot_store_backend=self.config.snapshot_store_backend,
                invocation_strategy=invocation_strategy,
                pause_controller=pause_controller,
            )
        else:
            debug_event_sink = ProgressDebugEventSink(
                debug_session_id=self.config.debug_session_id,
                progress_context=request.progress_context,
                emit_progress=emit_event,
                invocation_strategy=invocation_strategy,
                pause_controller=pause_controller,
            )
        request.context.install_debug_event_sink(debug_event_sink)

    def step_stop_strategy(self) -> DebugStepStopStrategy:
        return DebugStepStopStrategy.for_config(self.config)

    def should_execute_step(self, step_index: int) -> bool:
        return step_index >= self.config.start_step_index

    def should_reuse_step_outputs(self, step_index: int) -> bool:
        return (
            self.config.replay_mode.retains_compile_artifact
            and step_index < self.config.start_step_index
        )

    def prepare_reused_step_outputs(
        self,
        *,
        step_index: int,
        step_name: str,
        step_scope_id: str | None,
        context: object,
        artifact_outputs: Mapping[ArtifactSpecRef, ArtifactPlan],
    ) -> None:
        if not self.should_reuse_step_outputs(step_index):
            return
        snapshot_store = (
            self.snapshot_store_for_context(context)
            if self.config.snapshot_store_ref is not None
            else None
        )
        DebugWarmReplayArtifactReusePlan.from_artifact_plans(
            artifact_plans=artifact_outputs,
            cursor=DebugCursor(
                step_index=step_index,
                step_scope_id=step_scope_id,
                group_key=None,
                invocation_key=None,
            ),
            snapshot_store=snapshot_store,
        ).require_available(context)

    def axis_filter_for_available(
        self,
        available_axis_ids: tuple[str, ...],
    ) -> list[str]:
        if self.config.selected_source_group is not None:
            return [self.config.selected_source_group]
        return [] if not available_axis_ids else [available_axis_ids[0]]

    def compile_worker_count(self, configured_num_workers: int) -> int:
        return self.config.replay_mode.adjusted_worker_count(configured_num_workers)

    def compiled_runtime_environment(
        self,
        runtime_environment: CompiledRuntimeEnvironmentPlan,
    ) -> CompiledRuntimeEnvironmentPlan:
        return self.config.replay_mode.adjusted_runtime_environment(runtime_environment)

    def snapshot_store_for_context(
        self,
        context: DebugExecutionContext,
    ) -> DebugSnapshotStore:
        if self.config.snapshot_store_ref is None:
            raise RuntimeError(
                "snapshot_store_ref is required for debug snapshot storage."
            )
        if self.config.snapshot_store_backend is None:
            return LocalDebugSnapshotStore(
                root_path=Path(self.config.snapshot_store_ref),
                debug_session_id=self.config.debug_session_id,
            )
        return FileManagerDebugSnapshotStore(
            filemanager=context.filemanager,
            backend=self.config.snapshot_store_backend,
            root_path=self.config.snapshot_store_ref,
            debug_session_id=self.config.debug_session_id,
        )


class NoOpDebugEventSink(DebugEventSink):
    """Default sink used by production execution."""

    sink_kind = "noop"

    def record(self, event: DebugEvent) -> None:
        del event

    def record_before_invocation(
        self,
        executor: object,
        main_data_arg: object,
        final_kwargs: Mapping[str, object],
        *,
        loaded_artifact_payloads: Mapping[ArtifactSpecRef, object],
        plane_projector: object,
    ) -> None:
        del executor, main_data_arg, final_kwargs, loaded_artifact_payloads, plane_projector

    def record_exception(self, executor: object, exception: Exception) -> None:
        del executor, exception

    def record_after_invocation(
        self,
        executor: object,
        timing_seconds: float,
    ) -> bool:
        del executor, timing_seconds
        return False


class RecordingDebugEventSink(DebugEventSink):
    """In-memory sink for tests and local diagnostics."""

    sink_kind = "recording"

    def __init__(self) -> None:
        self.events: list[DebugEvent] = []

    def record(self, event: DebugEvent) -> None:
        self.events.append(event)


class InvocationStrategyDebugEventSink(DebugEventSink):
    """Debug event sink delegating invocation control to an invocation strategy."""

    def should_skip_invocation(self, cursor: DebugCursor) -> bool:
        return self.invocation_strategy.should_skip_invocation(cursor)

    def should_stop_after_invocation(self, event: DebugEvent) -> bool:
        return self.invocation_strategy.should_stop_after_invocation(event)


class ProgressDebugEventSink(InvocationStrategyDebugEventSink):
    """Debug sink that emits lightweight ProgressEvent records."""

    sink_kind = "progress"

    def __init__(
        self,
        *,
        debug_session_id: str,
        progress_context: ProgressExecutionContext,
        emit_progress: Callable[[ProgressEvent], None],
        snapshot_store_ref: str | None = None,
        snapshot_store_backend: str | None = None,
        invocation_strategy: DebugInvocationExecutionStrategy | None = None,
        pause_controller: DebugPausedWorkerController | None = None,
    ) -> None:
        if not debug_session_id:
            raise ValueError("debug_session_id cannot be empty.")
        self.debug_session_id = debug_session_id
        self.progress_context = progress_context
        self.emit_progress = emit_progress
        self.snapshot_store_ref = snapshot_store_ref
        self.snapshot_store_backend = snapshot_store_backend
        self.invocation_strategy = (
            invocation_strategy or NeverStopDebugInvocationExecutionStrategy()
        )
        self.pause_controller = pause_controller

    def record(self, event: DebugEvent) -> None:
        self.emit_progress(
            DebugProgressEventRequest(
                debug_session_id=self.debug_session_id,
                debug_event=event,
                progress_context=self.progress_context,
                snapshot_store_ref=self.snapshot_store_ref,
                snapshot_store_backend=self.snapshot_store_backend,
            ).to_progress_event()
        )
        if self.pause_controller is not None:
            self.pause_controller.wait_at_boundary(event)


class LocalSnapshotProgressDebugEventSink(
    InvocationStrategyDebugEventSink,
):
    """Debug sink that writes local snapshots and emits lightweight progress."""

    sink_kind = "local_snapshot_progress"

    def __init__(
        self,
        *,
        debug_session_id: str,
        progress_context: ProgressExecutionContext,
        emit_progress: Callable[[ProgressEvent], None],
        snapshot_store: DebugSnapshotStore,
        snapshot_store_ref: str,
        snapshot_store_backend: str | None = None,
        invocation_strategy: DebugInvocationExecutionStrategy | None = None,
        pause_controller: DebugPausedWorkerController | None = None,
    ) -> None:
        if snapshot_store.debug_session_id != debug_session_id:
            raise ValueError(
                "snapshot_store.debug_session_id must match debug_session_id."
            )
        self.debug_session_id = debug_session_id
        self.progress_context = progress_context
        self.emit_progress = emit_progress
        self.snapshot_store = snapshot_store
        self.snapshot_store_ref = snapshot_store_ref
        self.snapshot_store_backend = snapshot_store_backend
        self.invocation_strategy = (
            invocation_strategy or NeverStopDebugInvocationExecutionStrategy()
        )
        self.pause_controller = pause_controller

    def record(self, event: DebugEvent) -> None:
        snapshot_id = str(uuid4())
        self.snapshot_store.write_snapshot(event.to_snapshot(snapshot_id=snapshot_id))
        self.emit_progress(
            DebugProgressEventRequest(
                debug_session_id=self.debug_session_id,
                debug_event=event,
                progress_context=self.progress_context,
                snapshot_id=snapshot_id,
                snapshot_store_ref=self.snapshot_store_ref,
                snapshot_store_backend=self.snapshot_store_backend,
            ).to_progress_event()
        )
        if self.pause_controller is not None:
            self.pause_controller.wait_at_boundary(event)


@dataclass(slots=True)
class LocalDebugSnapshotStore(DebugSnapshotStore):
    """Local filesystem-backed debug snapshot metadata store."""

    store_kind = "local"

    root_path: Path
    debug_session_id: str

    def __post_init__(self) -> None:
        self.root_path = Path(self.root_path)

    @classmethod
    def for_session(
        cls,
        *,
        root_path: str | Path,
        session: DebugSession,
    ) -> LocalDebugSnapshotStore:
        return cls(root_path=Path(root_path), debug_session_id=session.debug_session_id)

    @property
    def session_path(self) -> Path:
        return self.root_path / self.debug_session_id

    @property
    def manifest_path(self) -> Path:
        return self.session_path / "manifest.json"

    def snapshot_path(self, snapshot_id: str) -> Path:
        if not snapshot_id:
            raise ValueError("snapshot_id cannot be empty.")
        return self.session_path / f"{snapshot_id}.json"

    def _hydration_context(self) -> DebugArtifactHydrationContext:
        return DebugArtifactHydrationContext()

    def _ensure_session_dir(self) -> None:
        self.session_path.mkdir(parents=True, exist_ok=True)

    def _write_json_payload(self, path: Path, payload: Any) -> None:
        path.write_text(
            json.dumps(payload, indent=2, sort_keys=True),
            encoding="utf-8",
        )

    def _read_json_payload(self, path: Path) -> Any:
        return json.loads(path.read_text(encoding="utf-8"))

    def list_snapshot_ids(self) -> tuple[str, ...]:
        if not self.session_path.exists():
            return ()
        return tuple(
            path.stem
            for path in sorted(self.session_path.glob("*.json"))
            if path.name != self.manifest_path.name
        )


@dataclass(frozen=True)
class FileManagerDebugSnapshotStore(DebugSnapshotStore):
    """FileManager/VFS-backed debug snapshot metadata store."""

    store_kind = "filemanager"

    filemanager: FileManagerLike
    backend: str
    root_path: str | Path
    debug_session_id: str

    @property
    def session_path(self) -> str:
        return str(Path(self.root_path) / self.debug_session_id)

    @property
    def manifest_path(self) -> str:
        return str(Path(self.session_path) / "manifest.json")

    def snapshot_path(self, snapshot_id: str) -> str:
        if not snapshot_id:
            raise ValueError("snapshot_id cannot be empty.")
        return str(Path(self.session_path) / f"{snapshot_id}.json")

    def _hydration_context(self) -> DebugArtifactHydrationContext:
        return DebugArtifactHydrationContext(filemanager=self.filemanager)

    def _ensure_session_dir(self) -> None:
        self.filemanager.ensure_directory(self.session_path, self.backend)

    def _write_json_payload(self, path: str, payload: Any) -> None:
        self.filemanager.save(payload, path, self.backend)

    def _read_json_payload(self, path: str) -> Any:
        payload = self.filemanager.load(path, self.backend)
        if isinstance(payload, str):
            return json.loads(payload)
        return payload

    def list_snapshot_ids(self) -> tuple[str, ...]:
        if not self.filemanager.exists(self.session_path, self.backend):
            return ()
        return tuple(
            Path(path).stem
            for path in sorted(
                str(path)
                for path in self.filemanager.list_files(
                    self.session_path,
                    self.backend,
                    recursive=False,
                )
            )
            if Path(path).name != "manifest.json"
        )


NO_OP_DEBUG_EVENT_SINK = NoOpDebugEventSink()


def debug_event_sink_from_context(context: DebugExecutionContext) -> DebugEventSink:
    if not isinstance(context, DebugExecutionContext):
        raise TypeError(
            "Function runtime context must implement DebugExecutionContext."
        )
    sink = context.debug_event_sink
    if not isinstance(sink, DebugEventSink):
        raise TypeError(
            "ProcessingContext.debug_event_sink must be DebugEventSink, "
            f"got {type(sink).__name__}."
        )
    return sink
