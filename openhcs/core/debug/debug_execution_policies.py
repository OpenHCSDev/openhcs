"""Debug execution policies, snapshot stores, and progress event sinks."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
from pathlib import Path
from typing import Any, ClassVar, Mapping

from metaclass_registry import AutoRegisterMeta

from openhcs.core.artifacts.plans import ArtifactPlan, ArtifactSpecRef
from openhcs.core.debug.debug_event_sinks import (
    LocalSnapshotProgressDebugEventSink,
    ProgressDebugEventSink,
)
from openhcs.core.debug.debug_runtime import (
    DebugEventSink,
    DebugExecutionConfig,
    DebugExecutionContext,
    DebugInvocationExecutionStrategy,
    DebugSinkInstallRequest,
    DebugSnapshotStore,
    DebugStepStopStrategy,
    DebugWarmReplayArtifactReusePlan,
    NeverStopDebugStepStrategy,
)
from openhcs.core.debug.debug_snapshot_stores import (
    FileManagerDebugSnapshotStore,
    LocalDebugSnapshotStore,
)
from openhcs.core.debug.debug_types import DebugCursor
from openhcs.core.progress.types import emit_event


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
