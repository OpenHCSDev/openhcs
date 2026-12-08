"""Processing contexts for OpenHCS, one class per phase.

``ProcessingContext`` holds what the compiler decides for one multiprocessing-axis
value. ``CompilingContext`` is that state while the compiler fills it in;
``CompilingContext.freeze`` returns an immutable ``CompiledContext``, which is
what bundles and workers carry. ``CompiledContext.executing`` starts one
execution: an ``ExecutingContext`` holds the compiled facts plus the runtime
stores, caches and debug sink of that execution only.
"""
from __future__ import annotations


from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Any, TypeVar, cast


from polystore.filemanager import FileManager
from zmqruntime.config import ZMQConfig

from openhcs.core.config.pipeline_config import TiffConfig
from openhcs.core.debug.debug_execution_policies import NO_OP_DEBUG_EVENT_SINK
from openhcs.core.debug.debug_runtime import (
    DebugEventSink,
    DebugExecutionContext,
)
from openhcs.core.artifact_store.runtime_stores import RuntimeValueStore
from openhcs.core.execution.runtime_pattern_cache import RuntimePatternDiscoveryCache
from openhcs.core.payload.runtime_stack_cache import RuntimeImageStackCache
from openhcs.core.payload.runtime_source_binding_cache import RuntimeSourceBindingContextCache
from openhcs.core.source.source_workspace_projection import (
    WorkspaceSourceProjections,
)
from openhcs.core.source.source_matching import SourceImageSetIdentityPolicy
from openhcs.core.context.step_execution_observation import StepExecutionObservation
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.steps.function_output_identity import FunctionOutputIdentityCache
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG
from openhcs.core.config.pipeline_config import StreamingConfig

_RuntimeStepValue = TypeVar("_RuntimeStepValue")


@dataclass(frozen=True)
class RequiredVisualizer:
    """Streaming visualizer required by a compiled processing context."""

    backend_name: str | None
    config: StreamingConfig

    @property
    def key(self) -> tuple[type[ViewerFamily], int]:
        return (self.config.viewer_family, self.config.port)

    @property
    def launch_message(self) -> str:
        return (
            f"Launching {self.config.viewer_family.display_name} viewer "
            f"on port {self.config.port}"
        )


class ProcessingContext:
    """What the compiler decides for one multiprocessing-axis value.

    Attributes:
        step_plans: Compiled plan of each step, by step index.
        axis_id: The multiprocessing-axis value being processed.
        filemanager: FileManager for VFS operations.
        post_execute_hooks: Domain hooks bound for this compilation.
        output_dataset_root: Planned runtime output dataset root.
        pipeline_sequential_mode: Whether sequential combinations are pipeline-wide.
        pipeline_sequential_combinations: Combinations for pipeline-wide mode.
        current_sequential_combination: The combination this context compiles.
    """

    step_plans: dict[int, CompiledStepPlan]
    axis_id: str | None
    filemanager: FileManager | None

    @classmethod
    def require_parameter_name(cls) -> str:
        """Return the callable ABI name for runtime context injection."""
        return "context"

    def require_axis_id(self) -> str:
        """Return the compiled multiprocessing-axis identity."""

        if not self.axis_id:
            raise ValueError(f"{type(self).__name__} requires an axis_id.")
        return self.axis_id

    def require_metadata_cache(self) -> dict[str, dict[str, str | None]]:
        """Return the populated metadata cache, failing loud if unset."""
        if self.metadata_cache is None:
            raise RuntimeError(
                "ExecutingContext metadata_cache must be populated by create_context()"
            )
        return self.metadata_cache

    def require_step_plans(self) -> dict[int, Any]:
        """Return the compiled step plans, failing loud if unset."""
        if self.step_plans is None:
            raise ValueError("CompilationSession requires context.step_plans.")
        return self.step_plans

    def require_output_dataset_root(self) -> Path:
        """Return the compiled output dataset root path, failing loud if unset."""
        if self.output_dataset_root is None:
            raise ValueError(
                "Analysis consolidation requires the compiled output plate root."
            )
        return Path(self.output_dataset_root)


class CompilingContext(ProcessingContext):
    """A processing context while the compiler fills it in.

    OWNERSHIP: only ``PipelineOrchestrator.create_context`` builds one.
    """

    def __init__(
        self,
        step_plans: dict[int, CompiledStepPlan] | None = None,
        axis_id: str | None = None,
        filemanager: FileManager | None = None,
        tiff_config: TiffConfig | None = None,
        post_execute_hooks: tuple[PostExecuteHook, ...] = (),
        output_dataset_root: str | None = None,
        transport_config: ZMQConfig = OPENHCS_ZMQ_CONFIG,
    ):
        self.step_plans = {} if step_plans is None else dict(step_plans)
        self.source_image_set_identity_policy = SourceImageSetIdentityPolicy()
        self.axis_id = axis_id
        self.filemanager = filemanager
        self.microscope_handler = None
        self.input_dir = None
        self.workspace_path = None
        self.dataset_root = None
        self.required_visualizers: list[RequiredVisualizer] = []
        self.step_axis_filters: StepAxisFilterMap = {}
        self.metadata_cache: dict[str, dict[str, str | None]] | None = None
        self.tiff_config = tiff_config if tiff_config is not None else TiffConfig()
        self.post_execute_hooks = tuple(post_execute_hooks)
        self.output_dataset_root = output_dataset_root
        self.transport_config = transport_config
        self.pipeline_sequential_mode = False
        self.pipeline_sequential_combinations = None
        self.current_sequential_combination = None

    def freeze(self) -> CompiledContext:
        """Return the immutable compiled context once every fact is set."""

        if not self.axis_id:
            raise RuntimeError("Cannot freeze ProcessingContext: 'axis_id' is not set.")
        if self.filemanager is None:
            raise RuntimeError(
                "Cannot freeze ProcessingContext: 'filemanager' is not set."
            )
        return CompiledContext(vars(self))

    def for_context_from_context(self, owner):
        """Handle context presence for CompilationDatasetScope.from_context."""
        if self.dataset_root is None:
            raise ValueError('Compilation plate scope requires context.dataset_root.')
        return owner(Path(self.dataset_root))


class CompiledContext(ProcessingContext):
    """The compiler's immutable result for one axis value (or combination)."""

    def __init__(self, compiled_facts: dict[str, object]):
        object.__setattr__(self, "_compiled_facts", frozenset(compiled_facts))
        self.__dict__.update(compiled_facts)

    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError(
            f"{type(self).__name__} is immutable; cannot set {name!r}."
        )

    def compiled_facts(self) -> dict[str, object]:
        return {name: self.__dict__[name] for name in self._compiled_facts}

    def with_step_plans(
        self, step_plans: dict[int, CompiledStepPlan]
    ) -> CompiledContext:
        """Return this compiled context with its step plans replaced."""
        return CompiledContext(self.compiled_facts() | {"step_plans": step_plans})

    def executing(
        self,
        execution_runtime: WorkerLaneExecutionContext | None = None,
    ) -> ExecutingContext:
        """Start one execution of this compiled context."""
        return ExecutingContext(self, execution_runtime)


class ExecutingContext(CompiledContext):
    """One execution of a compiled context, with that execution's state.

    ``execution_runtime`` is the worker lane running it; dataset-scoped steps
    run in the parent without a lane.
    """

    def __init__(
        self,
        compiled: CompiledContext,
        execution_runtime: WorkerLaneExecutionContext | None = None,
    ):

        CompiledContext.__init__(self, compiled.compiled_facts())
        self.runtime_value_store = RuntimeValueStore()
        self.runtime_image_stack_cache = RuntimeImageStackCache()
        self.runtime_function_output_identity_cache = FunctionOutputIdentityCache()
        self.runtime_pattern_discovery_cache = RuntimePatternDiscoveryCache()
        self.runtime_source_binding_context_cache = RuntimeSourceBindingContextCache()
        self.completed_step_outputs = StepExecutionObservation.empty()
        self.debug_event_sink = NO_OP_DEBUG_EVENT_SINK
        self.execution_runtime = execution_runtime
        self._runtime_step_values: dict[type[object], object] | None = None
        self._runtime_source_workspace_projections: (
            WorkspaceSourceProjections | None
        ) = None
        if execution_runtime is not None:
            execution_runtime.install_debug_sink(self)

    def __setattr__(self, name: str, value: object) -> None:
        if name in self._compiled_facts:
            CompiledContext.__setattr__(self, name, value)
        object.__setattr__(self, name, value)

    def require_filemanager(self) -> FileManager:
        """Return the context's FileManager or fail loud if unbound."""
        if self.filemanager is None:
            raise ValueError("OpenHCS metadata requires a file manager.")
        return self.filemanager

    def require_metadata_cache(self):
        """Return the context's metadata cache or fail loud if undeclared."""
        if self.metadata_cache is None:
            raise ValueError("Produced metadata requires declared component labels.")
        return self.metadata_cache

    @property
    def runtime_source_workspace_projections(
        self,
    ) -> WorkspaceSourceProjections:
        """Hold the context's metadata owners; projection documents remain live."""
        authority = self._runtime_source_workspace_projections
        if authority is None or not authority.is_bound_to_context(self):
            authority = WorkspaceSourceProjections.from_context(
                self,
            )
            self._runtime_source_workspace_projections = authority
        return authority

    def require_execution_runtime(self):
        """Return this context's execution runtime or fail loud if unbound."""
        if self.execution_runtime is None:
            raise RuntimeError(
                "Streaming component domain requires ExecutingContext.execution_runtime "
                "for the multiprocessing axis."
            )
        return self.execution_runtime

    def execution_axis_count(self) -> int:
        """Return how many axis values this execution's lane runs; 0 without a lane."""
        if self.execution_runtime is None:
            return 0
        return len(self.execution_runtime.execution_axis_values)

    def require_admitted_source_workspace(self):
        """Verify microscope handler, input_dir, and filemanager are admitted and return the registry."""
        if (
            self.microscope_handler is None
            or self.input_dir is None
            or self.filemanager is None
        ):
            raise ValueError("Compiled execution lacks its admitted source workspace.")
        return self.filemanager.registry

    def matches_source_workspace(
        self,
        *,
        dataset_root,
        source: ExecutingContext,
        source_registry: Mapping,
    ) -> bool:
        """Whether this context shares the same admitted source domain and backend registry."""
        return not (
            self.dataset_root != dataset_root
            or self.input_dir != source.input_dir
            or self.workspace_path != source.workspace_path
            or self.microscope_handler is not source.microscope_handler
            or self.filemanager is None
            or self.filemanager.registry.keys() != source_registry.keys()
            or any(
                backend is not source_registry[name]
                for name, backend in self.filemanager.registry.items()
            )
        )

    def record_completed_step_outputs(
        self, observation: StepExecutionObservation
    ) -> None:
        """Own completed persisted facts across step cleanup and worker transfer."""

        if observation is self.completed_step_outputs:
            return
        self.completed_step_outputs = StepExecutionObservation.combine(
            (self.completed_step_outputs, observation)
        )

    def release_execution_image_cache(self) -> None:
        """Release image reuse storage without discarding runtime observations."""
        self.runtime_image_stack_cache.clear()

    @contextmanager
    def runtime_step_scope(self) -> Iterator[None]:
        """Own runtime-only values for exactly one FunctionStep invocation."""
        previous = self._runtime_step_values
        self._runtime_step_values = {}
        try:
            yield
        finally:
            self._runtime_step_values = previous

    def runtime_step_value(
        self,
        value_type: type[_RuntimeStepValue],
        *,
        factory: Callable[[], _RuntimeStepValue] | None = None,
    ) -> _RuntimeStepValue:
        """Resolve one declared runtime value shared within the active step."""
        values = self._runtime_step_values
        if values is None:
            raise RuntimeError("Runtime step values require an active FunctionStep.")
        value = values.get(value_type)
        if value is None:
            value = value_type() if factory is None else factory()
            values[value_type] = value
        return cast(_RuntimeStepValue, value)

    def record_runtime_step_outputs(
        self, observation: StepExecutionObservation
    ) -> None:
        """Retain exporter-owned output facts within the active step only."""

        values = self._runtime_step_values
        if values is None:
            raise RuntimeError(
                "Runtime output observations require an active FunctionStep."
            )
        values[StepExecutionObservation] = StepExecutionObservation.combine(
            (
                self.runtime_step_value(
                    StepExecutionObservation,
                    factory=StepExecutionObservation.empty,
                ),
                observation,
            )
        )

    @property
    def runtime_step_outputs(self) -> StepExecutionObservation | None:
        """Return derived output facts admitted during the active step."""

        if self._runtime_step_values is None:
            return None
        return self.runtime_step_value(
            StepExecutionObservation,
            factory=StepExecutionObservation.empty,
        )

    def install_debug_event_sink(self, debug_event_sink: DebugEventSink) -> None:
        """Install the debug sink selected for this execution context."""

        if not isinstance(debug_event_sink, DebugEventSink):
            raise TypeError(
                "debug_event_sink must be DebugEventSink, "
                f"got {type(debug_event_sink).__name__}."
            )
        self.debug_event_sink = debug_event_sink

    def for_context_observe_export_paths(self, owner, StepExecutionObservation, paths: Sequence[str]) -> None:
        """Handle context presence for CellProfilerImageSetNumbering.observe_export_paths."""
        if self.runtime_step_outputs is None:
            return
        numbers: dict[str, list[int]] = {}
        for (axis_id, _source_identity), number in owner._numbers.items():
            numbers.setdefault(axis_id, []).append(number)
        by_axis = MappingProxyType({axis_id: tuple(values) for axis_id, values in numbers.items()})
        self.record_runtime_step_outputs(StepExecutionObservation(MappingProxyType({}), sample_numbers_by_export_path=MappingProxyType({Path(path): by_axis for path in paths})))

    def resolve_virtual_source_path(self, source_path: str | Path) -> Path:
        """Resolve one virtual workspace path to its physical source path."""
        if self.filemanager is None:
            raise RuntimeError("Virtual workspace source resolution requires a runtime FileManager.")
        projection = self.runtime_source_workspace_projections.projection_if_available()
        if projection is None:
            return Path(source_path).resolve(strict=False)
        raw_path = str(source_path)
        return Path(
            projection.resolved_source_path_for(
                VirtualWorkspacePathLookup.from_paths(raw_path, raw_path),
                self.filemanager,
            )
        ).resolve(strict=False)


DebugExecutionContext.register(ExecutingContext)
