"""Where a pipeline step's main flow comes from.

A step reads either the main-flow result of the previous step or the
pipeline-start main flow (for example to compute tile positions from the
original images). Separately named images or other typed values are artifact
inputs, satisfied through step source bindings or prior artifact producers; they
are not another input source.

```python
step = FunctionStep(
    func=ashlar_compute_tile_positions_gpu,
    name="compute_positions",
    processing_config=LazyProcessingConfig(input_source=ReadPipelineStart),
)
```
"""
from __future__ import annotations


from abc import ABC, abstractmethod
from collections.abc import Callable, Iterable
from dataclasses import replace
from typing import ClassVar, TypeVar

from metaclass_registry import AutoRegisterMeta

_ResultT = TypeVar("_ResultT")


class InputSource(ABC, metaclass=AutoRegisterMeta):
    """Main-flow source of one step; ``name`` is its spelling in forms and on the wire."""

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[InputSource]]] = {}

    name: ClassVar[str | None] = None
    stage_label: ClassVar[str]

    @classmethod
    def handle_lower_module_batch(cls) -> bool:
        """Dispatch behavior for _lower_module_batch."""
        return False

    @classmethod
    @abstractmethod
    def combine_with(cls, other: type[InputSource]) -> type[InputSource]:
        """Combine two step input sources for a lowered batch."""

    @classmethod
    def merge_sources(cls, sources: Iterable[type[InputSource]]) -> type[InputSource]:
        """Return the combined input source across a batch of steps."""
        merged: type[InputSource] = ReadPreviousStep
        for source in sources:
            merged = merged.combine_with(source)
        return merged

    @classmethod
    @abstractmethod
    def active_source_bindings(cls, source_bindings: _ResultT) -> _ResultT:
        """Return source bindings active for this input source."""

    @classmethod
    @abstractmethod
    def public_step_source_bindings(
        cls,
        source_bindings: _ResultT,
        artifact_inputs: Iterable[object],
    ) -> _ResultT:
        """Project source bindings loaded beside this input source."""

    @classmethod
    @abstractmethod
    def source_component_keys(
        cls,
        load_keys: Callable[[], Iterable[_ResultT]],
    ) -> tuple[_ResultT, ...]:
        """Return pipeline-start component keys visible to this input source."""

    @classmethod
    @abstractmethod
    def assign_missing_read_backend(
        cls,
        step_plan,
        *,
        first_step_plan,
        zarr_backend: str,
        memory_backend: str,
    ) -> None:
        """Populate a step plan's missing read backend according to this source."""

    @classmethod
    @abstractmethod
    def resolve_main_input_dependency(
        cls,
        *,
        step_index: int,
        pipeline_start: Callable[[], _ResultT],
        resolve_previous: Callable[[], _ResultT],
    ) -> _ResultT:
        """Select pipeline-start or prior-step main input dependency."""

    @classmethod
    @abstractmethod
    def resolve_source_declarations(
        cls,
        *,
        step_index: int,
        main_flow_artifacts,
        build_start_declarations: Callable[[], _ResultT],
        keep_current: Callable[[], _ResultT],
    ) -> _ResultT:
        """Select pipeline-start or inherited main-flow source declarations."""


class ReadPreviousStep(InputSource):
    """Standard chaining: the previous step's main-flow result."""

    name = "previous"
    stage_label = "PREVIOUS_STEP"

    @classmethod
    def handle_lower_module_batch(cls) -> bool:
        return True

    @classmethod
    def combine_with(cls, other: type[InputSource]) -> type[InputSource]:
        return other

    @classmethod
    def active_source_bindings(cls, source_bindings: _ResultT) -> _ResultT:
        if source_bindings.enabled:
            return source_bindings
        return type(source_bindings)()

    @classmethod
    def public_step_source_bindings(
        cls,
        source_bindings: _ResultT,
        artifact_inputs: Iterable[object],
    ) -> _ResultT:
        direct_source_refs = tuple(
            spec.ref()
            for spec in artifact_inputs
            if source_bindings.binding_for_artifact_ref(spec.ref()) is not None
        )
        if not direct_source_refs:
            return source_bindings
        return replace(
            source_bindings.for_artifact_refs(direct_source_refs),
            enabled=True,
        )

    @classmethod
    def source_component_keys(
        cls,
        load_keys: Callable[[], Iterable[_ResultT]],
    ) -> tuple[_ResultT, ...]:
        del load_keys
        return ()

    @classmethod
    def assign_missing_read_backend(
        cls,
        step_plan,
        *,
        first_step_plan,
        zarr_backend: str,
        memory_backend: str,
    ) -> None:
        del first_step_plan, zarr_backend
        step_plan.read_backend = memory_backend

    @classmethod
    def resolve_main_input_dependency(
        cls,
        *,
        step_index: int,
        pipeline_start: Callable[[], _ResultT],
        resolve_previous: Callable[[], _ResultT],
    ) -> _ResultT:
        if step_index == 0:
            return pipeline_start()
        return resolve_previous()

    @classmethod
    def resolve_source_declarations(
        cls,
        *,
        step_index: int,
        main_flow_artifacts,
        build_start_declarations: Callable[[], _ResultT],
        keep_current: Callable[[], _ResultT],
    ) -> _ResultT:
        if step_index == 0 and not main_flow_artifacts:
            return build_start_declarations()
        return keep_current()


class ReadPipelineStart(InputSource):
    """The pipeline-start main flow, bypassing previous step results."""

    name = "start"
    stage_label = "PIPELINE_START"

    @classmethod
    def combine_with(cls, other: type[InputSource]) -> type[InputSource]:
        del other
        return ReadPipelineStart

    @classmethod
    def active_source_bindings(cls, source_bindings: _ResultT) -> _ResultT:
        return source_bindings

    @classmethod
    def public_step_source_bindings(
        cls,
        source_bindings: _ResultT,
        artifact_inputs: Iterable[object],
    ) -> _ResultT:
        del artifact_inputs
        return source_bindings

    @classmethod
    def source_component_keys(
        cls,
        load_keys: Callable[[], Iterable[_ResultT]],
    ) -> tuple[_ResultT, ...]:
        return tuple(load_keys())

    @classmethod
    def assign_missing_read_backend(
        cls,
        step_plan,
        *,
        first_step_plan,
        zarr_backend: str,
        memory_backend: str,
    ) -> None:
        del memory_backend
        if first_step_plan.has_input_conversion:
            step_plan.read_backend = zarr_backend
            step_plan.input_dir = first_step_plan.input_conversion.output_dir
        else:
            step_plan.read_backend = first_step_plan.read_backend

    @classmethod
    def resolve_main_input_dependency(
        cls,
        *,
        step_index: int,
        pipeline_start: Callable[[], _ResultT],
        resolve_previous: Callable[[], _ResultT],
    ) -> _ResultT:
        del step_index, resolve_previous
        return pipeline_start()

    @classmethod
    def resolve_source_declarations(
        cls,
        *,
        step_index: int,
        main_flow_artifacts,
        build_start_declarations: Callable[[], _ResultT],
        keep_current: Callable[[], _ResultT],
    ) -> _ResultT:
        del step_index, main_flow_artifacts, keep_current
        return build_start_declarations()
