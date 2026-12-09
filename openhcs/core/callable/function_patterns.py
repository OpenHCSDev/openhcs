"""Nominal helpers for OpenHCS function-pattern invocation identity.

FunctionStep accepts several pattern shapes: a callable, ``(callable, kwargs)``,
a list chain, or a dict keyed by component/group. The runtime already treats
each enabled callable position as the effective execution unit; this module
gives that unit a named identity for compile-time planning and runtime lookup.
"""
from __future__ import annotations


from collections.abc import Callable, Iterable, Mapping, Sequence
from contextlib import AbstractContextManager, nullcontext
from dataclasses import dataclass, field, fields, replace
from functools import partial
from enum import Enum
from typing import Any


from arraybridge import MemoryType
from arraybridge.devices import HOST, Device
from arraypipe.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactPlan,
)
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from arraypipe.payload.runtime_slice_memory import uses_accelerator
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection

from openhcs.core.callable.function_pattern_syntax import (
    DeclaredPathResolver,
    InvocationArtifactInputProjectionKey,
    NormalizedFunctionItem,
    RuntimeKwargItems,
)

from openhcs.core.artifacts.input_projection import ArtifactInputProjectionPlan


@dataclass(frozen=True, kw_only=True)
class StepIndexStepNameMixin:
    """Shared step_index, step_name, axis_id declarations."""

    __slots__ = ()

    step_index: int
    step_name: str
    axis_id: str


@dataclass(frozen=True)
class RuntimeParameterBinding:
    """Compile-resolved runtime parameter value for one callable invocation."""

    parameter_name: str
    value: object

    def __post_init__(self) -> None:
        if not self.parameter_name:
            raise ValueError("Runtime parameter binding name cannot be empty.")


class RuntimeInvocationDomain(str, Enum):
    """Compiled runtime domain for one callable invocation or group."""

    SOURCE_ANCHORED = "source_anchored"
    ARTIFACT_MANAGED = "artifact_managed"

    @classmethod
    def from_invocation(
        cls,
        invocation: CompiledFunctionInvocation,
    ) -> RuntimeInvocationDomain:
        stored_input_refs = frozenset(
            ref
            for edge in invocation.artifact_input_edges
            for ref in edge.stored_artifact_refs()
        )
        owner_refs = invocation.contract.lifecycle_anchor_owner_inputs.ref_set()
        return (
            cls.ARTIFACT_MANAGED
            if owner_refs and owner_refs <= stored_input_refs
            else cls.SOURCE_ANCHORED
        )

    @classmethod
    def from_invocations(
        cls,
        invocations: tuple[CompiledFunctionInvocation, ...],
    ) -> RuntimeInvocationDomain:
        if invocations and all(
            invocation.runtime_domain is cls.ARTIFACT_MANAGED
            for invocation in invocations
        ):
            return cls.ARTIFACT_MANAGED
        return cls.SOURCE_ANCHORED

    def select_lifecycle_anchors(
        self,
        anchors: Sequence,
    ) -> Sequence:
        """Return lifecycle anchors needed to execute this runtime domain."""
        if self is RuntimeInvocationDomain.ARTIFACT_MANAGED:
            return anchors[:1]
        return anchors


class MainFlowInputProjection(str, Enum):
    """Compile-resolved projection of the current main-flow payload."""

    DECLARED_SOURCE_IMAGE = "declared_source_image"
    COMPLETE_PAYLOAD = "complete_payload"

    @property
    def passes_complete_payload(self) -> bool:
        return self is MainFlowInputProjection.COMPLETE_PAYLOAD

    def project_payload(self, payload, source_name: str):
        if self is MainFlowInputProjection.COMPLETE_PAYLOAD:
            return payload
        return payload.project_declared_source(source_name)


@dataclass(frozen=True)
class InvocationArtifactInputEdgePlan:
    """Exact invocation-owned artifact input occurrence."""

    key: InvocationArtifactInputProjectionKey
    spec: ArtifactSpec
    storage_plan: ArtifactInputPlan | None = field(compare=False)
    projection: ArtifactInputProjectionPlan | None
    main_flow_projection: MainFlowInputProjection | None = None

    @property
    def reads_stored_records(self) -> bool:
        """The edge is fed by records of a stored producer, through a projection."""
        return self.storage_plan is not None and self.projection is not None

    @staticmethod
    def storage_plans_by_ref(
        edges: Iterable[InvocationArtifactInputEdgePlan],
    ) -> dict[Any, ArtifactInputPlan]:
        """Collect stored artifact input plans keyed by their artifact ref."""
        return {
            edge.storage_plan.ref(): edge.storage_plan
            for edge in edges
            if edge.storage_plan is not None
        }

    def main_flow_source_image_name(
        self,
        *,
        spec: ArtifactSpec,
        projected_binding: Any,
        measurement_payload: Any,
        image_strategy: Any,
    ) -> str:
        """Resolve the measurement source-image name for this artifact input edge."""
        if self.main_flow_projection is not None:
            return image_strategy.source_image_name(
                spec,
                projected_binding.main_flow_value(
                    spec,
                    projection=self.main_flow_projection,
                ),
            )
        return image_strategy.source_image_name_from_value(measurement_payload)

    @staticmethod
    def source_projection(
        spec: ArtifactSpec,
        main_flow_artifacts: ArtifactSpecCollection,
        invocation_sources: ArtifactSpecCollection,
    ) -> MainFlowInputProjection | None:
        """Derive the primary source role independently of its pixel producer."""
        main_flow_refs = main_flow_artifacts.ref_set()
        if spec.ref() not in main_flow_refs or spec.ref() not in invocation_sources.ref_set():
            return None
        return (
            MainFlowInputProjection.COMPLETE_PAYLOAD
            if len(main_flow_refs) == 1
            else MainFlowInputProjection.DECLARED_SOURCE_IMAGE
        )

    @classmethod
    def from_source_declarations(
        cls,
        *,
        key: InvocationArtifactInputProjectionKey,
        spec: ArtifactSpec,
        main_flow_artifacts: ArtifactSpecCollection,
        invocation_sources: ArtifactSpecCollection,
        metadata_available: bool = False,
        source_binding_available: bool = False,
    ) -> InvocationArtifactInputEdgePlan:
        """Project one unstored source occurrence from its exact declarations."""

        main_flow_projection = cls.source_projection(
            spec, main_flow_artifacts, invocation_sources,
        )
        edge_type = (
            CompiledMetadataArtifactInputEdgePlan
            if metadata_available and main_flow_projection is None and not source_binding_available
            else cls
        )
        return edge_type(
            key=key,
            spec=spec,
            storage_plan=None,
            projection=None,
            main_flow_projection=main_flow_projection,
        )

    def stored_artifact_refs(self):
        """Return ``(spec.ref(),)`` when supplied by producer storage, else ``()``."""
        return () if self.storage_plan is None else (self.spec.ref(),)

    def requires_current_image_carrier(
        self, source_bindings: CompiledSourceBindingPlan,
    ) -> bool:
        """Whether this unstored input consumes declared current source pixels."""
        if self.storage_plan is not None:
            return False
        binding = source_bindings.binding_for_artifact_ref(self.spec.ref())
        return binding is not None and binding.requires_current_pixels

    def requires_callable_binding(self) -> bool:
        """Admit parameter-bearing sources and validate every stored argument."""
        return bool(self.spec.as_parameter_binding_tuple()) or (
            self.storage_plan is not None and self.main_flow_projection is None
        )

    def load_projected_values(
        self,
        scope,
        source_payload: object,
        *,
        make_runtime_value,
    ) -> tuple[object, ...]:
        """Load or resolve runtime values for this compiled input edge."""
        if self.storage_plan is not None and self.main_flow_projection is None:
            return scope.load_artifact_input(self.spec.name, self)
        return (
            make_runtime_value(
                self.spec,
                self.resolve_unstored_payload(scope, source_payload),
            ),
        )

    def resolve_unstored_payload(
        self,
        scope: FunctionCoreExecutor,
        primary_source_payload: object,
        *,
        request: RuntimeAdapterRequest | None = None,
    ) -> object:
        """Admit pre-call input pixels through their exact compiled origin."""
        request = (
            scope.runtime_adapter_request(primary_source_payload)
            if request is None else request
        )
        loaded_payload = scope.loaded_source_artifact_payload(request, self)
        if loaded_payload is not None:
            return loaded_payload
        return scope.declared_source_payload(
            self.spec.ref(), primary_source_payload, loaded_artifact_payloads={},
            request=request,
        )

    def __post_init__(self) -> None:
        if self.main_flow_projection is not None and not isinstance(
            self.main_flow_projection,
            MainFlowInputProjection,
        ):
            raise TypeError(
                "Invocation artifact input edge main_flow_projection must be a "
                "MainFlowInputProjection or None, got "
                f"{type(self.main_flow_projection).__name__}."
            )
        if (self.storage_plan is None) != (self.projection is None):
            raise ValueError(
                "Invocation artifact input edge storage and projection must be "
                "declared together."
            )
        if self.storage_plan is None:
            return
        storage_ref = self.storage_plan.ref()
        if self.spec.ref() != storage_ref:
            raise ValueError(
                f"Invocation input edge declaration {self.spec.ref()!r} "
                f"does not match storage plan {storage_ref!r}."
            )
        self.projection.validate_storage_plan(self.storage_plan)

    @classmethod
    def for_edge_artifact_execution_requests(cls, group_refs, discovered_keys, candidate_scopes, scope) -> None:
        """Handle edge presence for FunctionStepExecutor.artifact_execution_requests."""
        if cls.storage_plan is None or not (cls.main_flow_projection is not None or cls.spec.ref() in group_refs):
            return
        discovered_keys.extend((candidate.value_text for candidate in candidate_scopes(cls, scope)))

    def for_edge_artifact_value(self, source_binding):
        """Handle edge presence for RuntimeInputBindingRequest.artifact_value."""
        return source_binding if self.storage_plan is None else None

    def unprojected_storage_edge(self, primary_projection):
        """Handle edge presence for RuntimeInputBindingRequest.artifact_value."""
        return self if self.storage_plan is not None and primary_projection is None else None

    def as_main_flow_edge_tuple(self) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Return ``(self,)`` when this edge carries a main-flow projection, else ``()``."""
        return () if self.main_flow_projection is None else (self,)

    def for_edge_from_group_invocation(self, declared_source_bindings, active_source_bindings):
        """Handle edge presence for FunctionCoreExecutor.from_group_invocation."""
        return self.main_flow_projection is not None and declared_source_bindings.declares_artifact_ref(self.spec.ref()) and (not active_source_bindings.declares_artifact_ref(self.spec.ref()))

    def require_main_flow_represented(self) -> None:
        """Handle edge presence for FunctionCoreExecutor.from_group_invocation."""
        if self.storage_plan is not None:
            raise ValueError(f'Stored primary input {self.spec.ref()!r} is not represented by this main-flow payload; its producer cannot substitute for the current payload epoch.')

    def for_edge_image_request(self, spec, adapter):
        """Handle edge presence for CellProfilerModuleExecutor._image_request."""
        return self.storage_plan is None and adapter.request.source_binding_plan.declares_artifact_ref(spec.ref())

    def for_edge_main_flow_input_refs(self, source_bindings) -> bool:
        """Handle edge presence for CompiledFunctionGroup._main_flow_input_refs."""
        return self.main_flow_projection is not None or self.requires_current_image_carrier(source_bindings)

    def for_edge_records_for_input_edge(self, owner, axis_id: str, backend: str, records):
        """Handle edge presence for RuntimeArtifactQuery.records_for_input_edge."""
        if self.storage_plan is None:
            return ()
        queries = self.projection.producer_selection_scope.queries_for_input_plan(
            owner,
            axis_id=axis_id,
            input_plan=self.storage_plan,
            backend=backend,
        )
        return tuple((record for query in queries for record in records if query.matches(record)))

    def for_edge_rows_for_step(self, claimed_plans: list[ArtifactPlan]) -> None:
        """Handle edge presence for ArtifactPlanViewModel._rows_for_step."""
        if self.storage_plan is not None:
            claimed_plans.append(self.storage_plan)

    def for_edge_select_inputs(self, input_plans, owner: CompiledFunctionInvocation) -> None:
        """Handle edge presence for CompiledFunctionInvocation.select_inputs."""
        if self.storage_plan is None:
            return
        if input_plans.get(self.storage_plan.ref()) != self.storage_plan:
            raise ValueError(f'Compiled invocation {owner.key!r} input plan {self.storage_plan.ref()!r} is unavailable in this step.')

    def _collect_stored_primary_source_edge(
        self,
        collected: list[InvocationArtifactInputEdgePlan],
    ) -> None:
        if (
            self.main_flow_projection is not None
            and self.spec.artifact_type.carries_source_image_context
        ):
            collected.append(self)

    def requests_producer_output(
        self,
        output_group_scope_sources: object,
        producer_scope_id: str,
    ) -> bool:
        """Whether this input edge requests a main-flow output from ``producer_scope_id``."""
        return self.main_flow_projection is not None or (
            self.spec.is_anonymous_group_scope_source(output_group_scope_sources)
            and self.storage_plan is not None
            and self.storage_plan.source_step_scope_id == producer_scope_id
        )

    @classmethod
    def stored_primary_source_edges(
        cls,
        edges: Iterable[InvocationArtifactInputEdgePlan],
    ) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Select stored primary source image edges from a compiled edge sequence."""
        collected: list[InvocationArtifactInputEdgePlan] = []
        for edge in edges:
            edge._collect_stored_primary_source_edge(collected)
        return tuple(collected)

    def lacks_storage_plan(self) -> bool:
        """Handle edge presence for CompiledFunctionGroup.stored_primary_input_edges_for_component."""
        return self.storage_plan is None

    def validate_scope_availability(self, *, spans_dataset: bool) -> None:
        """Validate this edge's projection against its storage plan when both exist."""
        if self.storage_plan is None or self.projection is None:
            return
        if spans_dataset:
            self.projection.validate_complete_producer_projection(self.storage_plan)
        else:
            self.projection.validate_axis_projection(self.storage_plan)

    def for_edge_answer_uses_pipeline_start_anchors(self, binding, ref, owner, SourceUniverseRequest, request):
        """Handle edge presence for PipelineStartInput.answer_uses_pipeline_start_anchors."""
        if self.storage_plan is not None or self.main_flow_projection is None or owner.group_data.main_flow_source_binding_plan.binding_for_artifact_ref(ref) != binding:
            return None
        payload = owner.invocation.convert_input(owner.group_data.main_data_stack, owner.source_memory_type)
        payload = self.main_flow_projection.project_payload(payload, ref.name)
        metadata = payload.metadata
        if not metadata.persists_whole_image() and metadata.plane_axis.one_plane_per_source_binding:
            return None
        member_count = RuntimeSliceProjection.slice_count_from_values((payload,))
        payload = SourceUniverseRequest.admit_source_artifact_cohort(payload, source_binding_plan=request.source_binding_plan, member_count=member_count if member_count is not None else 1)
        projection = RuntimePlaneAxisValueProjection.from_projector(
            request.plane_projection, RuntimeSlicePlaneAxis, ()
        )
        if projection is not None:
            payload = projection.project_value(
                payload, RuntimeSliceProjection
            )
        return payload


@dataclass(frozen=True)
class CompiledMetadataArtifactInputEdgePlan(InvocationArtifactInputEdgePlan):
    """Metadata occurrence backed only by its invocation's injected kwarg."""

    def resolve_unstored_payload(
        self,
        scope: FunctionCoreExecutor,
        primary_source_payload: object,
        *,
        request: RuntimeAdapterRequest | None = None,
    ) -> object:
        return scope.invocation.artifact_parameter_value(self.spec)


@dataclass(frozen=True)
class CompiledFunctionInvocation(NormalizedFunctionItem):
    """Executable compiler output for one callable in a function pattern."""

    artifact_output_plans: tuple[ArtifactOutputPlan, ...] = ()
    artifact_input_edges: tuple[InvocationArtifactInputEdgePlan, ...] = ()
    runtime_parameter_bindings: tuple[RuntimeParameterBinding, ...] = ()
    input_device: Device = HOST
    execution_device: Device | None = None
    runtime_callable: Callable = field(
        init=False,
        repr=False,
        compare=False,
    )
    runtime_kwargs: RuntimeKwargItems = field(
        init=False,
        repr=False,
        compare=False,
    )
    primary_input_parameter_name: str | None = field(
        init=False,
        repr=False,
        compare=False,
    )
    adapter_parameter_name: str | None = field(
        init=False,
        repr=False,
        compare=False,
    )
    _main_flow_argument: Callable | None = field(
        init=False,
        repr=False,
        compare=False,
    )
    _main_flow_output_source: Callable | None = field(
        init=False,
        repr=False,
        compare=False,
    )
    _input_memory_type: MemoryType | None = field(
        init=False,
        repr=False,
        compare=False,
    )
    _execution_memory_type: MemoryType | None = field(
        init=False,
        repr=False,
        compare=False,
    )

    def __post_init__(self) -> None:
        expected_edge_keys = InvocationArtifactInputProjectionKey.for_input_count(
            self.key,
            len(self.artifact_input_edges),
        )
        actual_edge_keys = tuple(edge.key for edge in self.artifact_input_edges)
        if actual_edge_keys != expected_edge_keys:
            raise ValueError(
                f"Compiled invocation {self.key!r} artifact input edge order does "
                f"not match its compiled positions; expected {expected_edge_keys!r}, "
                f"got {actual_edge_keys!r}."
            )
        if any(
            False
            for plan in self.artifact_output_plans
        ):
            raise TypeError(
                "Compiled artifact outputs must be ArtifactOutputPlan values."
            )

        kwargs = dict(self.kwargs)
        for binding in self.runtime_parameter_bindings:
            kwargs[binding.parameter_name] = binding.value
        adapter = self.contract.runtime_adapter
        declaration = self.contract.processing_contract
        object.__setattr__(
            self,
            "runtime_kwargs",
            tuple(kwargs.items()),
        )
        object.__setattr__(
            self,
            "runtime_callable",
            self.contract.resolve_runtime_callable(),
        )
        object.__setattr__(
            self,
            "primary_input_parameter_name",
            self.contract.primary_input_parameter_name,
        )
        object.__setattr__(
            self,
            "adapter_parameter_name",
            None if adapter is None else adapter.parameter_name,
        )
        object.__setattr__(
            self,
            "_main_flow_argument",
            (
                None
                if declaration is None
                else partial(declaration.main_flow_call_argument, self.contract)
            ),
        )
        object.__setattr__(
            self,
            "_main_flow_output_source",
            (
                None
                if declaration is None
                else declaration.main_flow_output_source_payload
            ),
        )
        input_memory_type = None
        if (
            self.contract.input_memory_type is not None
            and self.contract.output_memory_type is not None
        ):
            input_declaration, _ = self.contract.require_memory_types(
                callable_label=(
                    f"{self.contract.function_name}"
                    f"[{self.key.group_key}:{self.key.position}]"
                ),
            )
            input_memory_type = MemoryType(input_declaration)
        object.__setattr__(self, "_input_memory_type", input_memory_type)
        object.__setattr__(
            self,
            "_execution_memory_type",
            self.contract.require_execution_memory_type(),
        )

    def __reduce__(self) -> tuple[Callable, tuple]:
        """Rebind process-local executable state from declaration-only transport."""
        constructor_values = {
            declared.name: getattr(self, declared.name)
            for declared in fields(self)
            if declared.init
        }
        return partial(type(self), **constructor_values), ()

    def with_device_assignment(
        self,
        assignment: FrameworkDeviceAssignment,
    ) -> CompiledFunctionInvocation:
        """Bind this immutable invocation at the compiler's placement boundary."""
        if self.contract.execution_scope.spans_dataset:
            input_device = HOST
        else:
            input_memory_type, _ = self.contract.require_memory_types()
            input_device = assignment.device_for(MemoryType(input_memory_type))
        return replace(
            self,
            input_device=input_device,
            execution_device=(
                None
                if self._execution_memory_type is None
                else assignment.device_for(self._execution_memory_type)
            ),
        )

    def convert_input(self, payload: object, source_memory_type: str) -> object:
        """Place the active predecessor's image on the compiled input domain.

        Main-flow values of other kinds have no pixels to place.
        """
        if self._input_memory_type is None:
            self.contract.require_memory_types()
        return as_runtime_value(payload).convert_for_invocation(
            source_memory_type=source_memory_type,
            target_memory_type=self._input_memory_type,
            target_device=self.input_device,
        )

    def main_flow_call_argument(self, source_payload: object) -> object:
        """Apply the captured processing declaration to current request pixels."""
        if self._main_flow_argument is None:
            self.contract.require_processing_contract()
        return self._main_flow_argument(source_payload)

    def main_flow_output_source_payload(self, source_payload: object) -> object:
        """Apply the captured output-domain operation at its live callback epoch."""
        if self._main_flow_output_source is None:
            self.contract.require_processing_contract()
        return self._main_flow_output_source(source_payload)

    def execution_device_scope(self) -> AbstractContextManager[None]:
        """Enter the fixed device while retaining a fresh per-call scope lifetime."""
        memory_type = self._execution_memory_type
        if memory_type is None or not uses_accelerator(memory_type):
            return nullcontext()
        if self.execution_device is None:
            raise ValueError(
                f"No compiled device assignment exists for {memory_type.value!r}."
            )
        return memory_type.library.device_scope(self.execution_device)

    @property
    def input_memory_type(self) -> str | None:
        """Declared input memory type from the callable contract."""
        return self.contract.input_memory_type

    @property
    def output_memory_type(self) -> str | None:
        """Declared output memory type from the callable contract."""
        return self.contract.output_memory_type

    @property
    def execution_memory_type(self) -> str | None:
        """Declared execution memory type from the callable contract."""
        return self.contract.execution_memory_type

    def output_plans_for_component(
        self,
        execution_scope: ComponentGroupScope,
        component_key: str | None,
    ) -> tuple[ArtifactOutputPlan, ...] | None:
        """Select output lineage, or reject an inactive adapter invocation."""

        active_outputs = []
        for output_plan in self.artifact_output_plans:
            projected = output_plan.for_execution_scope(
                execution_scope,
                component_key,
            )
            if projected is None:
                continue
            declared_output = self.contract.artifact_outputs.by_ref(output_plan.ref())
            if declared_output is None:
                raise ValueError(
                    f"Compiled invocation {self.key!r} has no declaration for "
                    f"output plan {output_plan.ref()!r}."
                )
            if declared_output.participates_in_group_scope_sources(
                projected.group_scope_sources()
            ):
                active_outputs.append(projected)
        if self.adapter_records_artifact_outputs and not active_outputs:
            return None
        return tuple(active_outputs)

    def input_edges_for_outputs(
        self,
        active_outputs: Sequence[ArtifactOutputPlan],
    ) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Derive sparse occurrences while retaining their original ABI indices."""
        compiled_group_scope_sources = frozenset(
            source_ref
            for output_plan in self.artifact_output_plans
            for source_ref in output_plan.group_scope_sources()
        )
        active_group_scope_sources = frozenset(
            source_ref
            for output_plan in active_outputs
            for source_ref in output_plan.group_scope_sources()
        )
        active_outputs_require_complete_inputs = not active_outputs or any(
            not output_plan.group_scope_sources() for output_plan in active_outputs
        )
        active_edges = (
            self.artifact_input_edges
            if active_outputs_require_complete_inputs
            else tuple(
                edge
                for edge in self.artifact_input_edges
                if not (
                    (
                        edge_group_scope_sources := compiled_group_scope_sources.intersection(
                            (edge.spec.ref(), *edge.spec.dependency_refs())
                        )
                    )
                    and edge_group_scope_sources.isdisjoint(active_group_scope_sources)
                )
            )
        )
        return active_edges

    def select_inputs(
        self,
        input_plans: Mapping[ArtifactSpecRef, ArtifactInputPlan],
        *,
        active_output_plans: Sequence[ArtifactOutputPlan] | None = None,
    ) -> dict[InvocationArtifactInputProjectionKey, InvocationArtifactInputEdgePlan]:
        """Validate the complete input owner before selecting active occurrences."""
        ArtifactInputPlan.require_exact_map(
            input_plans,
            boundary=f"Compiled invocation {self.key!r} received input plan",
        )
        for edge in self.artifact_input_edges:
            edge.for_edge_select_inputs(input_plans, self)
        active_edges = (
            self.artifact_input_edges
            if active_output_plans is None
            else self.input_edges_for_outputs(active_output_plans)
        )
        return {edge.key: edge for edge in active_edges}

    def with_artifact_input_edges(
        self,
        edges: Sequence[InvocationArtifactInputEdgePlan],
    ) -> CompiledFunctionInvocation:
        """Return this invocation with its exact compiled input-edge projections."""

        return replace(self, artifact_input_edges=tuple(edges))

    def select_outputs(
        self,
        output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
        *,
        compiled_output_plans: Sequence[ArtifactOutputPlan] | None = None,
    ) -> dict[ArtifactSpecRef, ArtifactOutputPlan]:
        """Select runtime storage against this invocation's active output owner."""
        ArtifactOutputPlan.require_exact_map(
            output_plans,
            boundary=f"Compiled invocation {self.key!r} received output plan",
        )
        active_outputs = (
            self.artifact_output_plans
            if compiled_output_plans is None
            else compiled_output_plans
        )
        if any(False for plan in active_outputs):
            raise TypeError("Compiled artifact outputs must be ArtifactOutputPlan values.")
        selected: dict[ArtifactSpecRef, ArtifactOutputPlan] = {}
        for compiled_plan in active_outputs:
            runtime_plan = output_plans.get(compiled_plan.ref())
            if runtime_plan is None:
                raise ValueError(
                    f"Compiled invocation {self.key!r} output plan "
                    f"{compiled_plan.ref()!r} "
                    "is unavailable in this step."
                )
            if runtime_plan != compiled_plan:
                single_group_key = runtime_plan.require_single_group_key()
                expected_projection = (
                    compiled_plan.for_ungrouped_invocation()
                    if single_group_key is None
                    else compiled_plan.for_invocation_group(single_group_key)
                )
                if runtime_plan != expected_projection:
                    raise ValueError(
                        f"Compiled invocation {self.key!r} output plan "
                        f"{compiled_plan.ref()!r} has a runtime projection that "
                        "differs from its compiled owner."
                    )
            selected[runtime_plan.ref()] = runtime_plan
        return selected

    @property
    def runtime_domain(self) -> RuntimeInvocationDomain:
        """Return the compiled runtime invocation domain."""
        return RuntimeInvocationDomain.from_invocation(self)

    @property
    def adapter_manages_artifact_inputs(self) -> bool:
        """Return whether the callable adapter loads its declared artifact inputs."""
        runtime_adapter = self.contract.runtime_adapter
        return bool(
            runtime_adapter is not None
            and runtime_adapter.manages_artifact_inputs
            and self.artifact_input_edges
        )

    @property
    def adapter_records_artifact_outputs(self) -> bool:
        """Return whether this invocation's adapter records selected outputs."""
        return bool(
            self.artifact_output_plans
            and self.contract.artifact_output_policy.records_outputs
        )

    @property
    def main_flow_output_plans(self) -> tuple[ArtifactOutputPlan, ...]:
        """Return compiled outputs that publish canonical image flow."""

        canonical_refs = frozenset(
            spec.ref() for spec in self.contract.canonical_return_output_specs
        )
        return tuple(
            plan for plan in self.artifact_output_plans if plan.ref() in canonical_refs
        )

    def proves_payload_axis(
        self,
        requirement: PayloadAxisRequirement,
    ) -> bool:
        """Return whether this declaration proves the required payload axis."""

        transition = self.contract.payload_axis_transition
        return transition is not None and transition.proves(requirement)

    @classmethod
    def from_normalized_item(
        cls,
        item: NormalizedFunctionItem,
        graph: ArtifactGraph,
        input_plans: Mapping[ArtifactSpecRef, ArtifactInputPlan],
        output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
        runtime_parameter_bindings: Sequence[RuntimeParameterBinding],
        path_resolver: DeclaredPathResolver,
    ) -> CompiledFunctionInvocation:
        """Compile one graph-resolved item; the graph owns its contract and declarations."""
        artifact_selector = graph.invocation_declarations[item.key]
        artifact_input_plans = artifact_selector.select_plans(
            ArtifactInputPlan,
            input_plans,
        )
        user_kwargs, compiled_runtime_bindings = _compile_runtime_parameter_bindings(
            item.kwargs,
            runtime_parameter_bindings,
            (
                *item.contract.runtime_bound_parameter_names,
                *item.contract.config_bound_parameter_names,
            ),
        )
        public_kwargs = path_resolver.resolve_contract_paths(item.contract, user_kwargs)
        runtime_loaded_input_refs = frozenset(plan.ref() for plan in artifact_input_plans)
        validated_kwargs = item.contract.validate_public_kwargs(
            public_kwargs,
            runtime_loaded_artifact_parameter_names=(
                parameter_name
                for spec in item.contract.artifact_inputs
                if spec.ref() in runtime_loaded_input_refs
                for parameter_name in spec.iter_parameter_name()
            ),
        )
        return cls(
            key=item.key,
            contract=item.contract,
            kwargs=validated_kwargs,
            artifact_output_plans=artifact_selector.select_plans(
                ArtifactOutputPlan,
                output_plans,
            ),
            runtime_parameter_bindings=compiled_runtime_bindings,
        )


def _compile_runtime_parameter_bindings(
    kwargs: RuntimeKwargItems,
    runtime_parameter_bindings: Sequence[RuntimeParameterBinding],
    accepted_parameter_names: Sequence[str],
) -> tuple[RuntimeKwargItems, tuple[RuntimeParameterBinding, ...]]:
    """Move config-owned runtime parameters out of callable kwargs."""
    accepted_parameter_name_set = frozenset(accepted_parameter_names)
    if not runtime_parameter_bindings or not accepted_parameter_name_set:
        return kwargs, ()

    remaining_kwargs = dict(kwargs)
    compiled_bindings: list[RuntimeParameterBinding] = []
    for binding in runtime_parameter_bindings:
        if binding.parameter_name not in accepted_parameter_name_set:
            continue
        if binding.parameter_name in remaining_kwargs:
            value = remaining_kwargs.pop(binding.parameter_name)
        else:
            value = binding.value
        compiled_bindings.append(
            RuntimeParameterBinding(
                parameter_name=binding.parameter_name,
                value=value,
            )
        )
    return tuple(remaining_kwargs.items()), tuple(compiled_bindings)
