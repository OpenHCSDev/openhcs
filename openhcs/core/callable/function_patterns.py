"""Nominal helpers for OpenHCS function-pattern invocation identity.

FunctionStep accepts several pattern shapes: a callable, ``(callable, kwargs)``,
a list chain, or a dict keyed by component/group. The runtime already treats
each enabled callable position as the effective execution unit; this module
gives that unit a named identity for compile-time planning and runtime lookup.
"""
from __future__ import annotations


from abc import ABC, abstractmethod
from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from contextlib import AbstractContextManager, nullcontext
from dataclasses import dataclass, field, fields, replace
from functools import partial
from enum import Enum
from pathlib import Path
from typing import Any, TypeAlias


from arraybridge import MemoryType
from arraybridge.devices import HOST, Device
from arraybridge.libraries import AcceleratorDevices
from formbridge.pattern_metadata import PatternScopeToken
from python_introspect import Enableable

from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactPlan,
)
from openhcs.core.artifacts.specs import ArtifactSpecAccumulator
from openhcs.core.callable.callable_declarations import (
    FunctionStepExecutionScope,
    ImagePayloadConsumption,
)
from openhcs.core.payload.aligned_image_payload import (
    AlignedImageSliceContext,
    ImagePayloadStackComposition,
)
from openhcs.core.callable.callable_contract import CallableProjection
from openhcs.core.callable.processing_preparation import CallablePreparation
from openhcs.core.callable.function_reference import FunctionReference
from openhcs.core.payload.runtime_image_values import project_image_mask_to_data_domain
from openhcs.core.payload.runtime_image_values import ImagePayload, owned_runtime_value
from openhcs.core.artifacts.input_projection import ArtifactInputProjectionPlan
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection


@dataclass(frozen=True, kw_only=True)
class StepIndexStepNameMixin:
    """Shared step_index, step_name, axis_id declarations."""

    __slots__ = ()

    step_index: int
    step_name: str
    axis_id: str


FunctionPatternCallable: TypeAlias = Callable | FunctionReference
FunctionPatternSyntax: TypeAlias = Callable | tuple | list | dict
FunctionGroupKey: TypeAlias = Hashable
RuntimeKwargMap: TypeAlias = Mapping
RuntimeKwargItems: TypeAlias = tuple[tuple, ...]
GroupedPatternMap: TypeAlias = dict[FunctionGroupKey, Sequence]
JsonScalar: TypeAlias = str | int | float | bool | None
RuntimeComponentValue: TypeAlias = JsonScalar
DEFAULT_GROUP_KEY = "default"


@dataclass(frozen=True)
class RuntimeParameterBinding:
    """Compile-resolved runtime parameter value for one callable invocation."""

    parameter_name: str
    value: object

    def __post_init__(self) -> None:
        if not self.parameter_name:
            raise ValueError("Runtime parameter binding name cannot be empty.")


@dataclass(frozen=True)
class RuntimeCallableKwargPolicy:
    """Classify FunctionStep item kwargs before runtime invocation."""

    enableable_type: type[Enableable] = Enableable
    scope_token_type: type[PatternScopeToken] = PatternScopeToken

    def item_is_disabled(self, kwargs: RuntimeKwargMap) -> bool:
        """Return whether an item should be removed from the function pattern."""
        return self.enableable_type.disabled_in(kwargs)

    def invocation_items(
        self,
        kwargs: RuntimeKwargMap,
    ) -> RuntimeKwargItems:
        """Return kwargs that are passed to the user callable."""
        return tuple(
            (key, value)
            for key, value in kwargs.items()
            if not self._is_control_key(key)
        )

    def _is_control_key(self, key: object) -> bool:
        return self.enableable_type.is_parameter_key(
            key
        ) or self.scope_token_type.is_key(key)


RUNTIME_CALLABLE_KWARG_POLICY = RuntimeCallableKwargPolicy()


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


@dataclass(frozen=True, kw_only=True)
class FunctionNameGroupKeyMixin:
    """Shared function_name, group_key, position declarations."""

    __slots__ = ()

    function_name: str
    group_key: str
    position: int


@dataclass(frozen=True, kw_only=True)
class FunctionInvocationKey(FunctionNameGroupKeyMixin):
    """Stable identity for one callable position inside a function pattern."""

    def runtime_group_key(self, component_value: RuntimeComponentValue) -> str | None:
        """Return runtime artifact group identity for this invocation."""

        if self.group_key == DEFAULT_GROUP_KEY:
            if component_value is None:
                return None
            return str(component_value)
        return self.group_key

    @classmethod
    def from_contract(
        cls, contract: CallableContract, group_key: FunctionGroupKey, position: int
    ) -> FunctionInvocationKey:
        return cls(
            function_name=contract.function_name,
            group_key=str(group_key),
            position=position,
        )


@dataclass(frozen=True)
class InvocationArtifactInputProjectionKey:
    """Stable identity for one invocation-to-artifact input edge."""

    invocation_key: FunctionInvocationKey
    input_index: int

    def __post_init__(self) -> None:
        if isinstance(self.input_index, bool) or self.input_index < 0:
            raise ValueError(
                "Invocation artifact input projection input_index must be a "
                f"non-negative integer, got {self.input_index!r}."
            )

    @classmethod
    def for_input_count(
        cls,
        invocation_key: FunctionInvocationKey,
        input_count: int,
    ) -> tuple[InvocationArtifactInputProjectionKey, ...]:
        """Return exact edge identities in compiled input order."""

        if type(input_count) is not int or input_count < 0:
            raise ValueError("Compiled input count must be a non-negative integer.")
        return tuple(
            cls(invocation_key=invocation_key, input_index=input_index)
            for input_index in range(input_count)
        )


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

    def for_edge_artifact_value_2(self, primary_projection):
        """Handle edge presence for RuntimeInputBindingRequest.artifact_value."""
        return self if self.storage_plan is not None and primary_projection is None else None

    def as_main_flow_edge_tuple(self) -> tuple[InvocationArtifactInputEdgePlan, ...]:
        """Return ``(self,)`` when this edge carries a main-flow projection, else ``()``."""
        return () if self.main_flow_projection is None else (self,)

    def for_edge_from_group_invocation(self, declared_source_bindings, active_source_bindings):
        """Handle edge presence for FunctionCoreExecutor.from_group_invocation."""
        return self.main_flow_projection is not None and declared_source_bindings.declares_artifact_ref(self.spec.ref()) and (not active_source_bindings.declares_artifact_ref(self.spec.ref()))

    def for_edge_from_group_invocation_2(self) -> None:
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
        queries = (owner.from_input_plan(self.storage_plan, axis_id=axis_id, backend=backend, group_key=group_key) for group_key in self.projection.producer_selection_scope.keys)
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

    def for_edge_stored_primary_input_edges_for_component_2(self) -> bool:
        """Handle edge presence for CompiledFunctionGroup.stored_primary_input_edges_for_component."""
        return self.storage_plan is None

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
class NormalizedFunctionItem:
    """Compiler-normalized callable item with stable invocation identity."""

    key: FunctionInvocationKey
    contract: CallableContract
    kwargs: RuntimeKwargItems = ()

    @property
    def func(self) -> FunctionPatternCallable:
        """Callable reference used by the runtime invocation."""
        return self.contract.func

    @property
    def kwargs_dict(self) -> dict:
        """Return invocation kwargs as a runtime dict."""
        return dict(self.kwargs)

    def artifact_parameter_value(self, spec: ArtifactSpec) -> object:
        """Read one compiled artifact argument without a second value carrier."""
        for parameter_name, value in self.kwargs:
            if parameter_name == spec.parameter_name:
                if value is None and spec.required:
                    raise ValueError(f"Required metadata artifact {spec.ref()!r} has no value.")
                return value
        raise ValueError(f"Metadata artifact {spec.ref()!r} has no compiled parameter value.")


@dataclass(frozen=True)
class NormalizedFunctionGroup:
    """Compiler-normalized callable chain for one pattern group."""

    source_group_key: FunctionGroupKey
    items: tuple[NormalizedFunctionItem, ...]

    @property
    def group_key(self) -> str:
        """Return the canonical runtime group identity."""

        return str(self.source_group_key)

    @classmethod
    def from_chain(
        cls,
        group_key: FunctionGroupKey,
        chain: Sequence[FunctionPatternSyntax],
    ) -> NormalizedFunctionGroup:
        normalized_items: list[NormalizedFunctionItem] = []
        for leaf in chain:
            func, kwargs = AuthoredFunctionPattern.split_leaf(leaf)
            kwargs = {} if kwargs is None else kwargs
            if RUNTIME_CALLABLE_KWARG_POLICY.item_is_disabled(kwargs):
                continue
            contract = CallableProjection.from_callable(func).declared_contract()
            normalized_items.append(
                NormalizedFunctionItem(
                    key=FunctionInvocationKey.from_contract(
                        contract, group_key, len(normalized_items),
                    ),
                    contract=contract,
                    kwargs=_freeze_runtime_kwargs(kwargs),
                )
            )
        return cls(source_group_key=group_key, items=tuple(normalized_items))


@dataclass(frozen=True)
class NormalizedFunctionPattern:
    """Raw FunctionStep.func syntax lowered into typed compiler input."""

    groups: tuple[NormalizedFunctionGroup, ...]
    is_grouped: bool

    def __post_init__(self) -> None:
        source_key_by_invocation: dict[
            FunctionInvocationKey,
            FunctionGroupKey,
        ] = {}
        for group in self.groups:
            for item in group.items:
                if item.key in source_key_by_invocation:
                    prior_source_key = source_key_by_invocation[item.key]
                    raise ValueError(
                        f"Original group keys {prior_source_key!r} and "
                        f"{group.source_group_key!r} normalize to duplicate "
                        f"{item.key!r}."
                    )
                source_key_by_invocation[item.key] = group.source_group_key

    def __bool__(self) -> bool:
        return any(group.items for group in self.groups)

    @classmethod
    def map_or_authored(
        cls,
        func_spec: Any,
        *,
        on_normalized: Callable[[NormalizedFunctionPattern], Any],
        on_authored: Callable[[Any], Any],
    ) -> Any:
        """Dispatch transport normalization on whether ``func_spec`` is already normalized."""
        if isinstance(func_spec, cls):
            return on_normalized(func_spec)
        return on_authored(func_spec)

    @classmethod
    def group_keys_of(cls, func_pattern: Any) -> tuple[Any, ...]:
        """Return source group keys for a normalized pattern or raw dict pattern."""
        if isinstance(func_pattern, cls):
            return func_pattern.source_group_keys
        return tuple(func_pattern)

    @property
    def source_group_keys(self) -> tuple[FunctionGroupKey, ...]:
        return tuple(group.source_group_key for group in self.groups)

    def with_artifact_input_values(
        self, values_by_key: RuntimeKwargMap
    ) -> NormalizedFunctionPattern:
        """Inject this axis's metadata without rebuilding captured declarations."""
        return replace(
            self,
            groups=tuple(
                replace(
                    group,
                    items=tuple(
                        replace(
                            item,
                            kwargs=_freeze_runtime_kwargs(
                                {
                                    **item.kwargs_dict,
                                    **{
                                        param_name: values_by_key[spec.name]
                                        for spec in item.contract.artifact_inputs
                                        for param_name in spec.as_parameter_binding_tuple()
                                        if spec.name in values_by_key
                                    },
                                }
                            ),
                        )
                        for item in group.items
                    ),
                )
                for group in self.groups
            ),
        )

    def iter_items(self) -> Iterator[NormalizedFunctionItem]:
        """Yield normalized callable items in runtime order."""
        for group in self.groups:
            yield from group.items


class PathResolverPresence(ABC):
    """Presence family for path_resolver in CompiledFunctionInvocation.from_normalized_item."""

    @abstractmethod
    def for_path_resolver_from_normalized_item(self, public_kwargs, item: NormalizedFunctionItem):
        """Apply path_resolver presence in CompiledFunctionInvocation.from_normalized_item."""
        ...

    @classmethod
    def from_optional(cls, value: CompilationPathResolver | None) -> PathResolverPresence:
        return AbsentPathResolverPresence() if value is None else HeldPathResolverPresence(value)


@dataclass(frozen=True)
class AbsentPathResolverPresence(PathResolverPresence):
    """Absent `PathResolverPresence` carrying no value."""

    def for_path_resolver_from_normalized_item(self, public_kwargs, item: NormalizedFunctionItem):
        relative_parameters = tuple((parameter_name for parameter_name, (_declaration, value) in item.contract.declared_path_values(public_kwargs).items() if isinstance(value, (str, Path)) and (not Path(value).is_absolute())))
        if relative_parameters:
            raise ValueError(f'Callable {item.contract.function_name!r} has relative declared paths {relative_parameters!r} but compilation supplied no CompilationPathResolver.')
        return public_kwargs


@dataclass(frozen=True)
class HeldPathResolverPresence(PathResolverPresence):
    """Held `PathResolverPresence` carrying its present value."""

    value: CompilationPathResolver

    def for_path_resolver_from_normalized_item(self, public_kwargs, item: NormalizedFunctionItem):
        public_kwargs = item.contract.resolve_declared_paths(public_kwargs, self.value)
        return public_kwargs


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
        if self.contract.execution_scope.is_plate:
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
        payload = owned_runtime_value(payload)
        if self._input_memory_type is None:
            self.contract.require_memory_types()
        if not isinstance(payload, ImagePayload):
            return payload
        if isinstance(payload, ImagePayloadStackComposition):
            return payload.compose(
                memory_type=self._input_memory_type.value,
                device=self.input_device,
            )
        source = MemoryType(source_memory_type)
        if source is self._input_memory_type and not isinstance(source.library, AcceleratorDevices):
            mask = payload.mask
            if project_image_mask_to_data_domain(
                mask, payload, metadata=payload.metadata
            ) is mask:
                return payload
        return payload.with_pixels(source.library.convert_to(
                payload.data, self._input_memory_type.library, self.input_device
            ),)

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
        if memory_type is None or not isinstance(memory_type.library, AcceleratorDevices):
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
                expected_projection = compiled_plan.for_invocation_group(
                    runtime_plan.require_single_group_key()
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
        path_resolver: PathResolverPresence,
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
        public_kwargs = dict(user_kwargs)
        public_kwargs = path_resolver.for_path_resolver_from_normalized_item(public_kwargs, item)
        runtime_loaded_input_refs = frozenset(plan.ref() for plan in artifact_input_plans)
        validated_kwargs = item.contract.validate_public_kwargs(
            public_kwargs,
            runtime_loaded_artifact_parameter_names=(
                spec.parameter_name
                for spec in item.contract.artifact_inputs
                if spec.parameter_name is not None
                and spec.ref() in runtime_loaded_input_refs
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


@dataclass(frozen=True)
class CompiledFunctionGroup:
    """Compiled callable chain for one function-pattern group."""

    group_key: str
    invocations: tuple[CompiledFunctionInvocation, ...]

    @property
    def runtime_domain(self) -> RuntimeInvocationDomain:
        """Return the compiled runtime domain for this callable group."""
        return RuntimeInvocationDomain.from_invocations(self.invocations)

    def main_flow_input_refs(
        self, *, source_bindings: CompiledSourceBindingPlan,
    ) -> tuple[ArtifactSpecRef, ...] | None:
        """Return exact main-flow refs, or None for an implicit image argument."""

        return self._main_flow_input_refs(
            tuple(
                (invocation, invocation.artifact_input_edges)
                for invocation in self.invocations
            ), source_bindings=source_bindings,
        )

    def main_flow_input_refs_for_component(
        self,
        execution_scope: ComponentGroupScope,
        component_key: str | None,
        *, source_bindings: CompiledSourceBindingPlan,
    ) -> tuple[ArtifactSpecRef, ...] | None:
        """Return main-flow refs active for one compiled component execution."""

        invocations_and_edges = tuple(
            (invocation, invocation.input_edges_for_outputs(active_outputs))
            for invocation in self.invocations
            if (
                active_outputs := invocation.output_plans_for_component(
                    execution_scope,
                    component_key,
                )
            )
            is not None
        )
        return self._main_flow_input_refs(
            invocations_and_edges, source_bindings=source_bindings,
        )

    @staticmethod
    def _main_flow_input_refs(
        invocations_and_edges: Sequence[
            tuple[
                CompiledFunctionInvocation,
                Sequence[InvocationArtifactInputEdgePlan],
            ]
        ],
        *, source_bindings: CompiledSourceBindingPlan,
    ) -> tuple[ArtifactSpecRef, ...] | None:
        """Return exact main-flow refs for the supplied active invocations."""

        main_flow_refs = tuple(
            dict.fromkeys(edge.spec.ref() for _invocation, edges in invocations_and_edges for edge in edges if edge.for_edge_main_flow_input_refs(source_bindings))
        )
        if main_flow_refs:
            return main_flow_refs
        has_implicit_image_argument = any(
            invocation.contract.accepts_implicit_main_flow_input
            for invocation, _edges in invocations_and_edges
        )
        return None if has_implicit_image_argument else ()

    def stored_primary_input_edges_for_component(
        self,
        execution_scope: ComponentGroupScope,
        component_key: str | None,
        *,
        source_bindings: CompiledSourceBindingPlan,
    ) -> tuple[InvocationArtifactInputEdgePlan, ...] | None:
        """Select exact producer edges supplying an artifact-owned cohort.

        Artifact-owning invocations admit declared semantic primary sources.
        Context-only inputs can supply a cohort when no raw primary image is
        consumed. Unknown raw adapters retain source-path transport.
        """
        active = tuple(
            (invocation, invocation.input_edges_for_outputs(active_outputs))
            for invocation in self.invocations
            if (
                active_outputs := invocation.output_plans_for_component(
                    execution_scope, component_key,
                )
            ) is not None
        )
        if not active or any(
            invocation.contract.accepts_implicit_main_flow_input
            and not invocation.adapter_manages_artifact_inputs
            for invocation, edges in active
        ):
            return None
        # Stored objects can own cohort identity without carrying the current
        # image consumed by an unstored primary source alias. Keep that input
        # on the declared main-flow transport rather than projecting labels
        # as image intensities. Produced image edges retain their own pixels.
        if any(
            edge.requires_current_image_carrier(source_bindings)
            for _invocation, edges in active
            for edge in edges
        ):
            return None
        primary_edges = InvocationArtifactInputEdgePlan.stored_primary_source_edges(
            edge for _invocation, edges in active for edge in edges
        )
        if not primary_edges:
            primary_edges = tuple(
                edge
                for invocation, edges in active
                for domain_refs in (invocation.contract.invocation_domain_inputs.ref_set(),)
                for edge in edges
                if edge.spec.ref()
                in domain_refs
                and edge.spec.artifact_type.carries_source_image_context
            )
        if not primary_edges or any(edge.for_edge_stored_primary_input_edges_for_component_2() for edge in primary_edges):
            return None
        selected: dict[ArtifactSpecRef, InvocationArtifactInputEdgePlan] = {}
        for edge in primary_edges:
            previous = selected.get(edge.spec.ref())
            if previous is not None and (
                edge.spec != previous.spec
                or edge.storage_plan != previous.storage_plan
                or edge.projection != previous.projection
                or edge.main_flow_projection != previous.main_flow_projection
            ):
                raise ValueError(
                    f"Artifact-owned cohort source {edge.spec.ref()!r} has "
                    "conflicting compiled producer authorities."
                )
            selected.setdefault(edge.spec.ref(), edge)
        return tuple(selected.values())

    def resulting_main_flow_output_plans(self) -> tuple[ArtifactOutputPlan, ...]:
        """Return exact named output plans carried after this callable chain."""

        plans: tuple[ArtifactOutputPlan, ...] = ()
        for invocation in self.invocations:
            if invocation.main_flow_output_plans:
                plans = invocation.main_flow_output_plans
            elif not invocation.contract.preserves_input_main_flow():
                plans = ()
        return plans

    def resulting_implicit_main_flow_invocation(
        self,
    ) -> CompiledFunctionInvocation | None:
        """Return the invocation owning the final unnamed main-flow value."""

        owner: CompiledFunctionInvocation | None = None
        for invocation in self.invocations:
            if invocation.main_flow_output_plans:
                owner = None
            elif not invocation.contract.preserves_input_main_flow():
                owner = invocation
        return owner

    def unwrapped_main_flow_output_context(
        self,
        output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
    ) -> AlignedImageSliceContext | None:
        """Resolve this chain's producer semantics, not its input's artifact kind.

        None retains the input producer only for a declared passthrough. An
        unnamed replacement owns a new anonymous image flow, while named
        outputs retain their exact component-projected output declaration.
        """

        declared_refs = frozenset(
            plan.ref() for plan in self.resulting_main_flow_output_plans()
        )
        refs = tuple(ref for ref in output_plans if ref in declared_refs)
        if not refs:
            if self.resulting_implicit_main_flow_invocation() is not None:
                return AlignedImageSliceContext.anonymous_main_flow()
            return None
        if len(refs) != 1:
            raise ValueError(
                "Multiple named main-flow outputs require AlignedImageStack "
                f"contexts; got {tuple(refs)!r}."
            )
        ref = refs[0]
        return AlignedImageSliceContext.main_flow(
            output_key=ref.name,
            artifact_kind=ref.artifact_type.value,
        )

    def preserves_input_main_flow(self) -> bool:
        """Return whether every invocation leaves the group's input flow unchanged."""

        return bool(self.invocations) and all(
            invocation.contract.preserves_input_main_flow()
            for invocation in self.invocations
        )

    def payload_axis_proof(
        self,
        requirement: PayloadAxisRequirement,
        *,
        stop_before: int | None = None,
    ) -> PayloadAxisProof:
        """Resolve a consumer's evidence backwards to its creation or source."""

        invocations = (
            self.invocations if stop_before is None else self.invocations[:stop_before]
        )
        for invocation in reversed(invocations):
            if not invocation.proves_payload_axis(requirement):
                return UnprovedPayloadAxisProof(invocation)
            transition = invocation.contract.payload_axis_transition
            if transition.creates(requirement):
                return CreatedPayloadAxisProof()
        return InheritedPayloadAxisProof()

    @classmethod
    def from_normalized_group(
        cls,
        normalized_group: NormalizedFunctionGroup,
        *,
        graph: ArtifactGraph,
        input_plans: Mapping[ArtifactSpecRef, ArtifactInputPlan],
        output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
        runtime_parameter_bindings: Sequence[RuntimeParameterBinding],
        path_resolver: CompilationPathResolver | None,
    ) -> CompiledFunctionGroup:
        """Compile an authored group through its graph-resolved invocations."""
        return cls(
            group_key=normalized_group.group_key,
            invocations=tuple(
                CompiledFunctionInvocation.from_normalized_item(
                    item,
                    graph,
                    input_plans,
                    output_plans,
                    runtime_parameter_bindings,
                    PathResolverPresence.from_optional(path_resolver),
                )
                for item in normalized_group.items
            ),
        )


class PayloadAxisProof(ABC):
    """Whether a group proves a payload-axis requirement, and how."""

    def validate_obligation(
        self,
        *,
        failure_message: Callable[[CompiledFunctionInvocation], str],
        source_validation: Callable[[], bool],
        failures: list[str],
    ) -> bool:
        """Execute this proof's obligation; report whether ancestry work is done.

        Completion is not success: rejected obligations are recorded in the
        caller's existing failure collection and still stop this ancestry walk.
        """
        try:
            return self._fulfill_obligation(failure_message, source_validation)
        except ValueError as error:
            failures.append(str(error))
            return True

    @abstractmethod
    def _fulfill_obligation(
        self,
        failure_message: Callable[[CompiledFunctionInvocation], str],
        source_validation: Callable[[], bool],
    ) -> bool:
        """Fulfill this member's source obligation or reject its invocation."""


class InheritedPayloadAxisProof(PayloadAxisProof):
    def _fulfill_obligation(self, failure_message, source_validation) -> bool:
        return source_validation()


class CreatedPayloadAxisProof(PayloadAxisProof):
    def _fulfill_obligation(self, failure_message, source_validation) -> bool:
        return True


@dataclass(frozen=True)
class UnprovedPayloadAxisProof(PayloadAxisProof):
    invocation: CompiledFunctionInvocation

    def _fulfill_obligation(self, failure_message, source_validation) -> bool:
        raise ValueError(failure_message(self.invocation))


@dataclass(frozen=True)
class CompiledFunctionPattern:
    """Compiled function-pattern graph consumed by FunctionStep runtime."""

    groups: tuple[CompiledFunctionGroup, ...]
    is_grouped: bool
    replaces_inherited_main_flow_domain: bool = field(init=False)

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "replaces_inherited_main_flow_domain",
            self.is_grouped
            or any(
                invocation.contract.image_payload_consumption
                is ImagePayloadConsumption.COMPOSED
                for invocation in self.iter_invocations()
            ),
        )

    @property
    def runtime_domain(self) -> RuntimeInvocationDomain:
        """Derive the shared anchor domain from the compiled invocations."""
        return RuntimeInvocationDomain.from_invocations(tuple(self.iter_invocations()))

    @property
    def execution_scope(self) -> FunctionStepExecutionScope:
        """Return the uniform lifecycle scope derived from its invocations."""
        return FunctionStepExecutionScope.require_uniform(
            invocation.contract for invocation in self.iter_invocations()
        )

    @property
    def default_group(self) -> CompiledFunctionGroup:
        """Return the compiled default group."""
        return self.require_group(DEFAULT_GROUP_KEY)

    def require_group(self, group_key: str) -> CompiledFunctionGroup:
        """Return a compiled group or fail loudly when it is absent."""
        group = self.group_by_key(group_key)
        if group is None:
            raise ValueError(f"Compiled function pattern has no {group_key!r} group.")
        return group

    def group_by_key(self, group_key: str) -> CompiledFunctionGroup | None:
        """Return a compiled group by normalized group key."""
        for group in self.groups:
            if group.group_key == group_key:
                return group
        return None

    def iter_invocations(self) -> Iterator[CompiledFunctionInvocation]:
        """Yield all compiled invocations in runtime order."""
        for group in self.groups:
            yield from group.invocations

    def coalesced_artifact_output_specs(self) -> tuple[ArtifactSpec, ...]:
        """Return exact selected outputs under the canonical merge policy."""
        accumulator = ArtifactSpecAccumulator.empty("compiled invocation output")

        for invocation in self.iter_invocations():
            selected_refs = tuple(
                plan.ref() for plan in invocation.artifact_output_plans
            )
            for spec in invocation.contract.artifact_outputs:
                ref = spec.ref()
                if selected_refs.count(ref) != 1:
                    raise ValueError(
                        "Compiled invocation output declaration requires one exact "
                        "selected plan for "
                        f"{ref.plan_type.plan_role}:{ref.artifact_type.value}:"
                        f"{ref.name}."
                    )
                accumulator.add(spec)

        return tuple(accumulator.specs.values())

    def artifact_input_edges_by_key(
        self,
    ) -> dict[
        InvocationArtifactInputProjectionKey,
        InvocationArtifactInputEdgePlan,
    ]:
        """Return every exact invocation-input projection keyed by graph edge."""

        result: dict[
            InvocationArtifactInputProjectionKey,
            InvocationArtifactInputEdgePlan,
        ] = {}
        for invocation in self.iter_invocations():
            for edge in invocation.artifact_input_edges:
                if edge.key in result:
                    raise ValueError(
                        f"Duplicate invocation artifact input edge {edge.key!r}."
                    )
                result[edge.key] = edge
        return result

    def preserves_input_main_flow(self) -> bool:
        """Return whether every compiled invocation preserves input main flow."""

        return bool(self.groups) and all(
            group.preserves_input_main_flow() for group in self.groups
        )

    def collapses_input_plane_axis(self) -> bool:
        """Whether every invocation chain declares a reduction of its stack axis."""
        return bool(self.groups) and all(
            any(
                invocation.contract.collapses_input_plane_axis
                for invocation in group.invocations
            )
            for group in self.groups
        )

    def group_for_component(
        self,
        component_value: FunctionGroupKey,
    ) -> CompiledFunctionGroup | None:
        """Return the compiled group selected for a discovered component value."""
        if not self.is_grouped:
            return self.default_group

        component_key = str(component_value)
        return self.group_by_key(component_key)

    def publishes_output_to_main_flow(
        self,
        output_plan: ArtifactOutputPlan,
        component_value: FunctionGroupKey,
    ) -> bool:
        """Return whether the selected group publishes this exact artifact output."""

        group = self.group_for_component(component_value)
        if group is None:
            raise ValueError(
                "Compiled function pattern has no group for artifact output "
                f"{output_plan.ref()!r} at component value {component_value!r}."
            )
        output_ref = output_plan.ref()
        return any(
            candidate.ref() == output_ref
            for candidate in group.resulting_main_flow_output_plans()
        )

    def prepare_grouped_patterns(
        self,
        patterns: FunctionPatternSyntax | GroupedPatternMap,
        default_component: FunctionGroupKey,
    ) -> GroupedPatternMap:
        """Filter detected pattern groups to those with compiled functions."""
        grouped_patterns = (
            patterns if isinstance(patterns, dict) else {default_component: patterns}
        )

        if not self.is_grouped:
            return grouped_patterns

        filtered = {
            component_value: pattern_list
            for component_value, pattern_list in grouped_patterns.items()
            if self.group_for_component(component_value) is not None
        }
        if not filtered:
            raise ValueError(
                "No components match between discovered data and compiled function pattern. "
                f"Discovered components: {list(grouped_patterns.keys())}. "
                f"Function pattern groups: {[group.group_key for group in self.groups]}."
            )
        return filtered


class AuthoredFunctionPattern:
    """The authored ``FunctionStep.func`` shape, walked in one place.

    A pattern is a leaf, a list of leaves (one chain), or a dict of either
    keyed by group. A leaf is a callable or ``(callable, kwargs)``.
    """

    @staticmethod
    def is_callable_leaf(value: object) -> bool:
        return isinstance(value, FunctionReference) or (
            callable(value) and not isinstance(value, type)
        )

    @classmethod
    def split_leaf(
        cls, leaf: FunctionPatternSyntax,
    ) -> tuple[FunctionPatternCallable, RuntimeKwargMap | None]:
        """Return ``(callable, kwargs)``; kwargs is None for a bare callable."""
        if isinstance(leaf, tuple):
            if len(leaf) != 2:
                raise TypeError(
                    "Function-pattern tuple leaves must contain exactly two members: "
                    "(callable, kwargs)."
                )
            func, kwargs = leaf
            if not isinstance(kwargs, Mapping):
                raise TypeError(f"Function kwargs must be a mapping, got {type(kwargs)}")
            return func, kwargs
        if cls.is_callable_leaf(leaf):
            return leaf, None
        raise TypeError(
            "Invalid function-pattern item: expected a callable or (callable, kwargs), "
            f"got a {type(leaf).__name__} object {leaf!r}."
        )

    @staticmethod
    def chain(value: FunctionPatternSyntax) -> tuple:
        return tuple(value) if isinstance(value, list) else (value,)

    @classmethod
    def groups(
        cls, pattern: FunctionPatternSyntax,
    ) -> tuple[tuple[FunctionGroupKey, tuple], ...]:
        """Return ``(group key, chain of leaves)`` in authored order."""
        if isinstance(pattern, dict):
            return tuple((key, cls.chain(value)) for key, value in pattern.items())
        return ((DEFAULT_GROUP_KEY, cls.chain(pattern)),)

    @classmethod
    def first_callable(
        cls, pattern: FunctionPatternSyntax,
    ) -> FunctionPatternCallable | None:
        """Return the first authored callable, enabled or not."""
        for _group_key, chain in cls.groups(pattern):
            for leaf in chain:
                return cls.split_leaf(leaf)[0]
        return None

    @classmethod
    def map_leaves(
        cls,
        pattern: FunctionPatternSyntax,
        rewrite: Callable[
            [FunctionPatternSyntax, FunctionPatternCallable, RuntimeKwargMap | None],
            FunctionPatternSyntax | None,
        ],
    ) -> FunctionPatternSyntax | None:
        """Rebuild ``pattern`` with each leaf rewritten; None drops the leaf.

        A container whose leaves all come back unchanged is returned as is.
        """
        if isinstance(pattern, dict):
            mapped = {
                key: cls._map_chain(value, rewrite) for key, value in pattern.items()
            }
            if all(mapped[key] is value for key, value in pattern.items()):
                return pattern
            return {key: value for key, value in mapped.items() if value is not None}
        return cls._map_chain(pattern, rewrite)

    @classmethod
    def _map_chain(cls, value, rewrite):
        if not isinstance(value, list):
            return rewrite(value, *cls.split_leaf(value))
        mapped = [rewrite(leaf, *cls.split_leaf(leaf)) for leaf in value]
        if all(new is old for new, old in zip(mapped, value)):
            return value
        return [leaf for leaf in mapped if leaf is not None]


def normalize_function_pattern(
    pattern: FunctionPatternSyntax | NormalizedFunctionPattern,
) -> NormalizedFunctionPattern:
    """Lower authored FunctionStep.func syntax into typed grouped callable items.

    Disabled items are dropped; a dict group left without items is dropped.
    """
    if isinstance(pattern, NormalizedFunctionPattern):
        return pattern
    is_grouped = isinstance(pattern, dict)
    groups = tuple(
        NormalizedFunctionGroup.from_chain(group_key, chain)
        for group_key, chain in AuthoredFunctionPattern.groups(pattern)
    )
    return NormalizedFunctionPattern(
        groups=tuple(group for group in groups if group.items or not is_grouped),
        is_grouped=is_grouped,
    )


def normalize_prepared_function_pattern(
    pattern: FunctionPatternSyntax | NormalizedFunctionPattern,
) -> NormalizedFunctionPattern:
    """Prepare every enabled callable, then lower the syntax: the compiler's entry.

    Lowering alone prepares nothing, so authoring and validation never compile a
    kernel. A pipeline about to be compiled for execution prepares first, and the
    contracts are read afterwards. A process that ran catalog preparation has
    nothing left to prepare here.
    """
    if isinstance(pattern, NormalizedFunctionPattern):
        for item in pattern.iter_items():
            CallablePreparation.from_callable(item.func).prepared_callable()
        return pattern
    for _, chain in AuthoredFunctionPattern.groups(pattern):
        for leaf in chain:
            func, kwargs = AuthoredFunctionPattern.split_leaf(leaf)
            if not RUNTIME_CALLABLE_KWARG_POLICY.item_is_disabled(kwargs or {}):
                CallablePreparation.from_callable(func).prepared_callable()
    return normalize_function_pattern(pattern)


def compile_function_pattern(
    graph: ArtifactGraph,
    input_plans: Mapping[ArtifactSpecRef, ArtifactInputPlan],
    output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
    *,
    runtime_parameter_bindings: Sequence[RuntimeParameterBinding] = (),
    path_resolver: CompilationPathResolver | None = None,
) -> CompiledFunctionPattern:
    """Compile a step's artifact graph into the runtime source of truth."""
    pattern = graph.pattern
    if pattern is None:
        raise ValueError("compile_function_pattern requires a FunctionStep artifact graph.")
    runtime_parameter_bindings = tuple(runtime_parameter_bindings)
    return CompiledFunctionPattern(
        groups=tuple(
            CompiledFunctionGroup.from_normalized_group(
                group,
                graph=graph,
                input_plans=input_plans,
                output_plans=output_plans,
                runtime_parameter_bindings=runtime_parameter_bindings,
                path_resolver=path_resolver,
            )
            for group in pattern.groups
        ),
        is_grouped=pattern.is_grouped,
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


def _freeze_runtime_kwargs(kwargs: RuntimeKwargMap) -> RuntimeKwargItems:
    return RUNTIME_CALLABLE_KWARG_POLICY.invocation_items(kwargs)
