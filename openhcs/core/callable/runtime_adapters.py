"""Typed runtime adapter injection contracts for callable execution."""

from __future__ import annotations

import inspect
from collections.abc import Callable, Mapping, MutableMapping
from dataclasses import dataclass, field
from typing import Any, TypeVar

from python_introspect import add_parameter_exclusions

from openhcs.core.artifact_store.runtime_artifact_inputs import RuntimeArtifactInput
from openhcs.core.callable.callable_declaration_values import RuntimeAdapterSpecContract
from openhcs.core.callable.function_pattern_syntax import InvocationArtifactInputProjectionKey
from openhcs.core.payload.aligned_image_payload import NaturalExecution
from openhcs.core.source.source_binding_plans import CompiledSourceBindingPlan
from openhcs.core.source.source_universe_requests import SourceUniverseRequest
from openhcs.core.util.artifact_key_selection import (
    ArtifactOutputPolicy,
    NativeReturnArtifactOutputPolicy,
)
from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_contract_metadata import FunctionContractAttribute
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan
from openhcs.core.payload.runtime_plane_projection import (
    NO_PLANE_OUTPUT_PROJECTION,
    RuntimePlaneOutputProjection,
    RuntimePlaneProjection,
)
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.callable.object_label_execution_modes import (
    NoSingletonRuntimeSlice,
    SingletonRuntimeSlice,
)
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.payload.aligned_image_payload import ImagePayloadExecutionMode
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection


_F = TypeVar("_F", bound=Callable[..., Any])


@dataclass(frozen=True, kw_only=True)
class RuntimeImageExecutionContext:
    """Source provenance and execution mode for an image-like invocation."""

    source_image_name: str | None
    execution_mode: type[ImagePayloadExecutionMode] = NaturalExecution
    plane_projection: RuntimePlaneAxisValueProjection | None = None

    @property
    def output_plane_projection(self) -> RuntimePlaneOutputProjection:
        """Return this context's output projection as a total nominal member."""
        return (
            NO_PLANE_OUTPUT_PROJECTION
            if self.plane_projection is None
            else self.plane_projection
        )

    def singleton_runtime_slice(
        self,
        *,
        execution_mode: type[ImagePayloadExecutionMode],
        candidate: SingletonRuntimeSlice,
    ) -> SingletonRuntimeSlice:
        """Select a singleton runtime slice only when per-plane execution has no image projection."""
        return execution_mode.select_singleton_runtime_slice(
            self.plane_projection,
            candidate=candidate,
            absent=NoSingletonRuntimeSlice(),
        )

    def contextualize_recorded_output(
        self,
        *,
        artifact_type: Any,
        source_payload: Any,
        output_value: Any,
        output_plan: Any,
        adapter: Any,
    ) -> Any:
        """Contextualize one recorded output using this source's projection status."""
        if self.plane_projection is None:
            return artifact_type.contextualize_output(
                source_payload,
                output_value,
                output_plan,
                NO_PLANE_OUTPUT_PROJECTION,
            )
        return artifact_type.contextualize_output_from_projector(
            source_payload, output_value, output_plan, adapter
        )


@dataclass(frozen=True, kw_only=True)
class RuntimeAdapterRequest:
    """Runtime data needed to build an invocation-scoped adapter."""

    context: ExecutingContext
    callable_contract: CallableContract | None = None
    source_payload: object | None = None
    artifact_inputs: Mapping[
        InvocationArtifactInputProjectionKey,
        InvocationArtifactInputEdgePlan,
    ] = field(default_factory=dict)
    artifact_outputs: Mapping[ArtifactSpecRef, ArtifactOutputPlan] = field(
        default_factory=dict
    )
    source_binding_plan: CompiledSourceBindingPlan = CompiledSourceBindingPlan()
    group_key: str | None = None
    axis_scope: RuntimeExecutionAxisScope
    plane_projection: RuntimePlaneProjection = field(
        default_factory=RuntimePlaneProjection.stack
    )
    variable_components: tuple[type[Axis], ...] = ()
    execution_scope: FunctionCoreExecutor | None = None

    def __post_init__(self) -> None:
        for key, edge in self.artifact_inputs.items():
            if not isinstance(key, InvocationArtifactInputProjectionKey):
                raise TypeError(
                    "Runtime adapter input maps require "
                    "InvocationArtifactInputProjectionKey keys, got "
                    f"{type(key).__name__}."
                )
            if not isinstance(edge, InvocationArtifactInputEdgePlan):
                raise TypeError(
                    "Runtime adapter input maps require "
                    "InvocationArtifactInputEdgePlan values, got "
                    f"{type(edge).__name__} for {key!r}."
                )
            if key != edge.key:
                raise ValueError(
                    f"Runtime adapter input key {key!r} conflicts with compiled "
                    f"edge key {edge.key!r}."
                )
        ArtifactOutputPlan.require_exact_map(
            self.artifact_outputs,
            boundary="Runtime adapter output",
        )

    def source_binding_for_artifact_ref(
        self,
        ref: ArtifactSpecRef,
    ) -> NamedSourceBinding:
        """Return the exact source binding compiled for one artifact input."""

        binding = self.source_binding_plan.binding_for_artifact_ref(ref)
        if binding is None:
            raise ValueError(
                "Runtime adapter source artifact has no exact compiled source "
                f"binding for {ref!r}."
            )
        return binding

    def require_callable_contract(self) -> CallableContract:
        """Return the exact compiled callable contract for this invocation."""


        contract = self.callable_contract
        if not isinstance(contract, CallableContract):
            raise TypeError(
                "RuntimeAdapterRequest requires the compiled CallableContract "
                "for artifact role resolution."
            )
        return contract

    def artifact_output_plan(
        self,
        ref: ArtifactSpecRef,
    ) -> ArtifactOutputPlan | None:
        """Return the selected output plan for one exact artifact identity."""

        if not isinstance(ref, ArtifactSpecRef):
            raise TypeError(
                "RuntimeAdapterRequest.artifact_output_plan requires an "
                f"ArtifactSpecRef, got {type(ref).__name__}."
            )
        if ref.plan_type is not ArtifactOutputPlan:
            raise TypeError(
                "Runtime adapter output-plan lookup requires an output artifact "
                f"ref, got {ref!r}."
            )
        plan = self.artifact_outputs.get(ref)
        if plan is None:
            return None
        return plan

    def require_artifact_output_plan(
        self,
        ref: ArtifactSpecRef,
    ) -> ArtifactOutputPlan:
        """Return one exact selected output plan or fail loudly."""

        plan = self.artifact_output_plan(ref)
        if plan is None:
            raise RuntimeError(
                f"Runtime adapter has no selected artifact output plan for {ref!r}."
            )
        return plan

    def selected_artifact_input_specs(self) -> ArtifactSpecCollection:
        """Return exact active input declarations in callable ABI order."""

        declared = self.require_callable_contract().artifact_inputs
        selected_occurrences = declared.select_declared_occurrences(
            edge.spec for edge in self.artifact_inputs.values()
        )
        selected_refs = selected_occurrences.ref_set()
        return ArtifactSpecCollection(
            spec for spec in declared if spec.ref() in selected_refs
        )

    def require_artifact_input_edge(
        self,
        ref: ArtifactSpecRef,
    ) -> InvocationArtifactInputEdgePlan:
        """Return one exact runtime authority for a compiled input identity."""

        if not isinstance(ref, ArtifactSpecRef):
            raise TypeError(
                "RuntimeAdapterRequest.require_artifact_input_edge requires an "
                f"ArtifactSpecRef, got {type(ref).__name__}."
            )
        if ref.plan_type is not ArtifactInputPlan:
            raise TypeError(
                "Runtime adapter input-edge lookup requires an input artifact ref, "
                f"got {ref!r}."
            )
        matches = tuple(
            edge for edge in self.artifact_inputs.values() if edge.spec.ref() == ref
        )
        if not matches:
            raise RuntimeError(
                f"Runtime adapter has no compiled artifact input occurrence for "
                f"{ref!r}."
            )
        first = matches[0]
        if any(
            edge.spec != first.spec
            or (edge.storage_plan, edge.projection, edge.main_flow_projection)
            != (first.storage_plan, first.projection, first.main_flow_projection)
            for edge in matches[1:]
        ):
            raise ValueError(
                f"Compiled artifact input occurrences for {ref!r} resolve to "
                "different runtime authorities."
            )
        return first

    def runtime_artifact_input(
        self,
        edge: InvocationArtifactInputEdgePlan,
        *,
        backend: str,
    ) -> RuntimeArtifactInput:
        """Bind an exact compiled input to this request's declared source context."""

        return RuntimeArtifactInput(
            edge_plan=edge,
            axis_scope=self.axis_scope,
            backend=backend,
            source_binding_plan=self.source_binding_plan,
        )

    def require_source_payload(self, binding_alias: str) -> object:
        """Return the current step-input payload or fail loud when absent."""
        if self.source_payload is None:
            raise ValueError(
                f"STEP_INPUT binding {binding_alias!r} requires current pixels."
            )
        return self.source_payload

    def source_artifact_payload(self, ref: ArtifactSpecRef) -> object:
        """Resolve a named input through its existing source-origin owner."""
        binding = self.source_binding_for_artifact_ref(ref)
        owner = SourceUniverseRequest.for_binding(binding)
        return owner.source_artifact_payload(self, binding)


RuntimeAdapterFactory = Callable[[RuntimeAdapterRequest], object]
RuntimeCallableFactory = Callable[
    [Callable[..., object], "CallableContract"],
    Callable[..., object],
]


@dataclass(frozen=True)
class RuntimeAdapterSpec(RuntimeAdapterSpecContract):
    """Callable-owned runtime adapter injection contract."""

    parameter_name: str
    factory: RuntimeAdapterFactory
    manages_artifact_inputs: bool = False
    artifact_output_policy: type[ArtifactOutputPolicy] = (
        NativeReturnArtifactOutputPolicy
    )
    runtime_callable_factory: RuntimeCallableFactory | None = None

    def invocation_domain_inputs(
        self, contract: CallableContract,
    ) -> ArtifactSpecCollection:
        """Use declared context inputs when the callable has no raw image ABI."""
        if contract.accepts_implicit_main_flow_input:
            return ArtifactSpecCollection(())
        return contract.group_scope_inputs

    def __post_init__(self) -> None:
        if not self.parameter_name:
            raise ValueError("RuntimeAdapterSpec.parameter_name cannot be empty.")
        if not callable(self.factory):
            raise TypeError("RuntimeAdapterSpec.factory must be callable.")
        if (
            not isinstance(self.artifact_output_policy, type)
            or not issubclass(self.artifact_output_policy, ArtifactOutputPolicy)
            or inspect.isabstract(self.artifact_output_policy)
        ):
            raise TypeError(
                "RuntimeAdapterSpec.artifact_output_policy requires a concrete "
                "ArtifactOutputPolicy declaration."
            )
        if self.runtime_callable_factory is not None and not callable(
            self.runtime_callable_factory
        ):
            raise TypeError(
                "RuntimeAdapterSpec.runtime_callable_factory must be callable or None."
            )

    def require_parameter_name(self) -> str:
        """Return the callable ABI name for this adapter injection."""
        return self.parameter_name

    def validate_callable_signature(self, func: Callable[..., Any]) -> None:
        """Ensure the declared adapter parameter exists at declaration time."""
        parameter_name = self.require_parameter_name()
        if parameter_name in inspect.signature(func).parameters:
            return
        raise TypeError(
            "Runtime adapter declaration requires callable signature parameter "
            f"{parameter_name!r}."
        )

    def executable_callable(
        self,
        resolved_callable: Callable[..., object],
        contract: CallableContract,
    ) -> Callable[..., object]:
        """Build the executable callable from one ordinarily resolved callable."""
        factory = self.runtime_callable_factory
        if factory is None:
            return resolved_callable
        return factory(resolved_callable, contract)

    def plane_projector_for(
        self,
        adapter_value: object,
        default: Any,
    ) -> Any:
        """Return the active runtime plane projector for an injected adapter."""
        del adapter_value
        return default


def runtime_adapter(
    parameter_name: str,
    factory: RuntimeAdapterFactory,
    *,
    manages_artifact_inputs: bool = False,
    artifact_output_policy: type[
        ArtifactOutputPolicy
    ] = NativeReturnArtifactOutputPolicy,
    runtime_callable_factory: RuntimeCallableFactory | None = None,
) -> Callable[[_F], _F]:
    """Declare that a callable needs an invocation-scoped runtime adapter."""
    spec = RuntimeAdapterSpec(
        parameter_name=parameter_name,
        factory=factory,
        manages_artifact_inputs=manages_artifact_inputs,
        artifact_output_policy=artifact_output_policy,
        runtime_callable_factory=runtime_callable_factory,
    )

    def decorator(func: _F) -> _F:
        spec.validate_callable_signature(func)
        namespace = vars(func)
        if not isinstance(namespace, MutableMapping):
            raise TypeError(f"{func!r} does not expose a mutable metadata namespace.")
        namespace[FunctionContractAttribute.runtime_adapter] = spec
        add_parameter_exclusions(func, parameter_name)
        return func

    return decorator


