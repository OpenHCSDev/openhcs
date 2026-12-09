from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field

from openhcs.core.artifact_store.runtime_artifact_inputs import RuntimeArtifactInput
from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_pattern_syntax import InvocationArtifactInputProjectionKey
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneProjection
from openhcs.core.source.source_binding_plans import CompiledSourceBindingPlan
from openhcs.core.source.source_universe_requests import SourceUniverseRequest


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
