"""Compiled function pattern groups, payload axis proofs, and pattern compiler."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import TypeAlias

from openhcs.core.artifacts.main_flow_specs import ArtifactSpecAccumulator
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_declarations import (
    FunctionStepExecutionScope,
    ImagePayloadConsumption,
)
from openhcs.core.callable.function_pattern_normalization import NormalizedFunctionGroup
from openhcs.core.callable.function_pattern_syntax import (
    ABSOLUTE_ONLY_PATH_RESOLVER,
    DEFAULT_GROUP_KEY,
    DeclaredPathResolver,
    FunctionGroupKey,
    FunctionPatternSyntax,
    InvocationArtifactInputProjectionKey,
)
from openhcs.core.callable.function_patterns import (
    CompiledFunctionInvocation,
    InvocationArtifactInputEdgePlan,
    RuntimeInvocationDomain,
    RuntimeParameterBinding,
)
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext

GroupedPatternMap: TypeAlias = dict[FunctionGroupKey, Sequence]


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
        if not primary_edges or any(edge.lacks_storage_plan() for edge in primary_edges):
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
        path_resolver: DeclaredPathResolver,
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
                    path_resolver,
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


def compile_function_pattern(
    graph: ArtifactGraph,
    input_plans: Mapping[ArtifactSpecRef, ArtifactInputPlan],
    output_plans: Mapping[ArtifactSpecRef, ArtifactOutputPlan],
    *,
    runtime_parameter_bindings: Sequence[RuntimeParameterBinding] = (),
    path_resolver: DeclaredPathResolver = ABSOLUTE_ONLY_PATH_RESOLVER,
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
