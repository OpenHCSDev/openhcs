"""Compiled function pattern groups, payload axis proofs, and pattern compiler."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import TypeAlias

from openhcs.core.artifacts.main_flow_specs import ArtifactSpecAccumulator
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.callable_declarations import (
    FunctionStepExecutionScope,
    ImagePayloadConsumption,
)
from openhcs.core.callable.compiled_function_group import CompiledFunctionGroup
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

GroupedPatternMap: TypeAlias = dict[FunctionGroupKey, Sequence]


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
