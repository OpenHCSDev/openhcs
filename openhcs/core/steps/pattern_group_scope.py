"""Pattern-group execution scope for function step runtime."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

from openhcs.core.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from openhcs.core.axes.component_group_scope import (
    RuntimeExecutionAxisScope,
    RuntimeFixedComponentValues,
)
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.callable.compiled_function_pattern import CompiledFunctionGroup
from openhcs.core.callable.function_pattern_syntax import RuntimeComponentValue
from openhcs.core.callable.function_patterns import RuntimeInvocationDomain
from openhcs.core.context.processing_context import ExecutingContext
from openhcs.core.execution.compiled_step_plan import CompiledStepPlan
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import as_runtime_value
from openhcs.core.steps.function_output_manifest import step_output_manifest

ArtifactOutputPlans = Mapping[ArtifactSpecRef, ArtifactOutputPlan]


@dataclass(frozen=True, slots=True, kw_only=True)
class PatternGroupExecutionScope:
    """Shared pattern-group execution coordinates."""

    context: ExecutingContext
    execution_plan: CompiledStepPlan
    compiled_group: CompiledFunctionGroup
    component_value: RuntimeComponentValue = None
    fixed_component_values: RuntimeFixedComponentValues = ()

    @property
    def component_key(self) -> str | None:
        if self.component_value is None:
            return None
        return str(self.component_value)

    @property
    def unscoped_main_flow_source_binding_plan(self) -> CompiledSourceBindingPlan:
        """Return declared bindings that can contribute to main flow."""

        declared_plan = self.execution_plan.source_binding_plan
        main_flow_refs = self.compiled_group.main_flow_input_refs_for_component(
            self.execution_plan.execution_group_scope,
            self.component_key,
            source_bindings=declared_plan,
        )
        return (
            declared_plan
            if main_flow_refs is None
            else declared_plan.for_artifact_refs(main_flow_refs)
        )

    @property
    def main_flow_source_binding_plan(self) -> CompiledSourceBindingPlan:
        """Return bindings that anchor and load this group's main-flow stack."""
        declared_plan = self.execution_plan.source_binding_plan
        main_flow_refs = self.compiled_group.main_flow_input_refs_for_component(
            self.execution_plan.execution_group_scope,
            self.component_key,
            source_bindings=declared_plan,
        )
        if main_flow_refs is not None:
            return declared_plan.for_artifact_refs(main_flow_refs)
        return declared_plan.for_main_flow_scope(
            component=self.execution_plan.execution_group_scope.component,
            group_key=self.component_key,
        )

    def active_main_flow_source_binding_plan(
        self,
        payload: RuntimeArrayData,
    ) -> CompiledSourceBindingPlan:
        """Project main-flow bindings through represented payload aliases."""

        plan = self.unscoped_main_flow_source_binding_plan
        represented_names = frozenset(
            as_runtime_value(payload).image_metadata.source_provenance.represented_source_image_names
        )
        if represented_names:
            variable_components = ComponentSet.of(
                self.execution_plan.variable_components or ()
            )
            return plan.for_represented_source_stack(
                represented_names,
                variable_components=variable_components,
            )
        return plan.for_execution_axis_scope(self.axis_scope)

    @property
    def invocation_source_artifact_refs(self) -> tuple[ArtifactSpecRef, ...]:
        """Return exact source artifacts consumed by this invocation group."""

        declared_plan = self.execution_plan.source_binding_plan
        return tuple(
            dict.fromkeys(
                spec.ref()
                for invocation in self.compiled_group.invocations
                for spec in invocation.contract.artifact_inputs
                if declared_plan.binding_for_artifact_ref(spec.ref()) is not None
            )
        )

    @property
    def source_binding_plan(self) -> CompiledSourceBindingPlan:
        """Return all source bindings visible to this invocation group."""

        declared_plan = self.execution_plan.source_binding_plan
        source_refs = self.invocation_source_artifact_refs
        if source_refs:
            return declared_plan.for_artifact_refs(source_refs)
        if self.compiled_group.runtime_domain is RuntimeInvocationDomain.ARTIFACT_MANAGED:
            # The compiler has already traced stored artifact lineage to its
            # source bindings. A produced name is not itself a raw alias.
            return declared_plan
        return self.main_flow_source_binding_plan

    @property
    def axis_component(self) -> type[Axis] | None:
        if self.component_value is None:
            return None
        return self.execution_plan.execution_group_scope.component

    @property
    def axis_scope(self) -> RuntimeExecutionAxisScope:
        if self.axis_component is None:
            return RuntimeExecutionAxisScope.unscoped(
                self.execution_plan.axis_id,
                fixed_component_values=self.fixed_component_values,
            )
        return RuntimeExecutionAxisScope.from_raw(
            self.execution_plan.axis_id,
            component=self.axis_component,
            value=self.component_key,
            fixed_component_values=self.fixed_component_values,
        )

    @staticmethod
    def _select_output_plans_for_component(
        plans: ArtifactOutputPlans,
        execution_scope: ComponentGroupScope,
        component_key: str | None,
    ) -> ArtifactOutputPlans:
        ArtifactOutputPlan.require_exact_map(
            plans,
            boundary="Component artifact output",
        )
        return {
            output_key: projected_plan
            for output_key, output_plan in plans.items()
            if (
                projected_plan := output_plan.for_execution_scope(
                    execution_scope,
                    component_key,
                )
            )
            is not None
        }

    def selected_artifact_output_plans(self) -> ArtifactOutputPlans:
        """Project current compiled output declarations into this group scope."""
        return self._select_output_plans_for_component(
            self.execution_plan.artifact_outputs,
            self.execution_plan.execution_group_scope,
            self.component_key,
        )

    def _unwrapped_main_flow_output_context(
        self,
    ) -> AlignedImageSliceContext | None:
        ArtifactInputPlan.require_exact_map(
            self.execution_plan.artifact_inputs,
            boundary="Component artifact input",
        )
        return self.compiled_group.unwrapped_main_flow_output_context(
            self.selected_artifact_output_plans()
        )

    def _passes_producer_outputs_through(
        self,
        output_count: int,
        input_count: int,
    ) -> bool:
        """Whether each published slice is the producer's aligned output, passed on.

        A declared passthrough chain names no output of its own, so its slices
        keep the exact producer declaration (context and filename qualifier)
        of the input file they are aligned to.
        """
        if self._unwrapped_main_flow_output_context() is not None:
            return False
        return output_count == input_count

    def attach_default_main_output_contexts(
        self,
        projected: tuple[tuple[Any, Any], ...],
        matching_files: Sequence[str],
    ) -> tuple[tuple[Any, Any], ...]:
        output_payloads = tuple(payload for payload, _context in projected)
        if self._passes_producer_outputs_through(
            len(output_payloads), len(matching_files)
        ):
            slice_contexts = self._producer_output_contexts(matching_files)
        else:
            output_context = self._unwrapped_main_flow_output_context()
            if output_context is None:
                output_context = AlignedImageSliceContext.anonymous_main_flow()
            slice_contexts = (output_context,) * len(output_payloads)
        return tuple(zip(output_payloads, slice_contexts, strict=True))

    def default_passed_through_records(
        self,
        matching_files: Sequence[str],
        num_outputs: int,
    ) -> tuple[Any, ...] | None:
        if not self._passes_producer_outputs_through(num_outputs, len(matching_files)):
            return None
        return step_output_manifest(self.context).producer_output_records_for_paths(
            self.execution_plan, matching_files, self.context.microscope_handler.parser
        )
