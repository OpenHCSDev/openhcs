from __future__ import annotations

from typing import Mapping

from arraypipe.artifacts.kinds import SpecialArtifactType
from openhcs.core.context.processing_context import CompiledContext
from openhcs.core.pipeline.funcstep_contract_validator import FuncStepContractValidator


def validate_dataset_scoped_contexts(
    compiled_contexts: Mapping[str, CompiledContext],
) -> tuple[int, ...]:
    """Validate dataset-scoped lifecycle invariants shared by compilation contexts."""

    memberships = {
        context_key: tuple(
            step_index
            for step_index, step_plan in sorted(context.step_plans.items())
            if step_plan.execution_scope.spans_dataset
        )
        for context_key, context in compiled_contexts.items()
    }
    distinct_memberships = frozenset(memberships.values())
    if len(distinct_memberships) != 1:
        raise ValueError(
            "Dataset-scoped step membership drifted between compiled contexts: "
            f"{memberships!r}."
        )
    (dataset_step_indexes,) = distinct_memberships
    if not dataset_step_indexes:
        return ()

    first_dataset_index = dataset_step_indexes[0]
    axis_successors = {
        context_key: tuple(
            step_plan.step_name
            for step_index, step_plan in sorted(context.step_plans.items())
            if step_index > first_dataset_index
            and not step_plan.execution_scope.spans_dataset
        )
        for context_key, context in compiled_contexts.items()
    }
    contexts_with_axis_successors = {
        context_key: successors
        for context_key, successors in axis_successors.items()
        if successors
    }
    if contexts_with_axis_successors:
        raise ValueError(
            "Dataset-scoped FunctionSteps must be terminal; axis-scoped successors "
            "are not executable after dataset-scoped processing: "
            f"{contexts_with_axis_successors!r}."
        )

    for step_index in dataset_step_indexes:
        baseline_invocations: tuple[CompiledFunctionInvocation, ...] | None = None
        baseline_source_binding_plan: CompiledSourceBindingPlan | None = None
        metadata_owners = 0
        for context_key, context in compiled_contexts.items():
            step_plan = context.step_plans[step_index]
            _validate_dataset_step_plan(step_plan)
            invocations = step_plan.compiled_function_pattern.default_group.invocations
            if baseline_invocations is None:
                baseline_invocations = invocations
                baseline_source_binding_plan = step_plan.source_binding_plan
            else:
                if invocations != baseline_invocations:
                    raise ValueError(
                        "Dataset-scoped compiled invocations drifted between contexts "
                        f"for step {step_index} ({step_plan.step_name!r}); context "
                        f"{context_key!r} differs."
                    )
                if step_plan.source_binding_plan != baseline_source_binding_plan:
                    raise ValueError(
                        "Dataset-scoped source-binding plan drifted between contexts "
                        f"for step {step_index} ({step_plan.step_name!r}); context "
                        f"{context_key!r} differs."
                    )
            if step_plan.create_workspace_metadata:
                metadata_owners += 1
        if metadata_owners != 1:
            raise ValueError(
                f"Dataset-scoped step {step_index} requires exactly one "
                f"metadata-writer output owner, got {metadata_owners}."
            )
    return dataset_step_indexes


def _validate_dataset_step_plan(step_plan: CompiledStepPlan) -> None:
    pattern = step_plan.compiled_function_pattern
    if pattern is None:
        raise ValueError(
            f"Dataset-scoped step {step_plan.step_name!r} has no compiled pattern."
        )
    if pattern.is_grouped or len(pattern.groups) != 1:
        raise ValueError(
            f"Dataset-scoped step {step_plan.step_name!r} must use one default group."
        )
    FuncStepContractValidator.validate_compiled_step_plan(step_plan)
    for invocation in pattern.default_group.invocations:
        _validate_dataset_invocation(invocation, step_plan)


def _validate_dataset_invocation(
    invocation: CompiledFunctionInvocation,
    step_plan: CompiledStepPlan,
) -> None:
    contract = invocation.contract
    FuncStepContractValidator.validate_dataset_callable_contracts(
        (contract,),
        step_plan.step_name,
    )
    if invocation.runtime_parameter_bindings:
        raise ValueError(
            f"Dataset-scoped callable {contract.function_name!r} cannot declare "
            "axis runtime parameter bindings."
        )
    declared_outputs = tuple(contract.artifact_outputs)
    if (
        len(declared_outputs) != 1
        or declared_outputs[0].artifact_type is not SpecialArtifactType
    ):
        raise ValueError(
            f"Dataset-scoped callable {contract.function_name!r} must declare "
            "exactly one SpecialArtifactType output."
        )

    declared_input_refs = contract.artifact_inputs.ref_set()
    selected_input_refs = tuple(
        edge.spec.ref() for edge in invocation.artifact_input_edges
    )
    undeclared_input_refs = tuple(
        ref for ref in selected_input_refs if ref not in declared_input_refs
    )
    missing_required_input_refs = tuple(
        spec.ref()
        for spec in contract.artifact_inputs
        if spec.required and spec.ref() not in selected_input_refs
    )
    if undeclared_input_refs or missing_required_input_refs:
        raise ValueError(
            f"Dataset-scoped invocation {invocation.key!r} artifact input refs drifted "
            f"from its module contract; undeclared={undeclared_input_refs!r}, "
            f"missing_required={missing_required_input_refs!r}."
        )

    invocation.select_inputs(step_plan.artifact_inputs)
    selected_output_refs = tuple(
        plan.ref() for plan in invocation.artifact_output_plans
    )
    expected_output_refs = tuple(spec.ref() for spec in declared_outputs)
    if selected_output_refs != expected_output_refs:
        raise ValueError(
            f"Dataset-scoped invocation {invocation.key!r} compiled outputs drifted "
            f"from declarations; expected={expected_output_refs!r}, "
            f"actual={selected_output_refs!r}."
        )
