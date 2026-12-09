"""FunctionStep declaration for pattern-based processing."""

from __future__ import annotations

import inspect
from collections.abc import Mapping, Sequence
from typing import Callable, TypeAlias, cast

from objectstate import mark_ui_special_fields, semantic_values_equal
from python_introspect import callable_declaration_kwargs

from openhcs.core.callable.function_pattern_normalization import normalize_prepared_function_pattern
from openhcs.core.steps.abstract import AbstractStep
from openhcs.core.steps.function_execution import FunctionStepExecutor


FunctionEntry: TypeAlias = Callable | tuple[Callable, dict]
FunctionSpec: TypeAlias = (
    FunctionEntry | list[FunctionEntry] | dict[str, list[FunctionEntry]]
)


@mark_ui_special_fields("func")
class FunctionStep(AbstractStep):
    """Pipeline step that delegates compiled pattern execution to FunctionStepExecutor."""

    def __init__(
        self,
        func: FunctionSpec | None = None,
        **kwargs,
    ):
        function_spec: FunctionSpec = [] if func is None else func
        if "name" not in kwargs or kwargs["name"] is None:
            kwargs["name"] = _function_step_name(function_spec)

        super().__init__(**kwargs)
        self.func = function_spec

    @classmethod
    def coerce_optional(cls, instance: object) -> FunctionStep | None:
        return instance if isinstance(instance, cls) else None

    def process(
        self,
        context: ExecutingContext,
        step_index: int,
    ) -> StepExecutionObservation:
        return FunctionStepExecutor.execute(context, step_index)

    def function_spec(self) -> FunctionSpec | None:
        """Return the declaration function spec, or None after compile stripping."""
        return self.__dict__.get("func")

    def with_function_spec(self, func: FunctionSpec) -> FunctionStep:
        """Return a shallow declaration copy with a replacement function spec."""
        from copy import copy

        step = copy(self)
        step.func = func
        return step

    def map_function_spec(self, transform):
        func_spec = self.function_spec()
        if func_spec is None:
            return self
        transformed = transform(func_spec)
        if transformed is func_spec:
            return self
        return self.with_function_spec(transformed)

    def map_function_spec_in_place(self, transform, *, step_idx: int | None = None, step_logger=None) -> None:
        func_spec = self.function_spec()
        if func_spec is None:
            if step_logger is not None:
                step_logger.debug(
                    "FUNCTION REFRESH: Step %s (%s): No function pattern",
                    step_idx,
                    self.name,
                )
            return
        old_type = type(func_spec).__name__
        self.func = transform(func_spec)
        if step_logger is not None:
            step_logger.debug(
                "FUNCTION REFRESH: Step %s (%s): %s -> %s",
                step_idx,
                self.name,
                old_type,
                type(self.func).__name__,
            )

    def occurrence_authorities(self) -> tuple[object, ...]:
        """Prefer callable-pattern authority before nominal step authority."""

        return (
            _function_spec_authority(self.func),
            *super().occurrence_authorities(),
        )

    def same_declaration(self, other: object) -> bool:
        """Compare complete declarations through callable-owned defaults."""

        if type(self) is not type(other) or not isinstance(other, FunctionStep):
            return False
        current_parameters = self.declaration_parameters()
        next_parameters = other.declaration_parameters()
        current_func = current_parameters.pop("func")
        next_func = next_parameters.pop("func")
        return semantic_values_equal(
            current_parameters,
            next_parameters,
        ) and semantic_values_equal(
            _function_spec_declaration(current_func),
            _function_spec_declaration(next_func),
        )

    def handle_admit_artifact_graphs(self, FuncStepContractValidator):
        return FuncStepContractValidator.normalized_group_by(self.processing_config.group_by, self.processing_config.variable_components, self.name, self.func)

    def with_normalized_function_pattern(self):
        return self.with_function_spec(normalize_prepared_function_pattern(self.func or []))

    def require_callable_func(self) -> None:
        if self.func is None:
            raise AttributeError(
                f"Step '{self.name}' has func=None. "
                "This usually means the pipeline was loaded from a compiled state."
            )

    def authored_function_step(self) -> FunctionStep | None:
        return None if self.func is None else self

    def extract_artifact_graph(self, provider, context, owner, ArtifactGraph, extract_artifact_declarations):
        return extract_artifact_declarations(self.func, declaration_provider=owner.declaration_provider, invocation_contract_provider=provider, step_context=context)

    def omits_main_input_for_scope(self, execution_scope) -> bool:
        return execution_scope.spans_dataset

    def validate_sequential_components_compatibility(
        self, seq_comp_values: set[str]
    ) -> None:
        var_comps = self.processing_config.variable_components
        if not var_comps:
            return
        var_comp_values = {vc.name for vc in var_comps}
        overlap = seq_comp_values & var_comp_values
        if overlap:
            raise ValueError(
                f"Step '{self.name}' has variable_components {sorted(overlap)} that conflict with "
                f"pipeline's sequential_components {sorted(seq_comp_values)}. "
                f"A component cannot be both sequential (pipeline-level) and variable (step-level). "
                f"Either remove {sorted(overlap)} from step's variable_components or from "
                f"pipeline's sequential_components."
            )

    def validate_memory_contract(
        self,
        step_index: int,
        context,
        missing_fields_fn,
        required_fields,
    ) -> None:
        if step_index not in context.step_plans:
            raise AssertionError(
                f"Memory validation requires a compiled plan for FunctionStep {self.name} (index: {step_index})."
            )
        step_plan = context.step_plans[step_index]
        compiled_pattern = step_plan.compiled_function_pattern
        if (
            compiled_pattern is not None
            and compiled_pattern.execution_scope.spans_dataset
        ):
            return
        missing_fields = missing_fields_fn(step_plan, required_fields)
        if missing_fields:
            raise AssertionError(
                f"Memory validation must set {missing_fields} for FunctionStep {step_plan.step_name} (index: {step_index})."
            )

    def validate_contract_in_pipeline(
        self,
        step_index: int,
        pipeline_context,
        dataset_scope_started: bool,
        validator,
    ) -> bool:
        return validator._validate_function_step_in_pipeline(
            self, step_index, pipeline_context, dataset_scope_started
        )

    def advance_component_scopes(self, scopes, execution_scope, compiled_pattern):
        return scopes.advance_for_compiled_pattern(
            self, execution_scope, compiled_pattern
        )

    def resolve_execution_groups(
        self,
        planner_groups,
        input_component_scopes,
        *,
        source_bindings,
        contracts,
        default_scope,
    ):
        del default_scope
        return planner_groups._function_step_execution_groups(
            self,
            input_component_scopes,
            source_bindings=source_bindings,
            contracts=contracts,
        )

    def build_compiled_function_pattern(
        self,
        planner_artifacts,
        step_index: int,
        artifact_maps,
        declarations,
    ):
        return planner_artifacts.build_step_compiled_function_pattern(
            self,
            step_index,
            artifact_maps.inputs,
            artifact_maps.outputs,
            artifact_maps.relation_source_scopes,
            artifact_maps.group_scope,
            planner_artifacts.inject_metadata(declarations),
        )


def _first_callable(func: FunctionSpec | None) -> Callable | None:
    if isinstance(func, tuple):
        return func[0]
    if isinstance(func, list) and func:
        first_item = func[0]
        if isinstance(first_item, tuple):
            return first_item[0]
        if callable(first_item):
            return first_item
    if callable(func):
        return func
    return None


def _function_step_name(func: FunctionSpec | None) -> str:
    first_callable = _first_callable(func)
    if first_callable is None:
        return FunctionStep.__name__
    try:
        return first_callable.__name__
    except AttributeError:
        return first_callable.__class__.__name__


def _function_spec_authority(value: object) -> object:
    """Return recursive callable structure while excluding editable kwargs."""

    if _is_function_entry(value):
        func = cast(Callable, value[0] if isinstance(value, tuple) else value)
        return inspect.unwrap(func)
    if isinstance(value, Mapping):
        return tuple(
            (key, _function_spec_authority(nested_value))
            for key, nested_value in sorted(
                value.items(),
                key=lambda item: str(item[0]),
            )
        )
    if isinstance(value, Sequence) and not isinstance(value, (str, bytes, bytearray)):
        return tuple(_function_spec_authority(nested_value) for nested_value in value)
    return value


def _function_spec_declaration(value: object) -> object:
    """Return the canonical semantic declaration of a function pattern."""

    if _is_function_entry(value):
        func, kwargs = value if isinstance(value, tuple) else (value, {})
        return (
            inspect.unwrap(func),
            callable_declaration_kwargs(
                func,
                kwargs,
                values_equal=semantic_values_equal,
            ),
        )
    if isinstance(value, Mapping):
        return tuple(
            (key, _function_spec_declaration(nested_value))
            for key, nested_value in sorted(
                value.items(),
                key=lambda item: str(item[0]),
            )
        )
    if isinstance(value, Sequence) and not isinstance(value, (str, bytes, bytearray)):
        return tuple(_function_spec_declaration(item) for item in value)
    return value


def _is_function_entry(value: object) -> bool:
    """Return whether a value is one callable pattern entry."""

    return callable(value) or (
        isinstance(value, tuple)
        and len(value) == 2
        and callable(value[0])
        and isinstance(value[1], Mapping)
    )
