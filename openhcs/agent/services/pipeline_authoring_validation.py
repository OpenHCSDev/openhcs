"""Validation helpers and error types for agent pipeline authoring."""

from __future__ import annotations

import inspect
from collections.abc import Mapping
from typing import TypeAlias

from objectstate import get_base_type_for_lazy
from python_introspect import JsonObject, JsonValue

from formbridge.contracts import AgentWarning
from openhcs.agent.dto.config import ConfigPatch
from openhcs.agent.dto.pipeline import FunctionStepSpec, PipelineRef
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.services.config_patch_coercion import coerce_dataclass_patch_values
from openhcs.agent.services.parameter_documentation_policy import PARAMETER_DOCUMENTATION_POLICY
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.invocation_contract_providers import PipelineInvocationContractProviderAuthority
from openhcs.core.steps.abstract import AbstractStep

StepConfig: TypeAlias = object


PIPELINE_EMPTY_WARNING = AgentWarning(
    code="pipeline_empty",
    message="Pipeline draft has no FunctionStep entries; it will render as a no-op.",
    hint=(
        "Use openhcs_search_functions to find processing functions, then "
        "openhcs_add_function_step to add at least one step before compile or run."
    ),
)


class PipelineAuthoringError(AgentFacingErrorMixin, ValueError):
    """Base class for pipeline authoring failures intended for agents."""


class UnknownPipelineIdError(PipelineAuthoringError):
    """Raised when an in-memory pipeline draft id is not present."""

    agent_error_code = "unknown_pipeline_id"
    agent_error_hint = (
        "Create a draft with openhcs_create_pipeline in this same MCP session, "
        "then reuse the returned pipeline_id."
    )

    def __init__(self, pipeline_id: str) -> None:
        self.pipeline_id = pipeline_id
        super().__init__(f"Unknown OpenHCS pipeline_id: {pipeline_id}")


class DuplicatePipelineStepIdError(PipelineAuthoringError):
    """Raised when a draft already contains the requested step id."""

    agent_error_code = "duplicate_pipeline_step_id"
    agent_error_hint = (
        "Omit step_id to let OpenHCS generate one, or retry with a unique step_id "
        "for this pipeline draft."
    )

    def __init__(self, step_id: str) -> None:
        self.step_id = step_id
        super().__init__(f"Duplicate step_id in pipeline: {step_id}")


class InvalidFunctionKwargsError(PipelineAuthoringError):
    """Raised when a draft function spec passes kwargs not accepted by a callable."""

    agent_error_code = "invalid_function_kwargs"

    def __init__(
        self,
        function_id: str,
        invalid_kwargs: tuple[str, ...],
        accepted_kwargs: tuple[str, ...],
    ) -> None:
        self.function_id = function_id
        self.invalid_kwargs = invalid_kwargs
        self.accepted_kwargs = accepted_kwargs
        valid_text = ", ".join(accepted_kwargs) if accepted_kwargs else "<none>"
        invalid_text = ", ".join(invalid_kwargs)
        self.agent_error_hint = (
            "Call openhcs_describe_function for this function_id and use only "
            f"accepted kwargs. Accepted kwargs: {valid_text}."
        )
        super().__init__(
            f"Invalid kwargs for OpenHCS function {function_id}: {invalid_text}."
        )


class MissingFunctionKwargsError(PipelineAuthoringError):
    """Raised when required agent-supplied callable kwargs are omitted."""

    agent_error_code = "missing_function_kwargs"

    def __init__(
        self,
        function_id: str,
        missing_kwargs: tuple[str, ...],
    ) -> None:
        self.function_id = function_id
        self.missing_kwargs = missing_kwargs
        missing_text = ", ".join(missing_kwargs)
        self.agent_error_hint = (
            "Call openhcs_describe_function for this function_id and provide "
            f"required agent kwargs: {missing_text}."
        )
        super().__init__(
            "Missing required kwargs for OpenHCS function "
            f"{function_id}: {missing_text}."
        )


def _pipeline_id(pipeline_ref: PipelineRef | str) -> str:
    return (
        pipeline_ref.pipeline_id
        if isinstance(pipeline_ref, PipelineRef)
        else pipeline_ref
    )


def _validate_callable_kwargs(
    function_id: str,
    func,
    kwargs: Mapping[str, JsonValue],
) -> None:
    signature = inspect.signature(func)
    contract = CallableContract.from_callable(func)
    accepted_kwargs = PARAMETER_DOCUMENTATION_POLICY.agent_parameter_names(
        func, contract,
    )
    invalid_kwargs = tuple(kwarg for kwarg in kwargs if kwarg not in accepted_kwargs)
    if invalid_kwargs:
        raise InvalidFunctionKwargsError(
            function_id,
            invalid_kwargs=invalid_kwargs,
            accepted_kwargs=accepted_kwargs,
        )
    missing_kwargs = tuple(
        parameter.name
        for parameter in PARAMETER_DOCUMENTATION_POLICY.parameter_specs(func)
        if parameter.required and parameter.name not in kwargs
    )
    if missing_kwargs:
        raise MissingFunctionKwargsError(
            function_id,
            missing_kwargs=missing_kwargs,
        )
    compile_only = PipelineInvocationContractProviderAuthority.compile_time_parameter_names(contract)
    signature.bind_partial(**{
        name: value for name, value in kwargs.items() if name not in compile_only
    })


def _step_config_kwargs(step_spec: FunctionStepSpec) -> dict[str, StepConfig]:
    return {
        kwarg: _instantiate_config_patch(patch)
        for kwarg, patch in step_spec.step_config_overrides.items()
    }


def _step_config_patches(
    values_by_field_name: Mapping[str, JsonObject],
) -> dict[str, ConfigPatch]:
    class_by_field_name = AbstractStep.config_classes_by_field_name()
    unknown = tuple(
        field_name
        for field_name in values_by_field_name
        if field_name not in class_by_field_name
    )
    if unknown:
        valid_fields = ", ".join(sorted(class_by_field_name))
        raise ValueError(
            f"Unknown OpenHCS step config override field(s): {', '.join(unknown)}. "
            f"Valid fields: {valid_fields}."
        )
    return {
        field_name: ConfigPatch(
            config_type=class_by_field_name[field_name].__name__,
            values=dict(values),
        )
        for field_name, values in values_by_field_name.items()
    }


def _step_config_class_by_config_type() -> dict[str, type[StepConfig]]:
    return {
        config_class.__name__: config_class
        for config_class in AbstractStep.config_classes_by_field_name().values()
    }


def _step_config_class_from_patch(patch: ConfigPatch) -> type[StepConfig]:
    class_by_config_type = _step_config_class_by_config_type()
    try:
        return class_by_config_type[patch.config_type]
    except KeyError as exc:
        valid_types = ", ".join(sorted(class_by_config_type))
        raise ValueError(
            "Unknown OpenHCS step config type: "
            f"{patch.config_type}. Valid types: {valid_types}."
        ) from exc


def _instantiate_config_patch(patch: ConfigPatch) -> StepConfig:
    config_class = _step_config_class_from_patch(patch)
    coercion_class = get_base_type_for_lazy(config_class) or config_class
    values = coerce_dataclass_patch_values(coercion_class, patch.values)
    return config_class(**values)
