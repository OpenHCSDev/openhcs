"""
Abstract Step Interface

This module defines the AbstractStep interface, which is the base class for all steps
in the OpenHCS pipeline. It provides the core functionality for step execution,
validation, and state management.
"""
from __future__ import annotations


import abc
import inspect
from dataclasses import is_dataclass
from typing import get_type_hints

from arraypipe.axes.axis_declarations import Ungrouped
from objectstate import get_base_type_for_lazy, semantic_values_equal


from openhcs.core.config.pipeline_config import (
    LazyDtypeConfig,
    LazyProcessingConfig,
    LazyStepMaterializationConfig,
    LazyStepSourceBindingsConfig,
    StepSourceBindingsConfig,
)
from openhcs.core.config.streaming_config_base import (
    LazyStepPartitionFilterConfig,
    LazyStreamingDefaults,
    StreamingConfig,
)


# def get_step_id(step: 'AbstractStep') -> str:
#    """
#    Generate a stable step ID from a step object reference.
#
#    This function provides a deterministic way to derive a step's ID
#    from its object reference, enabling stateless execution where
#    step objects don't need to store their own IDs as attributes.
#
#    Args:
#        step: The step object to generate an ID for
#
#    Returns:
#        A stable string ID based on the step object's identity
#
#    Note:
#        This uses the same algorithm as step.__init__() to ensure
#        consistency between compilation and execution phases.
#    """
#    return str(id(step))


class AbstractStep(abc.ABC):
    """
    Abstract base class for all steps in the OpenHCS pipeline.

    This class defines the interface that all steps must implement.
    Steps are stateful during pipeline definition and compilation (holding attributes
    like name, input/output memory types, etc.). After compilation, these attributes
    are stripped by the StepAttributeStripper, and the step instances become
    stateless shells. During execution, steps operate solely based on the
    ExecutingContext (which is frozen) and their specific plan within
    context.step_plans.

    Input Source Control:

    ``processing_config.input_source`` controls the ordinary main-flow source:

    - ReadPreviousStep (default): Standard pipeline chaining where the step
      consumes the previous step's main-flow result. This maintains normal
      sequential data flow.

    - ReadPipelineStart: The step consumes pipeline-start main flow,
      bypassing previous step results. This replaces the @chain_breaker decorator
      functionality and is used for position generation and quality control.

    Separately named inputs are callable artifact declarations satisfied through
    source bindings or prior artifact producers; they are not another
    ``InputSource`` value.

    Usage Examples:

    Standard processing step (default):
    ```python
    step = FunctionStep(
        func=my_processing_function,
        name="process_images",
        processing_config=LazyProcessingConfig(
            input_source=ReadPreviousStep,
        ),
    )
    ```

    Position generation accessing original images:
    ```python
    step = FunctionStep(
        func=ashlar_compute_tile_positions_gpu,
        name="compute_positions",
        processing_config=LazyProcessingConfig(
            input_source=ReadPipelineStart,
        ),
    )
    ```

    """

    @classmethod
    def coerce_optional(cls, value: object) -> AbstractStep | None:
        return value if isinstance(value, cls) else None

    @classmethod
    def config_classes_by_field_name(cls) -> dict[str, type]:
        """Return config kwargs declared by this root's constructor signature."""

        del cls
        type_hints = get_type_hints(AbstractStep.__init__)
        return {
            field_name: declared_type
            for field_name, parameter in inspect.signature(
                AbstractStep.__init__
            ).parameters.items()
            if field_name != "self"
            and parameter.kind is inspect.Parameter.KEYWORD_ONLY
            and isinstance((declared_type := type_hints.get(field_name)), type)
            and is_dataclass(get_base_type_for_lazy(declared_type) or declared_type)
        }

    def declaration_parameters(self) -> dict[str, object]:
        """Return the public values owned by this step declaration."""

        return {
            name: value
            for name, value in vars(self).items()
            if not name.startswith("_")
        }

    def same_declaration(self, other: object) -> bool:
        """Return whether another step is the same complete declaration."""

        return (
            type(self) is type(other)
            and isinstance(other, AbstractStep)
            and semantic_values_equal(
                self.declaration_parameters(),
                other.declaration_parameters(),
            )
        )

    def occurrence_authorities(self) -> tuple[object, ...]:
        """Return ordered authorities for reconciling declaration occurrences."""

        return (type(self),)

    # Attributes like input_memory_type, output_memory_type, etc.,
    # are defined in concrete subclasses (e.g., FunctionStep) as needed.

    def __init__(
        self,
        *,  # Force keyword-only arguments
        name: str = None,
        description: str = None,
        enabled: bool = True,
        debug_pause: bool = False,
        dtype_config: LazyDtypeConfig = LazyDtypeConfig(),
        processing_config: LazyProcessingConfig = LazyProcessingConfig(),
        source_bindings: LazyStepSourceBindingsConfig = LazyStepSourceBindingsConfig(),
        step_partition_filter_config: LazyStepPartitionFilterConfig = LazyStepPartitionFilterConfig(),
        step_materialization_config: LazyStepMaterializationConfig = LazyStepMaterializationConfig(),
        streaming_defaults: LazyStreamingDefaults = LazyStreamingDefaults(),
        **streaming_configs: StreamingConfig,
    ) -> None:
        """
        Initialize a step. These attributes are primarily used during the
        pipeline definition and compilation phase. After compilation, step
        instances are stripped of these attributes by StepAttributeStripper
        to enforce statelessness during execution.

        Args:
            name: Human-readable name for the step. Defaults to class name.
            description: Optional description of what this step does.
            enabled: Whether this step is enabled. Disabled steps are filtered out
                    during pipeline compilation. Defaults to True.
            debug_pause: Whether bounded debug "run to pause" should stop after
                    this step. This is definition-time debug metadata and does
                    not affect normal execution.
            dtype_config: Output dtype policy for this step's decorated callable.
                Unset fields inherit the pipeline dtype policy.
            processing_config: Stack-axis components, post-assembly grouping,
                and previous-step versus pipeline-start main-flow source for
                this step. Pipeline-level sequential processing is owned
                separately by SequentialProcessingConfig.
            source_bindings: Named semantic inputs selected for this step from
                pipeline sources or prior step artifacts.
            step_partition_filter_config: Wells eligible to execute this step. The
                step policy can narrow but cannot restore wells removed by the
                pipeline execution-domain filter.
            step_materialization_config: Optional persistent checkpoint of this
                step's ordinary main-flow result. Named artifacts have an
                independent persistence plan.
            streaming_defaults: Shared viewer enablement, well selection,
                lifetime, host, and transport defaults inherited by this step's
                registered viewer configurations.
        """
        self.name = name or self.__class__.__name__
        self.description = description
        self.enabled = enabled
        self.debug_pause = debug_pause
        self.dtype_config = dtype_config
        self.processing_config = processing_config
        if not isinstance(source_bindings, StepSourceBindingsConfig):
            raise TypeError(
                "AbstractStep.source_bindings must be StepSourceBindingsConfig, "
                f"got {type(source_bindings).__name__}."
            )
        self.source_bindings = source_bindings
        self.step_partition_filter_config = step_partition_filter_config
        self.step_materialization_config = step_materialization_config
        self.streaming_defaults = streaming_defaults
        for viewer_family, streaming_config_cls in StreamingConfig.__registry__.items():
            config_key = viewer_family.config_key
            setattr(
                self,
                config_key,
                streaming_configs.pop(config_key, streaming_config_cls()),
            )
        if streaming_configs:
            unexpected = next(iter(streaming_configs))
            raise TypeError(
                f"AbstractStep.__init__() got an unexpected keyword argument {unexpected!r}"
            )
        self._scope_token: str | None = None

        # Internal compiler hints - set by path planner during compilation
        self.__input_dir__ = None
        self.__output_dir__ = None

        # Generate a stable step_id based on object id at instantiation.
        # This ID is used to link the step object to its plan in the context.

    #        self.step_id = str(id(self))

    @abc.abstractmethod
    def process(
        self,
        context: ExecutingContext,
        step_index: int,
    ) -> StepExecutionObservation:
        """
        Process the step with the given context and step index.

        This method must be implemented by all step subclasses.
        During execution, the step instance is stateless. All necessary
        configuration and paths are retrieved from context.step_plans[self.step_id].
        The context itself is frozen and must not be modified.
        Outputs are written to VFS via context.filemanager based on the steps plan.
        The returned observation reports the exact persistent artifact writes
        performed during this step execution.

        Args:
            context: The frozen ExecutingContext containing all required fields,
                     including step_plans and filemanager.
        """
        raise NotImplementedError(
            "AbstractStep.process() must be implemented by subclasses"
        )

    def handle_admit_artifact_graphs(self, FuncStepContractValidator):
        """Dispatch behavior for _admit_artifact_graphs."""
        return Ungrouped

    def with_normalized_function_pattern(self):
        """Return this step with its function pattern normalized."""
        return self

    def require_callable_func(self) -> None:
        """Ensure this step carries an uncompiled callable before submission."""

    def authored_function_step(self):
        """Return this step if it owns an authored function pattern, else None."""
        return None

    def extract_artifact_graph(self, provider, context, owner, ArtifactGraph, extract_artifact_declarations):
        """Dispatch behavior for _admit_artifact_graphs."""
        return ArtifactGraph.empty()

    def map_function_spec(self, transform):
        """Return a copy with any owned function spec transformed; non-function steps are unchanged."""
        del transform
        return self

    def map_function_spec_in_place(self, transform, *, step_idx: int | None = None, step_logger=None) -> None:
        """Transform any owned function spec in place; non-function steps are no-ops."""
        del transform, step_idx, step_logger

    def omits_main_input_for_scope(self, execution_scope) -> bool:
        """Whether this step takes no main-flow input under ``execution_scope``."""
        del execution_scope
        return False

    def validate_sequential_components_compatibility(
        self, seq_comp_values: set[str]
    ) -> None:
        """Validate this step's variable components against sequential pipeline axes."""
        del seq_comp_values

    def validate_memory_contract(
        self,
        step_index: int,
        context,
        missing_fields_fn,
        required_fields,
    ) -> None:
        """Validate compiled memory-contract fields for this step."""
        del step_index, context, missing_fields_fn, required_fields

    def validate_contract_in_pipeline(
        self,
        step_index: int,
        pipeline_context,
        dataset_scope_started: bool,
        validator,
    ) -> bool:
        """Validate this step's function contract and return updated plate-scope state."""
        del step_index, pipeline_context, validator
        return dataset_scope_started

    def advance_component_scopes(self, scopes, execution_scope, compiled_pattern):
        """Advance component scopes across this step; non-function steps keep scopes."""
        del execution_scope, compiled_pattern
        return scopes

    def resolve_execution_groups(
        self,
        planner_groups,
        input_component_scopes,
        *,
        source_bindings,
        contracts,
        default_scope,
    ):
        """Resolve execution groups for this step."""
        del planner_groups, input_component_scopes, source_bindings, contracts
        return default_scope

    def build_compiled_function_pattern(
        self,
        planner_artifacts,
        step_index: int,
        artifact_maps,
        declarations,
    ):
        """Build the compiled function pattern for this step, or None."""
        del planner_artifacts, step_index, artifact_maps, declarations
        return None


def _refresh_step_streaming_config_signature() -> None:
    """Expose every registered StreamingConfig as an explicit keyword-only parameter."""
    init_fn = AbstractStep.__init__
    base_sig = inspect.signature(init_fn)
    params = [
        param
        for param in base_sig.parameters.values()
        if param.kind is not inspect.Parameter.VAR_KEYWORD
    ]
    annotations = dict(init_fn.__annotations__)
    annotations.pop("streaming_configs", None)
    for viewer_family, streaming_config_cls in StreamingConfig.__registry__.items():
        config_key = viewer_family.config_key
        params.append(
            inspect.Parameter(
                config_key,
                inspect.Parameter.KEYWORD_ONLY,
                default=streaming_config_cls(),
                annotation=streaming_config_cls,
            )
        )
        annotations[config_key] = streaming_config_cls
    init_fn.__signature__ = base_sig.replace(parameters=params)
    init_fn.__annotations__ = annotations


_refresh_step_streaming_config_signature()
