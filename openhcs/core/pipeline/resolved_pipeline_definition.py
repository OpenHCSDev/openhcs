"""ResolvedPipelineDefinition model for pipeline compilation sessions."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Mapping, Sequence

from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.axes.axis_declarations import AxisFamily

from openhcs.core.callable.callable_declarations import FunctionStepExecutionScope
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.callable.invocation_contract_providers import (
    InvocationArtifactDeclarationProviderLike,
    InvocationContractProvider,
    PipelineInvocationContractProviderAuthority,
    callable_contract_artifact_declarations,
)
from openhcs.core.components.validation import GenericValidator
from openhcs.core.config.pipeline_config import GlobalPipelineConfig
from openhcs.core.pipeline.artifact_planning import (
    ArtifactGraph,
    extract_artifact_declarations,
)
from openhcs.core.pipeline.funcstep_contract_validator import FuncStepContractValidator
from openhcs.core.steps.abstract import AbstractStep


@dataclass(frozen=True)
class ResolvedPipelineDefinition(InvocationContractProvider):
    """Capture enabled saved declarations and their scope/provenance facts.

    Axis sessions derive metadata kwargs from this view and share its provider;
    authored FunctionSteps keep their public function-pattern syntax.
    """

    steps: Sequence[AbstractStep]
    step_scope_ids: Mapping[int, str]
    step_provenance: Mapping[int, Mapping[str, tuple[str | None, type | None]]]
    declaration_provider: InvocationArtifactDeclarationProviderLike = field(
        default=callable_contract_artifact_declarations, repr=False, compare=False
    )
    _artifact_graphs: tuple[ArtifactGraph, ...] | None = field(
        default=None, init=False, repr=False, compare=False
    )
    _artifact_contexts: tuple[ArtifactDeclarationStepContext, ...] = field(
        default=(), init=False, repr=False, compare=False
    )
    _future_artifact_inputs: tuple[frozenset[ArtifactSpecRef], ...] = field(
        default=(), init=False, repr=False, compare=False
    )

    def _admit_artifact_graphs(self) -> None:
        """Admit fixed contracts and forward topology once, before axis fanout."""
        if self._artifact_graphs is not None:
            return

        provider = PipelineInvocationContractProviderAuthority.provider_for_pipeline(
            self
        )
        graphs: list[ArtifactGraph] = []
        contexts: list[ArtifactDeclarationStepContext] = []
        context = ArtifactDeclarationStepContext.empty()
        for index, step in enumerate(self.steps):
            group_by = (
                step.handle_admit_artifact_graphs(FuncStepContractValidator)
            )
            context = replace(
                context, step_name=step.name, step_index=index
            ).with_source_binding_scope(
                source_bindings=step.source_bindings,
                group_by=group_by,
                input_source=step.processing_config.input_source,
                source_groups=(None,),
            )
            contexts.append(context)
            graph = (
                step.extract_artifact_graph(provider, context, self, ArtifactGraph, extract_artifact_declarations)
            )
            graph.validate_invocation_declarations()
            previous = graphs[-1] if graphs else None
            previous_pattern = None if previous is None else previous.pattern
            dependency = graph.resolve_main_input_dependency(
                step,
                index,
                execution_scope=FunctionStepExecutionScope.require_uniform(
                    graph.for_graph_admit_artifact_graphs()
                ),
                source_bindings=step.source_bindings,
                context=context,
                declared={},
                step_scope_ids=self.step_scope_ids,
                previous_dependency=(
                    None if previous is None else previous.main_input_dependency
                ),
                previous_preserves_input_main_flow=(
                    bool(previous_pattern)
                    and all(
                        bool(group.items)
                        and all(
                            item.contract.preserves_input_main_flow()
                            for item in group.items
                        )
                        for group in previous_pattern.groups
                    )
                ),
            )
            graph = graph.with_source_binding_plan(
                step.source_bindings, dependency, context
            )
            graph.config_parameters_for_step(step.name)
            graph.input_lineage_order
            graphs.append(graph)
            context = graph.advance_declaration_context(context)
        future_inputs: set[ArtifactSpecRef] = set()
        future: list[frozenset[ArtifactSpecRef]] = []
        for graph in reversed(graphs):
            future.append(frozenset(future_inputs))
            future_inputs.update(
                consumer.spec.ref()
                for consumer in (
                    *graph.consumers,
                    *graph.non_plan_consumers,
                )
            )
        # Publish all admitted state together; no factory/provider can observe a
        # partially admitted graph through the pipeline's public provider view.
        object.__setattr__(self, "_artifact_contexts", tuple(contexts))
        object.__setattr__(self, "_future_artifact_inputs", tuple(reversed(future)))
        object.__setattr__(self, "_artifact_graphs", tuple(graphs))

    @property
    def artifact_graphs(self) -> tuple[ArtifactGraph, ...]:
        self._admit_artifact_graphs()
        return self._artifact_graphs

    @property
    def artifact_contexts(self) -> tuple[ArtifactDeclarationStepContext, ...]:
        self._admit_artifact_graphs()
        return self._artifact_contexts

    @property
    def future_artifact_inputs(self) -> tuple[frozenset[ArtifactSpecRef], ...]:
        self._admit_artifact_graphs()
        return self._future_artifact_inputs

    @property
    def invocation_contract_provider(self) -> InvocationContractProvider:
        """Use admitted occurrence plans; temporary provider factories are released."""
        self._admit_artifact_graphs()
        return self

    def validate_source_group_domains(
        self,
        orchestrator: PipelineOrchestrator,
        global_config: GlobalPipelineConfig,
    ) -> None:
        """Validate declaration-owned group keys once against the whole plate."""

        validator = GenericValidator(AxisFamily.active())

        for index, (graph, context) in enumerate(
            zip(self.artifact_graphs, self.artifact_contexts)
        ):
            pattern = graph.pattern
            if pattern is None or not pattern.is_grouped:
                continue
            if not context.group_by.grouping_axes():
                continue
            if FunctionStepExecutionScope.require_uniform(
                (item.contract for item in pattern.iter_items())
            ).spans_dataset:
                continue
            result = validator.validate_dict_pattern_keys(
                pattern,
                context.group_by,
                context.step_name,
                orchestrator,
                resolved_config=global_config,
            )
            if not result.is_valid:
                raise ValueError(
                    f"FunctionStep {context.step_name!r} (index: {index}) failed "
                    f"compile-time contract validation: {result.error_message}"
                )

    def __call__(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> InvocationContractPlan | None:
        self._admit_artifact_graphs()
        return self._artifact_graphs[step_context.step_index].invocation_contract_plans[
            invocation.key
        ]

    def __post_init__(self) -> None:
        missing_scopes = [
            index
            for index in range(len(self.steps))
            if index not in self.step_scope_ids or index not in self.step_provenance
        ]
        if missing_scopes:
            raise ValueError(
                f"Resolved pipeline missing scope/provenance facts for steps {missing_scopes}."
            )
        object.__setattr__(
            self,
            "step_provenance",
            {
                index: dict(self.step_provenance[index])
                for index in range(len(self.steps))
            },
        )
        object.__setattr__(
            self,
            "step_scope_ids",
            dict(self.step_scope_ids),
        )
        object.__setattr__(
            self,
            "steps",
            tuple(
                (
                    step.with_normalized_function_pattern()
                )
                for step in self.steps
            ),
        )
