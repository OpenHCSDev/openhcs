"""Invocation-aware artifact declarations for function-pattern compilation."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace


from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.artifacts.kinds import ImageArtifactType
from openhcs.core.config.input_source import InputSource, ReadPreviousStep
from openhcs.core.config.pipeline_config import EMPTY_SOURCE_BINDINGS
from openhcs.core.axes.axis_declarations import Ungrouped, is_grouping_declaration
from openhcs.core.pipeline.artifact_declarations import ArtifactProducer
from openhcs.core.axes.axis_declarations import GroupingDeclaration
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig

PIPELINE_INPUT_ARTIFACT = ArtifactSpec.input(
    "__openhcs_pipeline_input", ImageArtifactType
)


def unnamed_main_flow_artifact_name(
    step_index: int,
    invocation_key: FunctionInvocationKey,
) -> str:
    """Return the deterministic compiler-only identity for unnamed main flow."""


    if not isinstance(step_index, int) or step_index < 0:
        raise TypeError(
            "Unnamed main-flow identity requires a non-negative step index."
        )
    if not isinstance(invocation_key, FunctionInvocationKey):
        raise TypeError(
            "Unnamed main-flow identity requires FunctionInvocationKey, got "
            f"{type(invocation_key).__name__}."
        )
    return (
        f"__openhcs_main_flow_step_{step_index + 1}_"
        f"{invocation_key.group_key}_{invocation_key.position + 1}_"
        f"{invocation_key.function_name}"
    )


@dataclass(frozen=True)
class ArtifactDeclarationStepContext:
    """Compile-time step context available to artifact declaration providers."""

    step_name: str | None = None
    step_index: int | None = None
    source_bindings: StepSourceBindingsConfig = EMPTY_SOURCE_BINDINGS
    group_by: type[GroupingDeclaration] = Ungrouped
    input_source: type[InputSource] = ReadPreviousStep
    available_artifacts: ArtifactSpecCollection = field(
        default_factory=lambda: ArtifactSpecCollection(())
    )
    main_flow_artifacts: ArtifactSpecCollection = field(
        default_factory=lambda: ArtifactSpecCollection(())
    )
    available_artifact_producers: tuple[ArtifactProducer, ...] = ()

    @classmethod
    def empty(cls) -> ArtifactDeclarationStepContext:
        """Return a context for provider paths that are not step-aware."""
        return cls()

    def require_step_index(self, context_message: str) -> int:
        """Return the declared step index, failing loud with ``context_message`` if absent."""
        if self.step_index is None:
            raise ValueError(context_message)
        return self.step_index

    def __post_init__(self) -> None:
        if self.step_name is not None and not isinstance(self.step_name, str):
            raise TypeError(
                "ArtifactDeclarationStepContext.step_name must be str or None, "
                f"got {type(self.step_name).__name__}."
            )
        if self.step_index is not None and not isinstance(self.step_index, int):
            raise TypeError(
                "ArtifactDeclarationStepContext.step_index must be int or None, "
                f"got {type(self.step_index).__name__}."
            )
        if not is_grouping_declaration(self.group_by):
            raise TypeError(
                "ArtifactDeclarationStepContext.group_by must be an axis or "
                f"Ungrouped, got {self.group_by!r}."

            )
        for field_name, collection in (
            ("available_artifacts", self.available_artifacts),
            ("main_flow_artifacts", self.main_flow_artifacts),
        ):
            if not isinstance(collection, ArtifactSpecCollection):
                raise TypeError(
                    f"ArtifactDeclarationStepContext.{field_name} must be "
                    "ArtifactSpecCollection, got "
                    f"{type(collection).__name__}."
                )
            object.__setattr__(
                self,
                field_name,
                ArtifactSpecCollection(collection.specs),
            )
        producers = tuple(self.available_artifact_producers)
        object.__setattr__(self, "available_artifact_producers", producers)

    def with_source_declarations(
        self,
        source_specs: Iterable[ArtifactSpec],
        *,
        source_groups: tuple[str | None, ...] = (),
    ) -> ArtifactDeclarationStepContext:
        """Return this context after adding source declarations for the step."""

        declared_sources = ArtifactSpecCollection(source_specs)
        primary_source_refs = frozenset(
            binding.input_spec().ref()
            for binding in self.source_bindings.primary_plane_bindings
        )

        def _build_start_declarations():
            resolved_main_flow = ArtifactSpecCollection(
                spec for spec in declared_sources if spec.ref() in primary_source_refs
            )
            if not resolved_main_flow:
                resolved_main_flow = ArtifactSpecCollection((PIPELINE_INPUT_ARTIFACT,))
                return (
                    resolved_main_flow,
                    declared_sources.rebind(resolved_main_flow.specs),
                    (ArtifactProducer(PIPELINE_INPUT_ARTIFACT, source_groups, ()),),
                )
            return resolved_main_flow, declared_sources, ()

        main_flow_artifacts, declared_sources, source_producers = (
            self.input_source.resolve_source_declarations(
                step_index=self.step_index,
                main_flow_artifacts=self.main_flow_artifacts,
                build_start_declarations=_build_start_declarations,
                keep_current=lambda: (self.main_flow_artifacts, declared_sources, ()),
            )
        )
        source_refs = frozenset(
            spec.ref().for_plan_type(ArtifactInputPlan)
            for spec in declared_sources.specs
        )
        return replace(
            self,
            available_artifacts=self.available_artifacts.rebind(declared_sources.specs),
            main_flow_artifacts=main_flow_artifacts,
            available_artifact_producers=(
                *source_producers,
                *(
                    producer
                    for producer in self.available_artifact_producers
                    if producer.spec.ref().for_plan_type(ArtifactInputPlan)
                    not in source_refs
                ),
            ),
        )

    def available_artifact_producer_for(
        self,
        spec: ArtifactSpec,
    ) -> ArtifactProducer | None:
        """Return the exact active producer for an artifact declaration."""

        if not isinstance(spec, ArtifactSpec):
            raise TypeError(
                "Artifact producer lookup requires ArtifactSpec, got "
                f"{type(spec).__name__}."
            )
        input_ref = spec.ref().for_plan_type(ArtifactInputPlan)
        matches = tuple(
            producer
            for producer in self.available_artifact_producers
            if producer.spec.ref().for_plan_type(ArtifactInputPlan) == input_ref
        )
        if len(matches) > 1:
            raise ValueError(
                "Artifact declaration context has multiple active producers for "
                f"{input_ref!r}."
            )
        return matches[0] if matches else None

    def with_source_binding_scope(
        self,
        *,
        source_bindings: StepSourceBindingsConfig,
        group_by: type[GroupingDeclaration],
        input_source: type[InputSource],
        source_groups: tuple[str | None, ...] = (),
    ) -> ArtifactDeclarationStepContext:
        """Apply one resolved step's source scope and declared source artifacts."""

        scoped = replace(
            self,
            source_bindings=source_bindings,
            group_by=group_by,
            input_source=input_source,
        )
        return scoped.with_source_declarations(
            (binding.input_spec() for binding in source_bindings.binding_declarations),
            source_groups=source_groups,
        )

    def advance_artifact_graph(
        self,
        graph: ArtifactGraph,
        *,
        main_flow_artifacts: ArtifactSpecCollection,
    ) -> ArtifactDeclarationStepContext:
        """Return the forward declaration context after one artifact graph."""
        if not isinstance(main_flow_artifacts, ArtifactSpecCollection):
            raise TypeError(
                "Artifact graph advancement requires an ArtifactSpecCollection "
                "for main flow."
            )
        produced_refs = frozenset(
            producer.spec.ref().for_plan_type(ArtifactInputPlan)
            for producer in graph.producers
        )
        return replace(
            self,
            available_artifacts=self.available_artifacts.rebind(
                producer.spec for producer in graph.producers
            ),
            main_flow_artifacts=main_flow_artifacts,
            available_artifact_producers=(
                *(
                    producer
                    for producer in self.available_artifact_producers
                    if producer.spec.ref().for_plan_type(ArtifactInputPlan)
                    not in produced_refs
                ),
                *graph.producers,
            ),
        )

    def for_step_context_measurement_artifact_name(self, owner):
        """Handle step_context presence for CellProfilerModuleArtifactContracts.measurement_artifact_name."""
        return owner.require_module_name() if self.step_name is None else self.step_name


@dataclass(frozen=True)
class InvocationContractPlan:
    """Compile-time replacement contract plus kwargs consumed by planning."""

    contract: CallableContract
    consumed_kwarg_names: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        consumed_names = tuple(self.consumed_kwarg_names)
        if any(not isinstance(name, str) or not name for name in consumed_names):
            raise TypeError(
                "InvocationContractPlan.consumed_kwarg_names must contain "
                "non-empty strings."
            )
        if len(frozenset(consumed_names)) != len(consumed_names):
            raise ValueError(
                "InvocationContractPlan.consumed_kwarg_names cannot contain duplicates."
            )
        object.__setattr__(self, "consumed_kwarg_names", consumed_names)

    def consume_authored_kwargs(
        self,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[object, object], ...]:
        """Remove compile-only kwargs after proving the user authored them."""

        authored_names = frozenset(name for name, _value in invocation.kwargs)
        missing = tuple(
            name for name in self.consumed_kwarg_names if name not in authored_names
        )
        if missing:
            raise ValueError(
                "Invocation contract consumed kwargs that were not authored for "
                f"step {step_context.step_index!r} ({step_context.step_name!r}), "
                f"invocation {invocation.key!r}: {missing!r}."
            )
        consumed_names = frozenset(self.consumed_kwarg_names)
        return tuple(
            (name, value)
            for name, value in invocation.kwargs
            if name not in consumed_names
        )
