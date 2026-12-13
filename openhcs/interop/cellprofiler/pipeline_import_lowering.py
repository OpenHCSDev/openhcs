from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace

from arraypipe.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_normalization import normalize_function_pattern
from arraypipe.callable.function_pattern_syntax import (
    DEFAULT_GROUP_KEY,
    FunctionInvocationKey,
    FunctionPatternSyntax,
)
from arraypipe.callable.invocation_artifacts import (
    ArtifactDeclarationStepContext,
    InvocationContractPlan,
)
from arraypipe.config.input_source import InputSource
from arraypipe.config.pipeline_config import ProcessingConfig, StepSourceBindingsConfig
from arraypipe.pipeline.artifact_declarations import ArtifactProducer
from arraypipe.pipeline.artifact_planning import extract_artifact_declarations
from arraypipe.source.source_binding_declarations import source_binding_group_keys_for_group_by

from openhcs.interop.cellprofiler.compile_time_contracts import CellProfilerInvocationContractProvider
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


@dataclass(frozen=True, slots=True)
class _SelectedInputBindingOccurrence:
    """One binding-owned explicit input selection on a parsed target unit."""

    binding: SettingToKeywordBinding
    refs: tuple[ArtifactSpecRef, ...]


@dataclass(frozen=True, kw_only=True)
class _LoweredModuleConfigFields:
    """Shared processing and step source-binding config for lowered CP modules."""

    processing_config: ProcessingConfig
    step_source_bindings: StepSourceBindingsConfig


@dataclass(frozen=True, slots=True, kw_only=True)
class _ParsedTargetUnit(_LoweredModuleConfigFields):
    """One exact parsed module invocation before public pattern lowering."""

    module: ModuleBlock
    invocation_key: FunctionInvocationKey
    contract: CallableContract
    raw_callable: Callable[..., object]
    behavior_kwargs: dict[str, object]
    compile_kwargs: dict[str, object]
    identity_kwargs: dict[str, object]
    context: ArtifactDeclarationStepContext
    output_producers: tuple[ArtifactProducer, ...]
    selected_input_bindings: tuple[_SelectedInputBindingOccurrence, ...]
    target_position: int


@dataclass(frozen=True, slots=True)
class _PublicKwargProjection:
    """Public kwargs plus immutable per-unit selection analysis."""

    kwargs: dict[str, object]
    units: tuple[_ParsedTargetUnit, ...]


@dataclass(frozen=True, slots=True, kw_only=True)
class _LoweredModuleBatch(_LoweredModuleConfigFields):
    """One module batch lowered by the sole pattern-shape owner."""

    function_pattern: FunctionPatternSyntax
    accepted_context: ArtifactDeclarationStepContext
    next_module_num: int
    units: tuple[_ParsedTargetUnit, ...]


def _public_step_source_bindings(
    source_bindings: StepSourceBindingsConfig,
    artifact_inputs: Iterable[ArtifactSpec],
    input_source: type[InputSource],
) -> StepSourceBindingsConfig:
    """Project only direct source inputs loaded beside the resolved main flow."""

    return input_source.public_step_source_bindings(source_bindings, artifact_inputs)


def _public_kwargs_for_target(
    module_type: type[CellProfilerModule],
    units: tuple[_ParsedTargetUnit, ...],
    *,
    candidate_group_keys: tuple[str, ...],
    step_context: ArtifactDeclarationStepContext,
) -> _PublicKwargProjection | None:
    """Analyze or project exact identities through their owning bindings."""

    def merged_identity_value(
        binding: SettingToKeywordBinding,
        selected_units: tuple[_ParsedTargetUnit, ...],
    ) -> object | None:
        parameter_name = binding.require_parameter_name()
        if not selected_units or any(
            parameter_name not in unit.identity_kwargs for unit in selected_units
        ):
            return None
        values = tuple(unit.identity_kwargs[parameter_name] for unit in selected_units)
        if not binding.repeated or (
            binding.require_artifact_plan_type().handle_merged_identity_value(binding)
        ):
            return (
                values[0] if all(value == values[0] for value in values[1:]) else None
            )
        identities: list[object] = []
        for value in values:
            for identity in value if isinstance(value, (tuple, list)) else (value,):
                if identity not in identities:
                    identities.append(identity)
        if not identities:
            return None
        return identities[0] if len(identities) == 1 else tuple(identities)

    base_kwargs = {
        **units[0].behavior_kwargs,
        **units[0].compile_kwargs,
    }
    if any(
        {**unit.behavior_kwargs, **unit.compile_kwargs} != base_kwargs for unit in units
    ):
        return None

    retained_identity: dict[str, object] = {}
    analyzed_units = units

    for binding in module_type.declared_artifact_bindings(plan_type=ArtifactInputPlan):
        parameter_name = binding.require_parameter_name()
        active_units = tuple(
            unit
            for unit in analyzed_units
            if binding
            in module_type.active_artifact_bindings(
                unit.module,
                invocation_key=unit.invocation_key,
            )
        )
        selected_units = tuple(
            unit
            for unit in active_units
            if any(
                selection.binding is binding
                for selection in unit.selected_input_bindings
            )
        )
        if not selected_units:
            continue
        retained_value = merged_identity_value(binding, active_units)
        if retained_value is None:
            return None
        retained_identity[parameter_name] = retained_value

    declared_input_bindings = module_type.declared_artifact_bindings(
        plan_type=ArtifactInputPlan
    )
    while True:
        candidate_occurrences_by_binding: dict[
            SettingToKeywordBinding,
            list[tuple[ArtifactSpec, ...]],
        ] = {binding: [] for binding in declared_input_bindings}
        candidate_kwargs = {**base_kwargs, **retained_identity}
        for group_key in candidate_group_keys or (DEFAULT_GROUP_KEY,):
            leaf: FunctionPatternSyntax = (
                units[0].raw_callable
                if not candidate_kwargs
                else (units[0].raw_callable, candidate_kwargs)
            )
            pattern: FunctionPatternSyntax = (
                leaf if group_key == DEFAULT_GROUP_KEY else {group_key: leaf}
            )
            candidate_invocation = next(
                normalize_function_pattern(pattern).iter_items()
            )
            candidate_blocks, _consumed_names = (
                module_type.module_blocks_for_invocation(
                    invocation=candidate_invocation,
                    step_context=step_context,
                )
            )
            for binding in declared_input_bindings:
                candidate_occurrences_by_binding[binding].extend(
                    module_type.artifact_input_occurrences_for_binding(
                        candidate_blocks,
                        binding=binding,
                        invocation_key=candidate_invocation.key,
                        step_context=step_context,
                    )
                )

        mismatches: list[
            tuple[
                SettingToKeywordBinding,
                tuple[tuple[_ParsedTargetUnit, tuple[ArtifactSpec, ...]], ...],
            ]
        ] = []
        for binding, candidate_occurrences in candidate_occurrences_by_binding.items():
            if binding.require_parameter_name() in retained_identity:
                continue
            target_occurrences_by_unit = tuple(
                (unit, occurrences[0])
                for unit in analyzed_units
                for occurrences in (
                    module_type.artifact_input_occurrences_for_binding(
                        (unit.module,),
                        binding=binding,
                        invocation_key=unit.invocation_key,
                        step_context=unit.context,
                    ),
                )
                if occurrences
            )
            target_ref_occurrences = tuple(
                tuple(
                    spec.ref().for_plan_type(ArtifactInputPlan) for spec in occurrence
                )
                for unit, occurrence in target_occurrences_by_unit
            )
            candidate_ref_occurrences = tuple(
                tuple(
                    spec.ref().for_plan_type(ArtifactInputPlan) for spec in occurrence
                )
                for occurrence in candidate_occurrences
            )
            if not module_type.artifact_input_ref_occurrences_equivalent(
                binding=binding,
                target=target_ref_occurrences,
                candidate=candidate_ref_occurrences,
            ):
                mismatches.append((binding, target_occurrences_by_unit))
        if not mismatches:
            break

        selected_by_position: dict[
            int,
            list[_SelectedInputBindingOccurrence],
        ] = {}
        newly_selected_bindings: set[SettingToKeywordBinding] = set()
        for binding, target_occurrences_by_unit in mismatches:
            parameter_name = binding.require_parameter_name()
            if not target_occurrences_by_unit:
                return None
            selected_units = tuple(unit for unit, _specs in target_occurrences_by_unit)
            retained_value = merged_identity_value(binding, selected_units)
            if retained_value is None:
                return None
            retained_identity[parameter_name] = retained_value
            newly_selected_bindings.add(binding)
            for unit, target_specs in target_occurrences_by_unit:
                selected_by_position.setdefault(unit.target_position, []).append(
                    _SelectedInputBindingOccurrence(
                        binding=binding,
                        refs=tuple(spec.ref() for spec in target_specs),
                    )
                )
        analyzed_units = tuple(
            replace(
                unit,
                selected_input_bindings=(
                    *(
                        selection
                        for selection in unit.selected_input_bindings
                        if selection.binding not in newly_selected_bindings
                    ),
                    *selected_by_position.get(unit.target_position, ()),
                ),
            )
            for unit in analyzed_units
        )

    for binding in module_type.declared_artifact_bindings(plan_type=ArtifactOutputPlan):
        parameter_name = binding.require_parameter_name()
        active_units = tuple(
            unit
            for unit in analyzed_units
            if binding
            in module_type.active_artifact_bindings(
                unit.module,
                invocation_key=unit.invocation_key,
            )
        )
        if all(parameter_name not in unit.identity_kwargs for unit in active_units):
            continue
        retained_value = merged_identity_value(binding, active_units)
        if retained_value is None:
            return None
        retained_identity[parameter_name] = retained_value

    return _PublicKwargProjection(
        kwargs={**base_kwargs, **retained_identity},
        units=analyzed_units,
    )


def _lower_module_batch(
    module_type: type[CellProfilerModule],
    units: tuple[_ParsedTargetUnit, ...],
    *,
    step_context: ArtifactDeclarationStepContext,
    first_module_num: int,
) -> _LoweredModuleBatch | None:
    """Lower one adjacent same-module run when exact contracts prove it safe."""

    if not units:
        raise ValueError("CellProfiler import requires at least one target unit.")
    step_index = step_context.require_step_index(
        "CellProfiler import lowering requires a step index."
    )
    source_bindings = step_context.source_bindings
    raw_callable = units[0].raw_callable
    input_source = InputSource.merge_sources(
        unit.processing_config.input_source for unit in units
    )
    processing_config = replace(units[0].processing_config, input_source=input_source)
    if any(
        unit.raw_callable is not raw_callable
        or replace(unit.processing_config, input_source=input_source)
        != processing_config
        for unit in units
    ):
        return None
    prior_output_producers: set[ArtifactProducer] = set()
    for unit in units:
        input_refs = frozenset(
            spec.ref().for_plan_type(ArtifactInputPlan)
            for spec in unit.contract.artifact_inputs
        )
        if any(
            producer in prior_output_producers
            and producer.spec.ref().for_plan_type(ArtifactInputPlan) in input_refs
            for producer in unit.context.available_artifact_producers
        ):
            return None
        prior_output_producers.update(unit.output_producers)
    public_step_source_bindings = _public_step_source_bindings(
        source_bindings,
        (spec for unit in units for spec in unit.contract.artifact_inputs),
        input_source,
    )
    unit_target_contracts = tuple(unit.contract for unit in units)
    target_contract: CallableContract | None
    try:
        target_contract = module_type.combine_callable_contracts(unit_target_contracts)
    except ValueError:
        if len(unit_target_contracts) == 1:
            raise
        target_contract = None
    source_group_keys = source_binding_group_keys_for_group_by(
        source_bindings,
        processing_config.group_by,
    )
    reconstruction_context = step_context.with_source_binding_scope(
        source_bindings=public_step_source_bindings.for_input_source(input_source),
        group_by=processing_config.group_by,
        input_source=input_source,
    )
    lineage_keys: tuple[tuple[str, ...], ...] = ((),) * len(units)
    if source_group_keys:
        (group_component,) = processing_config.group_by.grouping_axes()

        lineage_keys = tuple(
            source_bindings.component_group_keys_for_artifact_specs(
                group_component,
                unit.contract.group_scope_inputs,
                unit.context.available_artifacts,
            )
            for unit in units
        )
    covered_source_group_keys = tuple(
        group_key for unit_lineage in lineage_keys for group_key in unit_lineage
    )
    covers_full_source_domain = bool(source_group_keys) and Counter(
        covered_source_group_keys
    ) == Counter(source_group_keys)
    has_unscoped_single_invocation = len(units) == 1 and not lineage_keys[0]
    follows_previous_main_flow = (
        len(units) == 1 and processing_config.input_source.handle_lower_module_batch
    )
    public_pattern: FunctionPatternSyntax | None = None
    lowered_units = units
    target_units_by_default_position: list[_ParsedTargetUnit] = []
    target_units_by_group_key: dict[str, list[_ParsedTargetUnit]] = {}
    if target_contract is not None and (
        not source_group_keys
        or has_unscoped_single_invocation
        or covers_full_source_domain
        or follows_previous_main_flow
    ):
        plain_kwargs = _public_kwargs_for_target(
            module_type,
            units,
            candidate_group_keys=(),
            step_context=reconstruction_context,
        )
        if plain_kwargs is not None:
            lowered_units = plain_kwargs.units
            public_pattern = (
                raw_callable
                if not plain_kwargs.kwargs
                else (raw_callable, plain_kwargs.kwargs)
            )

    if public_pattern is None:

        def projected_leaf(
            unit: _ParsedTargetUnit,
            candidate_group_keys: tuple[str, ...],
        ) -> tuple[FunctionPatternSyntax, tuple[_ParsedTargetUnit, ...]] | None:
            projection = _public_kwargs_for_target(
                module_type,
                (unit,),
                candidate_group_keys=candidate_group_keys,
                step_context=reconstruction_context,
            )
            if projection is None:
                return None
            return (
                (
                    unit.raw_callable
                    if not projection.kwargs
                    else (unit.raw_callable, projection.kwargs)
                ),
                projection.units,
            )

        uses_default_chain = (
            not source_group_keys
            and all(not declared_lineage for declared_lineage in lineage_keys)
        ) or (
            bool(source_group_keys)
            and all(
                Counter(declared_lineage) == Counter(source_group_keys)
                for declared_lineage in lineage_keys
            )
        )
        preserves_input_main_flow = all(
            not unit.contract.canonical_return_output_specs for unit in units
        )

        analyzed_units: list[_ParsedTargetUnit] = []
        if uses_default_chain:
            if len(units) != 1 and not preserves_input_main_flow:
                return None
            default_chain: list[FunctionPatternSyntax] = []
            for unit in units:
                projected = projected_leaf(unit, ())
                if projected is None:
                    return None
                leaf, projected_units = projected
                default_chain.append(leaf)
                analyzed_units.extend(projected_units)
                target_units_by_default_position.append(unit)
            public_pattern = (
                default_chain[0] if len(default_chain) == 1 else default_chain
            )
        else:
            grouped_items: dict[str, list[FunctionPatternSyntax]] = {}
            for unit, declared_lineage in zip(units, lineage_keys, strict=True):
                if not declared_lineage or any(
                    group_key not in source_group_keys for group_key in declared_lineage
                ):
                    return None
                projected = projected_leaf(unit, declared_lineage)
                if projected is None:
                    return None
                leaf, projected_units = projected
                analyzed_units.extend(projected_units)
                for group_key in declared_lineage:
                    if group_key in grouped_items and not preserves_input_main_flow:
                        return None
                    grouped_items.setdefault(group_key, []).append(leaf)
                    target_units_by_group_key.setdefault(group_key, []).append(
                        unit
                    )
            public_pattern = {
                group_key: items[0] if len(items) == 1 else items
                for group_key, items in grouped_items.items()
            }
        lowered_units = tuple(analyzed_units)

    normalized_public_pattern = normalize_function_pattern(public_pattern)
    public_contract_plans: dict[
        tuple[int, FunctionInvocationKey],
        InvocationContractPlan,
    ] = {}

    def target_units_for_invocation(
        invocation_key: FunctionInvocationKey,
    ) -> tuple[_ParsedTargetUnit, ...]:
        if invocation_key.group_key == DEFAULT_GROUP_KEY:
            if target_units_by_default_position:
                if invocation_key.position >= len(target_units_by_default_position):
                    return ()
                return (target_units_by_default_position[invocation_key.position],)
            return units if target_contract is not None else ()
        grouped_units = target_units_by_group_key.get(
            invocation_key.group_key,
            (),
        )
        if invocation_key.position >= len(grouped_units):
            return ()
        return (grouped_units[invocation_key.position],)

    public_next_module_num = first_module_num
    group_contexts: list[ArtifactDeclarationStepContext] = []
    public_invocation_blocks = []
    for group in normalized_public_pattern.groups:
        group_context = reconstruction_context
        for invocation in group.items:
            invocation_target_units = target_units_for_invocation(invocation.key)
            if not invocation_target_units:
                return None
            invocation_target_contract = (
                invocation_target_units[0].contract
                if len(invocation_target_units) == 1 else target_contract
            )
            # Projection may omit a selector only in its original context.
            # Reuse the binding-owned occurrence relation after earlier calls
            # advance that context; retry smaller batches if selection changes.
            if len(units) > 1:
                projection = _public_kwargs_for_target(
                    module_type,
                    invocation_target_units,
                    candidate_group_keys=(
                        () if invocation.key.group_key == DEFAULT_GROUP_KEY
                        else (invocation.key.group_key,)
                    ),
                    step_context=group_context,
                )
                if projection is None or projection.kwargs != invocation.kwargs_dict:
                    return None
            invocation_blocks, consumed_names = (
                module_type.module_blocks_for_invocation(
                    invocation=invocation,
                    step_context=group_context,
                )
            )
            public_invocation_blocks.append(invocation_blocks)
            numbered_public_invocations, public_next_module_num = (
                CellProfilerModule.number_step_invocation_blocks(
                    tuple(public_invocation_blocks),
                    first_module_num=first_module_num,
                )
            )
            _public_contract, _consumed_names = (
                module_type.invocation_callable_contract(
                    invocation=invocation,
                    numbered_module_blocks=numbered_public_invocations[-1],
                    consumed_kwarg_names=consumed_names,
                    step_context=group_context,
                )
            )
            public_contract_plans[(step_index, invocation.key)] = (
                InvocationContractPlan(
                    contract=invocation_target_contract,
                    consumed_kwarg_names=_consumed_names,
                )
            )
            group_context = module_type.advance_artifact_context(
                group_context,
                contract=invocation_target_contract,
                invocation_key=invocation.key,
            )
        group_contexts.append(group_context)

    public_graph = extract_artifact_declarations(
        normalized_public_pattern,
        invocation_contract_provider=CellProfilerInvocationContractProvider(
            public_contract_plans
        ),
        step_context=reconstruction_context,
    )
    next_main_flow = ArtifactSpecCollection(
        ArtifactSpecCollection(
            spec
            for group_context in group_contexts
            for spec in group_context.main_flow_artifacts.specs
        ).unique(conflict_context="function-pattern group main flow")
    )
    accepted_context = replace(
        reconstruction_context,
        source_bindings=source_bindings,
    ).advance_artifact_graph(
        public_graph,
        main_flow_artifacts=next_main_flow,
    )
    return _LoweredModuleBatch(
        function_pattern=public_pattern,
        processing_config=processing_config,
        step_source_bindings=public_step_source_bindings,
        accepted_context=accepted_context,
        next_module_num=public_next_module_num,
        units=lowered_units,
    )
