"""CellProfiler artifact-binding resolution and scoped flow-context base."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import replace

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.plans import (
    ArtifactInputPlan,
    ArtifactOutputPlan,
    ArtifactSpecRef,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import (
    DEFAULT_GROUP_KEY,
    FunctionInvocationKey,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.pipeline.artifact_declarations import ArtifactProducer
from arraypipe.pipeline.artifact_planning import (
    ArtifactGraph,
    artifact_producers_for_outputs,
)

from openhcs.interop.cellprofiler.module_settings import CellProfilerModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    setting_names,
    setting_values,
    split_symbol_names,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)


class UniqueReturnSlots:
    """A module whose callable fills each declared output from one return slot."""

    @classmethod
    def repeated_return_slots(
        cls,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[int, ...]:
        """Return slots that refill an output an earlier slot declares (none)."""
        del cls, artifact_inputs
        return ()


class CellProfilerModuleArtifactBindings(UniqueReturnSlots, CellProfilerModuleSettings):
    """Setting-to-artifact binding resolution and flow-context advancement."""

    @classmethod
    def artifact_bindings_for(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey | None = None,
        plan_type: type[ArtifactInputPlan] | type[ArtifactOutputPlan] | None = None,
        artifact_type: type[ArtifactType] | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return active artifact bindings from the canonical setting declarations."""

        bindings = cls.active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        return tuple(
            binding
            for binding in bindings
            if plan_type is None or binding.require_artifact_plan_type() is plan_type
            if artifact_type is None or binding.require_artifact_type() is artifact_type
        )

    @classmethod
    def declared_artifact_bindings(
        cls,
        *,
        plan_type: type[ArtifactInputPlan] | type[ArtifactOutputPlan] | None = None,
        artifact_type: type[ArtifactType] | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return the class-declared artifact bindings before value selection."""

        return tuple(
            artifact_binding
            for binding in cls.declared_setting_bindings()
            for artifact_binding in binding.as_artifact_binding_tuple()
            if plan_type is None
            or artifact_binding.require_artifact_plan_type() is plan_type
            if artifact_type is None
            or artifact_binding.require_artifact_type() is artifact_type
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return artifact bindings active for one exact module invocation."""

        del module, invocation_key
        return cls.declared_artifact_bindings()

    @classmethod
    def artifact_names_for_binding(
        cls,
        module: ModuleBlock,
        binding: SettingToKeywordBinding,
    ) -> tuple[str, ...]:
        """Return artifact identities selected by one exact binding."""

        return tuple(
            name
            for value in setting_values(module, binding.setting_name)
            for name in split_symbol_names(value)
        )

    @classmethod
    def main_flow_output_specs(
        cls,
        main_flow_candidates: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Publish every eligible image output through canonical main flow."""

        del cls
        return tuple(
            ArtifactSpecCollection(main_flow_candidates).of_artifact_type(
                ImageArtifactType
            )
        )

    @classmethod
    def advance_artifact_context(
        cls,
        step_context: ArtifactDeclarationStepContext,
        *,
        contract: CallableContract,
        invocation_key: FunctionInvocationKey,
    ) -> ArtifactDeclarationStepContext:
        """Advance declaration state using this module's main-flow semantics."""

        main_flow_artifacts = step_context.main_flow_artifacts
        published_main_flow_outputs = cls.main_flow_output_specs(
            tuple(
                spec
                for spec in contract.artifact_outputs
                if spec.participates_in_main_flow
            )
        )
        if published_main_flow_outputs:
            main_flow_artifacts = ArtifactSpecCollection(
                spec.for_plan_type(ArtifactInputPlan)
                for spec in published_main_flow_outputs
            )
        if invocation_key.group_key != DEFAULT_GROUP_KEY:
            producer_groups: tuple[str | None, ...] = (invocation_key.group_key,)
        elif (
            step_context.source_bindings.binding_declarations
            and step_context.group_by.grouping_axes()
        ):
            (grouped_component,) = step_context.group_by.grouping_axes()
            scoped_outputs = tuple(
                spec for spec in contract.artifact_outputs if spec.group_scope_sources()
            )
            producer_groups = (
                step_context.source_bindings.component_group_keys_for_artifact_specs(
                    grouped_component,
                    scoped_outputs or contract.artifact_inputs,
                    step_context.available_artifacts,
                )
                or (None,)
            )
        else:
            producer_groups = (None,)
        return step_context.advance_artifact_graph(
            ArtifactGraph(
                producers=artifact_producers_for_outputs(
                    contract.artifact_outputs,
                    groups=producer_groups,
                    invocation_keys=(invocation_key,),
                )
            ),
            main_flow_artifacts=main_flow_artifacts,
        )

    @classmethod
    def _artifact_context_for_group(
        cls,
        step_context: ArtifactDeclarationStepContext,
        *,
        group_key: str,
    ) -> ArtifactDeclarationStepContext:
        """Return the exact artifact scope represented by one invocation group."""

        del cls
        source_bindings = step_context.source_bindings
        main_flow_artifacts = step_context.main_flow_artifacts
        if group_key != DEFAULT_GROUP_KEY and source_bindings.binding_declarations:
            (grouped_component,) = step_context.group_by.grouping_axes()
            scoped_bindings = tuple(
                binding
                for binding in source_bindings.binding_declarations
                if binding.is_compatible_with_component_group(
                    grouped_component,
                    group_key,
                )
            )
            if source_bindings.primary_plane_bindings and not any(
                binding in source_bindings.primary_plane_bindings
                for binding in scoped_bindings
            ):
                raise ValueError(
                    f"No source binding declares {grouped_component.name} "
                    f"group {group_key!r}."
                )
            source_bindings = replace(
                source_bindings,
                bindings=scoped_bindings,
            )
        if group_key != DEFAULT_GROUP_KEY:
            excluded_producer_refs = frozenset(
                producer.spec.ref().for_plan_type(ArtifactInputPlan)
                for producer in step_context.available_artifact_producers
                if None not in producer.groups and group_key not in producer.groups
            )
            main_flow_artifacts = ArtifactSpecCollection(
                spec
                for spec in main_flow_artifacts.specs
                if spec.ref() not in excluded_producer_refs
            )
        scoped_context = replace(
            step_context,
            source_bindings=source_bindings,
            main_flow_artifacts=main_flow_artifacts,
        )
        if not source_bindings.binding_declarations:
            return scoped_context
        return scoped_context.with_source_declarations(
            binding.input_spec() for binding in source_bindings.primary_plane_bindings
        )

    @classmethod
    def _available_artifact_input_specs(
        cls,
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Return exact scoped input specs in their declared flow order."""

        artifact_type = binding.require_artifact_type()
        main_flow_specs = step_context.main_flow_artifacts.of_artifact_type(
            artifact_type
        )
        producer_specs = tuple(
            producer.spec
            for producer in step_context.available_artifact_producers
            if producer.spec.artifact_type is artifact_type
            if invocation_key.group_key == DEFAULT_GROUP_KEY
            or None in producer.groups
            or invocation_key.group_key in producer.groups
        )
        return binding.for_binding_available_artifact_input_specs(
            producer_specs,
            main_flow_specs,
            step_context,
            artifact_type,
        )

    @classmethod
    def _available_artifact_producers_for_input(
        cls,
        spec: ArtifactSpec,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactProducer, ...]:
        """Return producers owning this exact artifact identity."""

        del cls
        input_ref = spec.ref().for_plan_type(ArtifactInputPlan)
        return tuple(
            producer
            for producer in step_context.available_artifact_producers
            if producer.spec.ref().for_plan_type(ArtifactInputPlan) == input_ref
        )

    @staticmethod
    def _normalized_record_setting_names(
        records: Iterable[ModuleSetting],
    ) -> frozenset[str]:
        return frozenset(
            normalize_cellprofiler_setting_name(record.name) for record in records
        )

    @classmethod
    def artifact_inputs_from_bindings(
        cls,
        module: ModuleBlock,
        bindings: tuple[SettingToKeywordBinding, ...],
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve exact input bindings through the scoped artifact context."""

        inputs: list[ArtifactSpec] = []
        for binding in bindings:
            inputs.extend(
                cls.artifact_inputs_for_binding(
                    module,
                    binding=binding,
                    invocation_key=invocation_key,
                    step_context=step_context,
                )
            )
        return tuple(inputs)

    @classmethod
    def artifact_inputs_for_binding(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve one active binding through its nominal declaration owner."""

        declared_names = cls.artifact_names_for_binding(module, binding)
        if binding.repeated:
            names = declared_names
        elif not declared_names:
            names = ()
        else:
            name = declared_names[0]
            if any(declared_name != name for declared_name in declared_names[1:]):
                raise ValueError(
                    f"Module {module.name} declares one artifact role for "
                    f"{setting_names(binding.setting_name)[0]!r}, but its setting "
                    f"rows select conflicting artifacts {declared_names!r}."
                )
            names = (name,)
        return binding.for_binding_artifact_inputs_for_binding(
            names,
            step_context,
            cls,
            module,
            invocation_key,
        )

    @classmethod
    def artifact_input_occurrences_for_binding(
        cls,
        modules: Iterable[ModuleBlock],
        *,
        binding: SettingToKeywordBinding,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ArtifactSpec, ...], ...]:
        """Resolve one binding without erasing reconstructed block occurrences."""

        return tuple(
            cls.artifact_inputs_for_binding(
                module,
                binding=binding,
                invocation_key=invocation_key,
                step_context=step_context,
            )
            for module in modules
            if binding
            in cls.active_artifact_bindings(
                module,
                invocation_key=invocation_key,
            )
        )

    @classmethod
    def artifact_input_ref_occurrences_equivalent(
        cls,
        *,
        binding: SettingToKeywordBinding,
        target: tuple[tuple[ArtifactSpecRef, ...], ...],
        candidate: tuple[tuple[ArtifactSpecRef, ...], ...],
    ) -> bool:
        """Compare exact binding occurrences using declaration-owned cardinality."""

        del cls
        if binding.preserves_artifact_input_occurrence_partitions():
            return target == candidate
        unmatched_candidates = list(candidate)
        for target_occurrence in target:
            try:
                matching_position = unmatched_candidates.index(target_occurrence)
            except ValueError:
                return False
            unmatched_candidates.pop(matching_position)
        return not unmatched_candidates

    @classmethod
    def bind_artifact_input(
        cls,
        binding: SettingToKeywordBinding,
        spec: ArtifactSpec,
    ) -> ArtifactSpec:
        """Bind one resolved artifact occurrence to its exact runtime target."""

        del cls
        return replace(
            spec.for_plan_type(ArtifactInputPlan),
            parameter_name=binding.runtime_parameter_name,
        )

    @classmethod
    def require_available_artifact_input(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> ArtifactSpec:
        """Return one exact context-owned input artifact or fail."""

        artifact_type = binding.require_artifact_type()
        input_ref = ArtifactSpec.input(name, artifact_type).ref()
        source_binding = step_context.source_bindings.binding_for_artifact_ref(
            input_ref
        )
        main_flow_spec = step_context.main_flow_artifacts.by_name_and_artifact_type(
            name,
            artifact_type,
        )
        producer_specs = tuple(
            producer.spec.for_plan_type(ArtifactInputPlan)
            for producer in cls._available_artifact_producers_for_input(
                ArtifactSpec.input(name, artifact_type),
                step_context=step_context,
            )
        )
        candidates = ArtifactSpecCollection(
            (
                *((source_binding.input_spec(),) if source_binding is not None else ()),
                *((main_flow_spec,) if main_flow_spec is not None else ()),
                *producer_specs,
            )
        ).unique(conflict_context="available artifact input")
        if len(candidates) == 1:
            return cls.bind_artifact_input(binding, candidates[0])
        if len(candidates) > 1:
            raise ValueError(
                f"Module {module.name} has conflicting context declarations for "
                f"{artifact_type.value} artifact {name!r}: {candidates!r}."
            )

        matching_available_spec = (
            step_context.available_artifacts.by_name_and_artifact_type(
                name,
                artifact_type,
            )
        )
        if matching_available_spec is not None:
            producers = cls._available_artifact_producers_for_input(
                ArtifactSpec.input(name, artifact_type),
                step_context=step_context,
            )
            raise ValueError(
                f"Module {module.name} references available "
                f"{artifact_type.value} artifact {name!r}, but no exact "
                "source binding, scoped main-flow declaration, or ArtifactProducer "
                f"owns it; candidates={producers!r}."
            )

        conflicting_types = tuple(
            dict.fromkeys(
                spec.artifact_type.value
                for spec in (
                    *step_context.available_artifacts.specs,
                    *step_context.main_flow_artifacts.specs,
                )
                if spec.name == name
            )
        )
        if conflicting_types:
            raise ValueError(
                f"Module {module.name} references {name!r} as "
                f"{artifact_type.value}, but current artifacts "
                f"declare types {conflicting_types!r}."
            )
        raise ValueError(
            f"Module {module.name} references unknown "
            f"{artifact_type.value} artifact {name!r}."
        )

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Construct input specs from active canonical artifact bindings."""

        return cls.artifact_inputs_from_bindings(
            module,
            cls.artifact_bindings_for(
                module,
                invocation_key=invocation_key,
                plan_type=ArtifactInputPlan,
            ),
            invocation_key=invocation_key,
            step_context=step_context,
        )
