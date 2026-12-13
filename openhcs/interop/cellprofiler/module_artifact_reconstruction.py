"""CellProfiler missing artifact-input reconstruction mixin."""

from __future__ import annotations

from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext

from openhcs.interop.cellprofiler.module_artifact_bindings import (
    CellProfilerModuleArtifactBindings,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)


class CellProfilerModuleArtifactReconstruction(CellProfilerModuleArtifactBindings):
    """Reconstruct missing input setting rows from scoped artifact flow."""

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks: tuple[ModuleBlock, ...],
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Apply module-owned transformations after generic reconstruction."""

        del cls, invocation, step_context
        return blocks

    @classmethod
    def _artifact_input_record_groups(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Reconstruct missing input identities from the scoped artifact context."""

        bindings = cls.artifact_input_bindings_for_reconstruction(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        groups: tuple[tuple[ModuleSetting, ...], ...] = ((),)
        for domain_key in dict.fromkeys(
            binding.artifact_input_domain_key() for binding in bindings
        ):
            groups = cls._combine_artifact_input_record_groups(
                groups,
                cls._artifact_input_record_groups_for_bindings(
                    module=module,
                    invocation_key=invocation_key,
                    bindings=tuple(
                        binding
                        for binding in bindings
                        if binding.artifact_input_domain_key() == domain_key
                    ),
                    step_context=step_context,
                ),
            )
        return groups

    @classmethod
    def artifact_input_bindings_for_reconstruction(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return active input bindings before generic ordered assignment."""

        del step_context
        return cls.artifact_bindings_for(
            module,
            invocation_key=invocation_key,
            plan_type=ArtifactInputPlan,
        )

    @classmethod
    def _artifact_input_record_groups_for_bindings(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        bindings: tuple[SettingToKeywordBinding, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Derive one artifact kind's missing setting rows from current flow."""

        existing_names = cls._normalized_record_setting_names(module.iter_settings())
        missing_bindings: list[SettingToKeywordBinding] = []
        for binding in bindings:
            if any(
                normalize_cellprofiler_setting_name(name) in existing_names
                for name in setting_names(binding.setting_name)
            ):
                continue
            missing_bindings.append(binding)
        if not missing_bindings:
            return ((),)

        def unassigned_specs(
            binding: SettingToKeywordBinding,
            specs: tuple[ArtifactSpec, ...],
        ) -> tuple[ArtifactSpec, ...]:
            remaining = list(specs)
            consumed_names = (
                name
                for existing_binding in bindings
                if existing_binding not in missing_bindings
                if existing_binding.runtime_parameter_name
                == binding.runtime_parameter_name
                for name in cls.artifact_names_for_binding(module, existing_binding)
            )
            for consumed_name in consumed_names:
                matching_position = next(
                    (
                        position
                        for position, spec in enumerate(remaining)
                        if spec.name == consumed_name
                    ),
                    None,
                )
                if matching_position is not None:
                    remaining.pop(matching_position)
            return tuple(remaining)

        candidate_specs = tuple(
            unassigned_specs(
                binding,
                cls._available_artifact_input_specs(
                    binding=binding,
                    invocation_key=invocation_key,
                    step_context=step_context,
                ),
            )
            for binding in missing_bindings
        )
        if len(missing_bindings) == 1 and missing_bindings[0].repeated:
            return (
                tuple(
                    ModuleSetting(
                        setting_names(missing_bindings[0].setting_name)[0],
                        spec.name,
                    )
                    for spec in candidate_specs[0]
                ),
            )
        if len(missing_bindings) == 1:
            if not candidate_specs[0]:
                return ()
            return tuple(
                (
                    ModuleSetting(
                        setting_names(missing_bindings[0].setting_name)[0],
                        spec.name,
                    ),
                )
                for spec in candidate_specs[0]
            )
        candidate_refs = tuple(
            tuple(spec.ref().for_plan_type(ArtifactInputPlan) for spec in specs)
            for specs in candidate_specs
        )
        if all(refs == candidate_refs[0] for refs in candidate_refs[1:]):
            specs = candidate_specs[0]
            repeated_positions = tuple(
                position
                for position, binding in enumerate(missing_bindings)
                if binding.repeated
            )
            if len(repeated_positions) > 1 or (
                repeated_positions
                and repeated_positions[0] != len(missing_bindings) - 1
            ):
                return ()
            scalar_count = len(missing_bindings) - len(repeated_positions)
            if len(specs) < scalar_count:
                return ()
            records: list[ModuleSetting] = []
            candidate_position = 0
            for binding in missing_bindings:
                assigned_specs = (
                    specs[candidate_position:]
                    if binding.repeated
                    else specs[candidate_position : candidate_position + 1]
                )
                records.extend(
                    ModuleSetting(setting_names(binding.setting_name)[0], spec.name)
                    for spec in assigned_specs
                )
                candidate_position += len(assigned_specs)
            return (tuple(records),)
        if any(not specs for specs in candidate_specs):
            return ()
        candidates_by_lineage: list[dict[ArtifactSpecRef, ArtifactSpec]] = []
        for specs in candidate_specs:
            by_lineage: dict[ArtifactSpecRef, ArtifactSpec] = {}
            for spec in specs:
                lineage = spec.source_stack_scope_identity()
                if lineage in by_lineage:
                    return ()
                by_lineage[lineage] = spec
            candidates_by_lineage.append(by_lineage)
        lineage_order = tuple(candidates_by_lineage[0])
        if any(
            tuple(candidates) != lineage_order for candidates in candidates_by_lineage
        ):
            return ()
        return tuple(
            tuple(
                ModuleSetting(
                    setting_names(binding.setting_name)[0],
                    candidates[lineage].name,
                )
                for binding, candidates in zip(
                    missing_bindings,
                    candidates_by_lineage,
                    strict=True,
                )
            )
            for lineage in lineage_order
        )

    @staticmethod
    def _combine_artifact_input_record_groups(
        earlier: tuple[tuple[ModuleSetting, ...], ...],
        later: tuple[tuple[ModuleSetting, ...], ...],
    ) -> tuple[tuple[ModuleSetting, ...], ...]:
        """Compose independent input-row alternatives in declaration order."""

        return tuple((*left, *right) for left in earlier for right in later)

    @classmethod
    def derives_missing_output_identity(
        cls,
        binding: SettingToKeywordBinding,
    ) -> bool:
        """Return whether reconstruction should synthesize this output setting."""

        del cls, binding
        return True
