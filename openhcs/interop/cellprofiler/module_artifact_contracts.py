"""CellProfiler artifact-contract declaration authority."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import replace

from arraypipe.artifacts.kinds import ArtifactType
from arraypipe.artifacts.payload_kinds import MeasurementsArtifactType
from arraypipe.artifacts.plans import ArtifactOutputPlan, ArtifactSpecRef
from arraypipe.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract, CallableProjection
from arraypipe.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext

from openhcs.interop.cellprofiler.module_artifact_reconstruction import (
    CellProfilerModuleArtifactReconstruction,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import setting_names
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.interop.cellprofiler_setting_normalization import (
    normalize_cellprofiler_setting_name,
)


class CellProfilerModuleArtifactContracts(CellProfilerModuleArtifactReconstruction):
    """Output synthesis, lineage relations, and callable-contract resolution."""

    @classmethod
    def _derived_identity_setting_records(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        block_position: int,
        existing_records: tuple[ModuleSetting, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleSetting, ...]:
        """Derive missing output identities from canonical output bindings."""

        module = cls._module_block_from_setting_records(existing_records)
        bindings = cls.artifact_bindings_for(
            module,
            invocation_key=invocation.key,
            plan_type=ArtifactOutputPlan,
        )
        derived: tuple[ModuleSetting, ...] = ()
        for artifact_type in dict.fromkeys(
            binding.require_artifact_type() for binding in bindings
        ):
            own = cls._derived_identity_setting_records_for_output_bindings(
                bindings=tuple(
                    binding
                    for binding in bindings
                    if binding.require_artifact_type() is artifact_type
                ),
                artifact_type=artifact_type,
                block_position=block_position,
                existing_records=(*existing_records, *derived),
                step_context=step_context,
            )
            derived = (*derived, *own)
        return derived

    @classmethod
    def _derived_identity_setting_records_for_output_bindings(
        cls,
        *,
        bindings: tuple[SettingToKeywordBinding, ...],
        artifact_type: type[ArtifactType],
        block_position: int,
        existing_records: tuple[ModuleSetting, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleSetting, ...]:
        """Derive defaults for one MRO owner's declared output settings."""

        existing_names = cls._normalized_record_setting_names(existing_records)
        return tuple(
            ModuleSetting(
                setting_names(binding.setting_name)[0],
                cls.canonical_output_artifact_name(
                    artifact_type=artifact_type,
                    output_position=output_position,
                    block_position=block_position,
                    step_context=step_context,
                ),
            )
            for output_position, binding in enumerate(bindings)
            if cls.derives_missing_output_identity(binding)
            if not any(
                normalize_cellprofiler_setting_name(name) in existing_names
                for name in setting_names(binding.setting_name)
            )
        )

    @classmethod
    def _module_block_from_setting_records(
        cls,
        records: tuple[ModuleSetting, ...],
    ) -> ModuleBlock:
        """Build the transient module value shared by declaration algorithms."""

        return ModuleBlock(
            name=cls.require_module_name(),
            module_num=0,
            enabled=True,
            setting_records=list(records),
        )

    @classmethod
    def canonical_output_artifact_name(
        cls,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
        block_position: int,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Return a deterministic default identity for one module output."""

        step_index = step_context.step_index
        if not isinstance(step_index, int):
            raise TypeError(
                f"{cls.__name__} requires an integer step index to derive output "
                "artifact identity."
            )
        suffix = artifact_type.value
        ordinal = output_position + block_position + 1
        return f"{cls.require_module_name()}_{step_index + 1}_{suffix}_{ordinal}"

    @classmethod
    def canonical_numbered_module_output_artifact_name(
        cls,
        module: ModuleBlock,
        *,
        artifact_type: type[ArtifactType],
        output_position: int,
    ) -> str:
        """Return the output identity owned by one exact numbered module block."""

        if module.module_num < 1:
            raise ValueError(
                f"{cls.__name__} requires a numbered module block to derive an "
                "occurrence-owned output artifact identity."
            )
        suffix = artifact_type.value
        return (
            f"{cls.require_module_name()}_{module.module_num}_{suffix}_"
            f"{output_position + 1}"
        )

    @classmethod
    def measurement_artifact_name(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> str:
        """Return a deterministic measurement identity for one public invocation."""

        del invocation_key
        if module.module_num < 1:
            raise ValueError(
                f"{cls.__name__} requires a numbered module block to derive its "
                "measurement artifact identity."
            )
        step_name = step_context.for_step_context_measurement_artifact_name(cls)
        return f"{step_name}_{module.module_num}_measurements"

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve declarations that depend on the complete input collection."""

        del (
            cls,
            module,
            invocation_key,
            step_context,
        )
        return artifact_inputs.specs

    @classmethod
    def finalize_artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        artifact_outputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve declarations that depend on the complete output collection."""

        del (
            cls,
            module,
            invocation_key,
            step_context,
            artifact_inputs,
        )
        return artifact_outputs.specs

    @classmethod
    def artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        """Construct output specs from active canonical artifact bindings."""

        bindings = cls.artifact_bindings_for(
            module,
            invocation_key=invocation_key,
            plan_type=ArtifactOutputPlan,
        )
        output_positions: dict[type[ArtifactType], int] = {}
        outputs: list[ArtifactSpec] = []
        for binding in bindings:
            artifact_type = binding.require_artifact_type()
            output_position = output_positions.get(artifact_type, 0)
            for name in cls.artifact_names_for_binding(module, binding):
                outputs.append(
                    cls.artifact_output_spec(
                        module,
                        binding=binding,
                        name=name,
                        invocation_key=invocation_key,
                        step_context=step_context,
                        artifact_inputs=artifact_inputs,
                        output_position=output_position,
                    )
                )
                output_position += 1
            output_positions[artifact_type] = output_position
        return tuple(outputs)

    @staticmethod
    def outputs_not_redeclared(
        inherited: tuple[ArtifactSpec, ...],
        owned_refs: Iterable[ArtifactSpecRef],
    ) -> tuple[ArtifactSpec, ...]:
        """Drop binding-derived outputs whose identity the module declares itself.

        A module that declares an output (with its own relations, or only when a
        setting enables it) owns that return slot; the copy the parent derives
        from the setting binding goes.
        """
        owned = frozenset(owned_refs)
        return tuple(spec for spec in inherited if spec.ref() not in owned)

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Return ordinary source-stack lineage for one declared output."""

        del module, binding, name, step_context, output_position
        primary_images = cls.primary_image_inputs(
            CallableProjection.from_callable(
                cls.require_callable(invocation_key.function_name)
            ).declared_contract(),
            artifact_inputs.specs,
        )
        contextual_inputs = tuple(
            spec
            for spec in artifact_inputs
            if spec.artifact_type.carries_source_image_context
        )
        lineage_inputs = ArtifactSpecCollection(
            primary_images
            or tuple(
                spec
                for spec in contextual_inputs
                if spec.artifact_type.participates_in_main_flow_output
            )
            or contextual_inputs
        )
        source = cls.single_artifact_lineage_input(lineage_inputs)
        return (
            ()
            if source is None
            else (SourceStackLineageSourceRelation(source=source.ref()),)
        )

    @classmethod
    def artifact_output_spec(
        cls,
        module: ModuleBlock,
        *,
        binding: SettingToKeywordBinding,
        name: str,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ) -> ArtifactSpec:
        """Build one output spec from its exact setting binding."""

        return ArtifactSpec.output(
            name,
            binding.require_artifact_type(),
            relations=cls.artifact_output_relations(
                module,
                binding=binding,
                name=name,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                output_position=output_position,
            ),
        )

    @classmethod
    def measurement_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpecRelation, ...]:
        """Terminate cooperative measurement-output relation declaration."""

        del cls, module, invocation_key, step_context, artifact_inputs
        return ()

    @classmethod
    def single_artifact_lineage_input(
        cls,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec | None:
        """Return the sole declared lineage input when it is unambiguous."""

        del cls
        refs = artifact_inputs.ref_set()
        if len(refs) != 1:
            return None
        return artifact_inputs.by_ref(next(iter(refs)))

    @classmethod
    def measurement_output_artifact(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> ArtifactSpec:
        """Declare the standard CellProfiler measurement output artifact."""
        return ArtifactSpec.output(
            cls.measurement_artifact_name(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            ),
            MeasurementsArtifactType,
            measurement_feature_owner=cls,
            relations=cls.measurement_output_relations(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            ),
        )

    @classmethod
    def callable_contract(
        cls,
        *,
        module: ModuleBlock,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> CallableContract:
        """Resolve dynamic artifact names onto the canonical callable contract."""
        step_context = cls._artifact_context_for_group(
            step_context,
            group_key=invocation_key.group_key,
        )
        func = cls.require_callable(invocation_key.function_name)
        callable_contract = CallableProjection.from_callable(func).declared_contract()
        inputs = cls.artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        inputs = cls.finalize_artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=ArtifactSpecCollection(inputs),
        )
        remaining_inputs = list(inputs)
        primary_image_inputs = cls.primary_image_inputs(callable_contract, inputs)
        for primary_image_input in primary_image_inputs:
            remaining_inputs.remove(primary_image_input)
        artifact_inputs = ArtifactSpecCollection(
            (*primary_image_inputs, *remaining_inputs)
        )
        outputs = cls.artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        outputs = cls.finalize_artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            artifact_outputs=ArtifactSpecCollection(outputs),
        )
        artifact_outputs = ArtifactSpecCollection(outputs)
        artifact_outputs.unique(conflict_context="module artifact output")
        resolved = replace(
            callable_contract,
            artifact_inputs=artifact_inputs,
            artifact_outputs=artifact_outputs,
            repeated_return_slots=cls.repeated_return_slots(artifact_inputs),
        )
        resolved.validate_artifact_relation_refs(owner_name=cls.__name__)
        return resolved
