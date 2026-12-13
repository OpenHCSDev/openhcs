"""Invocation contract, processing config, and measurement dispatch mixin for CellProfilerModule."""

from __future__ import annotations

from abc import abstractmethod
from collections.abc import Callable, Iterable
from dataclasses import replace
import inspect
from typing import Any, ClassVar

from arraypipe.artifacts.plans import ArtifactSpecRef
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.axes.axis_declarations import (
    Axis,
    AxisFamily,
    AxisRole,
    GroupingDeclaration,
    Ungrouped,
)
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import NormalizedFunctionItem
from arraypipe.callable.invocation_artifacts import (
    ArtifactDeclarationStepContext,
    ArtifactInputPlan,
)
from arraypipe.config.input_source import (
    InputSource,
    ReadPipelineStart,
    ReadPreviousStep,
)
from arraypipe.config.pipeline_config import ProcessingConfig
from arraypipe.measurements.measurement_declarations import ObjectLocationFeatureMarker
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.payload.runtime_identifier import normalize_runtime_identifier

from openhcs.interop.cellprofiler.module_artifact_contracts import (
    CellProfilerModuleArtifactContracts,
)
from openhcs.interop.cellprofiler.module_callable_abi import (
    CellProfilerModuleCallableABI,
)
from openhcs.interop.cellprofiler.module_measurement_features import (
    CellProfilerMeasurementFeatureOwner,
)
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    TableMeasurementRecordRowsMixin,
)


class CellProfilerModuleInvocationMixin(
    CellProfilerModuleCallableABI,
    CellProfilerModuleArtifactContracts,
    TableMeasurementRecordRowsMixin,
    CellProfilerMeasurementFeatureOwner,
):
    """Invocation block reconstruction, contract combination, and processing config."""

    group_by_role: ClassVar[type[AxisRole] | None] = None

    @classmethod
    @abstractmethod
    def require_callable(
        cls, function_name: str | None = None
    ) -> Callable[..., Any]:
        """Return the canonical registered backend callable."""

    @classmethod
    @abstractmethod
    def require_callable_contract_owner(
        cls, callable_contract: CallableContract
    ) -> type[CellProfilerModuleInvocationMixin]:
        """Return the concrete module class owning ``callable_contract``."""

    @classmethod
    def invocation_module_blocks(
        cls, module: ModuleBlock
    ) -> tuple[ModuleBlock, ...]:
        """Return module-owned public invocation blocks for one parsed module."""
        return (module,)

    @classmethod
    def module_blocks_for_invocation(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[tuple[ModuleBlock, ...], tuple[str, ...]]:
        """Enumerate exact transient setting blocks for one public invocation.

        An empty block tuple means the scoped artifact context cannot satisfy the
        invocation with the authored identities. Import lowering uses that exact
        result to retain an identity; final compilation rejects it.
        """

        reconstruction_context = cls._artifact_context_for_group(
            step_context,
            group_key=invocation.key.group_key,
        )

        raw_callable = cls.require_callable(invocation.contract.function_name)
        invocation_callable = invocation.contract.resolve_canonical_raw_callable()
        if invocation_callable is not raw_callable:
            raise ValueError(
                f"CellProfiler invocation {invocation.key!r} does not reference "
                f"the canonical {cls.__name__} callable object."
            )
        signature = inspect.signature(raw_callable)
        explicit_kwargs = invocation.kwargs_dict
        declared_bindings = cls.declared_setting_bindings()
        records_by_position: list[tuple[ModuleSetting, ...]] = [
            () for _binding in declared_bindings
        ]
        consumed_identity_kwargs: list[str] = []

        for position, binding in enumerate(declared_bindings):
            resolved_records, consumed_name = binding.resolve_invocation_records(
                explicit_kwargs=explicit_kwargs,
                signature_parameters=signature.parameters,
                module_name=cls.require_module_name(),
            )
            if resolved_records:
                records_by_position[position] = resolved_records
            if consumed_name is not None:
                consumed_identity_kwargs.append(consumed_name)

        records = [
            record
            for position_records in records_by_position
            for record in position_records
        ]

        blocks: list[ModuleBlock] = []
        provisional_module = cls._module_block_from_setting_records(tuple(records))
        input_record_groups = cls._artifact_input_record_groups(
            module=provisional_module,
            invocation_key=invocation.key,
            step_context=reconstruction_context,
        )
        for block_position, input_records in enumerate(input_record_groups):
            block_records = (*records, *input_records)
            block_records = (
                *block_records,
                *cls._derived_identity_setting_records(
                    invocation=invocation,
                    block_position=block_position,
                    existing_records=block_records,
                    step_context=reconstruction_context,
                ),
            )
            blocks.append(cls._module_block_from_setting_records(block_records))
        consumed_identity_names = frozenset(consumed_identity_kwargs)
        finalized_blocks = cls.finalize_module_blocks_for_invocation(
            tuple(blocks),
            invocation=invocation,
            step_context=step_context,
        )
        return finalized_blocks, tuple(
            name for name in explicit_kwargs if name in consumed_identity_names
        )

    @classmethod
    def combine_callable_contracts(
        cls,
        contracts: Iterable[CallableContract],
    ) -> CallableContract:
        """Combine dynamic declarations for one canonical callable by occurrence."""

        contract_values = tuple(contracts)
        if not contract_values:
            raise ValueError(
                f"{cls.__name__}.combine_callable_contracts requires contracts."
            )
        first = contract_values[0]
        canonical_callable = cls.require_callable(first.function_name)
        expected_declaration = replace(
            first.declaration,
            artifact_inputs=ArtifactSpecCollection(()),
            artifact_outputs=ArtifactSpecCollection(()),
        )
        for contract in contract_values:
            if contract.resolve_canonical_raw_callable() is not canonical_callable:
                raise ValueError(
                    f"{cls.__name__} can only combine contracts for its canonical "
                    f"callable {canonical_callable.__name__!r}."
                )
            if (
                replace(
                    contract.declaration,
                    artifact_inputs=ArtifactSpecCollection(()),
                    artifact_outputs=ArtifactSpecCollection(()),
                )
                != expected_declaration
            ):
                raise ValueError(
                    f"{cls.__name__} dynamic callable contracts disagree outside "
                    "artifact declarations."
                )

        def combined_occurrences(
            collections: Iterable[ArtifactSpecCollection],
        ) -> ArtifactSpecCollection:
            combined: list[ArtifactSpec] = []
            for collection in collections:
                occurrence_counts: dict[ArtifactSpecRef, int] = {}
                for spec in collection:
                    ref = spec.ref()
                    occurrence_index = occurrence_counts.get(ref, 0)
                    occurrence_counts[ref] = occurrence_index + 1
                    matching_indices = tuple(
                        index
                        for index, declared in enumerate(combined)
                        if declared.ref() == ref
                    )
                    if occurrence_index == len(matching_indices):
                        combined.append(spec)
                        continue
                    declared = combined[matching_indices[occurrence_index]]
                    if (
                        declared != spec
                        or declared.parameter_name != spec.parameter_name
                    ):
                        raise ValueError(
                            f"{cls.__name__} has conflicting dynamic artifact "
                            f"declarations for occurrence {occurrence_index + 1} of "
                            f"{ref!r}: {declared!r} and {spec!r}."
                        )
            return ArtifactSpecCollection(tuple(combined))

        return replace(
            first,
            artifact_inputs=combined_occurrences(
                contract.artifact_inputs for contract in contract_values
            ),
            artifact_outputs=combined_occurrences(
                contract.artifact_outputs for contract in contract_values
            ),
        )

    @classmethod
    def invocation_callable_contract(
        cls,
        *,
        invocation: NormalizedFunctionItem,
        numbered_module_blocks: tuple[ModuleBlock, ...],
        consumed_kwarg_names: tuple[str, ...],
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[CallableContract, tuple[str, ...]]:
        """Resolve one invocation's exact canonically numbered blocks."""

        contracts: list[CallableContract] = []
        blocks = tuple(numbered_module_blocks)
        if not blocks or any(block.module_num < 1 for block in blocks):
            raise ValueError(
                "CellProfiler invocation contract construction requires a "
                "non-empty tuple of canonically numbered ModuleBlock values."
            )
        consumed_names = frozenset(consumed_kwarg_names)
        if len(consumed_names) != len(consumed_kwarg_names):
            raise ValueError(
                "CellProfiler invocation consumed kwarg names cannot contain "
                "duplicates."
            )
        raw_func = cls.require_callable(invocation.key.function_name)
        for block in blocks:
            contract = cls.callable_contract(
                module=block,
                invocation_key=invocation.key,
                step_context=step_context,
            )
            cls.validate_callable_artifact_abi(raw_func, contract)
            contracts.append(contract)
        if not contracts:
            raise ValueError(
                f"CellProfiler contract compilation produced no contracts for step "
                f"{step_context.step_index!r} ({step_context.step_name!r}), "
                f"invocation {invocation.key!r}, module {cls.__name__}."
            )
        combined = cls.combine_callable_contracts(contracts)
        resolved = replace(
            invocation.contract,
            artifact_inputs=combined.artifact_inputs,
            artifact_outputs=combined.artifact_outputs,
            repeated_return_slots=combined.repeated_return_slots,
        )
        return resolved, tuple(
            name for name in invocation.kwargs_dict if name in consumed_names
        )

    @classmethod
    def input_source_for_contract(
        cls,
        callable_contract: CallableContract,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> type[InputSource]:
        """Resolve the main-flow anchor independently of auxiliary source inputs."""
        produced_refs = frozenset(
            producer.spec.ref().for_plan_type(ArtifactInputPlan)
            for producer in step_context.available_artifact_producers
        )
        if any(
            step_context.main_flow_artifacts.by_ref(spec.ref()) is not None
            and spec.ref() in produced_refs
            for spec in callable_contract.artifact_inputs
        ):
            return ReadPreviousStep
        if any(
            step_context.source_bindings.binding_for_artifact_ref(spec.ref())
            is not None
            for spec in callable_contract.artifact_inputs
        ):
            return ReadPipelineStart
        return ReadPreviousStep

    @classmethod
    def processing_config(
        cls,
        *,
        callable_contract: CallableContract,
        inherited: ProcessingConfig,
        step_context: ArtifactDeclarationStepContext | None = None,
    ) -> ProcessingConfig:
        """Translate one module invocation into ordinary processing semantics."""
        if not isinstance(callable_contract, CallableContract):
            raise TypeError(
                "CellProfilerModule.processing_config requires CallableContract, got "
                f"{type(callable_contract).__name__}."
            )
        if not isinstance(inherited, ProcessingConfig):
            raise TypeError(
                "CellProfilerModule.processing_config requires ProcessingConfig, got "
                f"{type(inherited).__name__}."
            )
        if callable_contract.execution_scope.spans_dataset:
            variable_components: tuple[type[Axis], ...] = ()
            group_by: type[GroupingDeclaration] | None = Ungrouped
            input_source: type[InputSource] = ReadPreviousStep
        else:
            family = AxisFamily.active()
            required_axes = tuple(
                dict.fromkeys(
                    axis
                    for role in callable_contract.required_axis_roles
                    for axis in family.with_role(role)
                )
            )
            variable_components = required_axes or tuple(inherited.variable_components)
            group_by = (
                family.one(cls.group_by_role)
                if cls.group_by_role is not None
                else inherited.group_by
            )
            input_source = inherited.input_source
            grouping_axes = () if group_by is None else group_by.grouping_axes()
            if grouping_axes and step_context is not None:
                (grouping_component,) = grouping_axes
                source_anchor_group_keys = step_context.source_bindings.component_group_keys_for_artifact_specs(
                    grouping_component,
                    cls.processing_group_scope_inputs(callable_contract),
                    step_context.available_artifacts,
                )
                if len(source_anchor_group_keys) > 1:
                    group_by = Ungrouped
        return replace(
            inherited,
            variable_components=list(variable_components),
            group_by=group_by,
            input_source=input_source,
        )

    @classmethod
    def processing_group_scope_inputs(
        cls,
        callable_contract: CallableContract,
    ) -> tuple[ArtifactSpec, ...]:
        """Keep the complete unbound payload domain available for an invocation."""
        return tuple(
            spec
            for spec in callable_contract.artifact_inputs
            if not spec.has_bound_parameter()
        )

    @classmethod
    def answer_emits_function_step(
        cls,
        executable_modules: list[tuple[type[Any], ModuleBlock]],
        module: ModuleBlock,
    ) -> None:
        """Answer emits_function_step branch on openhcs.interop.cellprofiler.module_declarations.CellProfilerModule."""
        executable_modules.extend(
            ((cls, block) for block in cls.invocation_module_blocks(module))
        )

    @classmethod
    def handle_feature_has_location_semantics(cls, feature_name: str) -> bool:
        parts = tuple(
            (
                part
                for part in normalize_runtime_identifier(feature_name).split("_")
                if part
            )
        )
        suffixes = tuple(
            (
                parts[len(prefix) :]
                for prefix in cls.measurement_category_prefixes
                if len(parts) > len(prefix) and parts[: len(prefix)] == prefix
            )
        )
        for feature_type in cls.measurement_feature_types():
            for feature in feature_type:
                family = tuple(
                    (part for part in feature.feature_family().split("_") if part)
                )
                if any(
                    suffix[: len(family)] == family for suffix in suffixes
                ) and ObjectLocationFeatureMarker.matches_feature(feature):
                    return True
        return False

    @classmethod
    def handle_measurement_projections(cls) -> Any:
        return cls.database_measurement_field_projection()

    @classmethod
    def measurement_table_for_request(cls, request: Any) -> MeasurementTable:
        """Return the native measurement table declared by the backend module."""
        module_type = cls.require_callable_contract_owner(request.callable_contract)
        table = module_type.measurement_table(request)
        if not isinstance(table, MeasurementTable):
            raise TypeError(
                f"{module_type.__name__}.measurement_table() must return MeasurementTable."
            )
        return table
