from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from typing import Any, ClassVar

from arraypipe.artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.steps.function_runtime import RuntimeFunctionOutput

from arraypipe.artifacts.relations import ArtifactSpecRelation, SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    DeclaredObjectsInputOutputBindingsMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import ObjectArtifactOutputModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    CurrentPayloadMeasurementRecordMixin,
    RelationshipMeasurementRecordRowsMixin,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


class ObjectLabelsSourceStackLineageSourceRelation(SourceStackLineageSourceRelation):
    """Source-stack lineage relation whose source and target are both object labels."""

    relation_key: ClassVar[str | None] = None
    source_artifact_type = ObjectLabelsArtifactType
    target_artifact_type = ObjectLabelsArtifactType


class PerObjectMeasurementExecutionModule(
    LabelsObjectInputPolicy,
):
    """Parent for modules invoked once per measured object set."""

    @classmethod
    def validate_callable_artifact_abi(
        cls,
        func: Callable[..., RuntimeFunctionOutput],
        contract: CallableContract,
    ) -> None:
        """Require the one measurement sink used by per-object execution."""

        super().validate_callable_artifact_abi(func, contract)
        measurement_outputs = contract.artifact_outputs.of_artifact_type(
            MeasurementsArtifactType
        )
        if len(measurement_outputs) != 1:
            raise ValueError(
                f"{cls.require_module_name()} per-object execution requires exactly "
                "one measurement output, got "
                f"{tuple(spec.ref() for spec in measurement_outputs)!r}."
            )

    @classmethod
    def validate_callable_object_inputs(
        cls,
        *,
        module_name: str,
        object_label_inputs: tuple[ArtifactSpec, ...],
        special_input_names: tuple[str, ...],
    ) -> None:
        """Validate the single object spec selected for each invocation."""

        if special_input_names or not object_label_inputs:
            super().validate_callable_object_inputs(
                module_name=module_name,
                object_label_inputs=object_label_inputs,
                special_input_names=special_input_names,
            )
            return
        for object_input in object_label_inputs:
            super().validate_callable_object_inputs(
                module_name=module_name,
                object_label_inputs=(object_input,),
                special_input_names=(),
            )

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., Any]:
        """Select the object callable when the contract declares object inputs."""
        if cls.function_variants and contract.artifact_inputs.of_artifact_type(
            ObjectLabelsArtifactType
        ):
            return cls.require_callable(cls.function_variants[0])
        return super().resolve_function(
            module,
            contract=contract,
            source_bindings=source_bindings,
        )

    @classmethod
    def executes_per_object_measurements(
        cls,
        object_inputs: tuple[ArtifactSpec, ...],
    ) -> bool:
        return bool(object_inputs)


class ParentChildLineageArtifactOutputModule(
    RelationshipMeasurementRecordRowsMixin,
    CurrentPayloadMeasurementRecordMixin,
    CellProfilerModule,
):
    """Parent for modules whose lineage projects Parent/Children measurements."""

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
        """Declare that parent-child measurement rows consume lineage outputs."""

        outputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_outputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                artifact_outputs=artifact_outputs,
            )
        )
        relationship_outputs = tuple(
            dict.fromkeys(
                spec
                for spec, declaration in outputs.relation_refs(
                    ObjectRelationshipDeclaration
                )
                if declaration.projects_parent_child_measurements()
            )
        )
        if not relationship_outputs:
            raise ValueError(
                f"{cls.__name__} must declare at least one output carrying a "
                "parent-child relationship."
            )
        measurement_outputs = outputs.of_artifact_type(MeasurementsArtifactType)
        if len(measurement_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement output for "
                f"parent-child lineage, got {measurement_outputs!r}."
            )
        measurement = measurement_outputs[0]
        measurement = replace(
            measurement,
            relations=(
                *measurement.relations,
                *(
                    ArtifactSpecRelation(source=relationship_output.ref())
                    for relationship_output in relationship_outputs
                ),
            ),
        )
        return tuple(
            measurement if spec.ref() == measurement.ref() else spec
            for spec in outputs.specs
        )

    @classmethod
    def complete_table_measurement_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        """Relationship rows replace the internal relationship summary carrier."""

        del rows

        return super().complete_table_measurement_rows(
            request,
            MeasurementSparseColumnarRows.from_rows((), fields=()),
        )

    @classmethod
    def parent_child_relationship_output_artifact(
        cls,
        module: ModuleBlock,
        *,
        step_context: ArtifactDeclarationStepContext,
        parent: ArtifactSpec,
        child: ArtifactSpec,
        lineage_source: ArtifactSpec,
    ) -> ArtifactSpec:
        """Declare one parent-child relationship with exact group lineage."""

        declaration = ObjectRelationshipDeclaration.parent_child(
            source=parent.ref(),
            target=child.ref(),
            producer_module_number=module.module_num,
        )
        return ArtifactSpec.output(
            declaration.artifact_name(),
            ObjectLineageArtifactType,
            relations=(
                SourceStackLineageSourceRelation(source=lineage_source.ref()),
                declaration,
            ),
        )


class ObjectLineageTransformContractModule(
    DeclaredObjectsInputOutputBindingsMixin,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
):
    """Parent for one-object-input modules that emit object lineage."""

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
        """Anchor transformed labels to their exact parent object artifact."""

        if binding is not cls.output_objects_binding:
            return super().artifact_output_relations(
                module,
                binding=binding,
                name=name,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                output_position=output_position,
            )
        parent_names = cls.artifact_names_for_binding(
            module,
            cls.input_objects_binding,
        )
        if len(parent_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one parent object artifact, "
                f"got {parent_names!r}."
            )
        parent = artifact_inputs.require_by_name_and_artifact_type(
            parent_names[0],
            ObjectLabelsArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=parent.ref()),)

    @classmethod
    def artifact_contract_outputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        outputs = ArtifactSpecCollection(
            ArtifactSpecCollection(
                super().artifact_contract_outputs(
                    module,
                    invocation_key=invocation_key,
                    step_context=step_context,
                    artifact_inputs=artifact_inputs,
                )
            ).unique(conflict_context=f"{cls.__name__} lineage outputs")
        )
        parent_names = cls.artifact_names_for_binding(
            module,
            cls.input_objects_binding,
        )
        if len(parent_names) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one parent object artifact, "
                f"got {parent_names!r}."
            )
        lineage_source = artifact_inputs.require_by_name_and_artifact_type(
            parent_names[0],
            ObjectLabelsArtifactType,
        )
        object_outputs = outputs.of_artifact_type(ObjectLabelsArtifactType)
        if len(object_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one object output, got "
                f"{object_outputs!r}."
            )
        relationship = cls.parent_child_relationship_output_artifact(
            module,
            step_context=step_context,
            parent=lineage_source,
            child=object_outputs[0],
            lineage_source=lineage_source,
        )
        measurement_outputs = outputs.of_artifact_type(MeasurementsArtifactType)
        if len(measurement_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires exactly one measurement output, "
                f"got {measurement_outputs!r}."
            )
        measurement_ref = measurement_outputs[0].ref()
        return tuple(
            item
            for output in outputs
            for item in (
                (output, relationship) if output.ref() == measurement_ref else (output,)
            )
        )
