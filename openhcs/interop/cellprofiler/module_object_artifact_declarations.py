from __future__ import annotations

from abc import ABC
from collections.abc import Callable
from dataclasses import replace
from typing import Any, ClassVar

from openhcs.core.artifacts.kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
)
from openhcs.core.artifacts.plans import ArtifactOutputPlan
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.callable.callable_contract import CallableContract
from openhcs.core.callable.function_pattern_syntax import FunctionInvocationKey
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    MeasurementRowsAxisProjection,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.core.object_labels.runtime_relationships import ObjectRelationshipDeclaration
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.steps.function_runtime import RuntimeFunctionOutput
from openhcs.interop.cellprofiler.measurement_lookup import ObjectCountFeatureName
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_measurement_features import ObjectCountFeature
from openhcs.interop.cellprofiler.parser import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_recording import (
    CurrentPayloadMeasurementRecordMixin,
    NoObjectNameMeasurementRecordMixin,
    RelationshipMeasurementRecordRowsMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    CellProfilerObjectLocationMeasurementRows,
    LabelDimensionObjectLocationMeasurementRows,
    ObjectLocationMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding


class PlaneRuntimeArtifactModule(ABC):
    """Parent for modules that consume source-aligned runtime artifacts by plane."""


class PerObjectMeasurementExecutionModule(
    LabelsObjectInputPolicy,
    PlaneRuntimeArtifactModule,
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


class ObjectArtifactOutputModule(
    NoObjectNameMeasurementRecordMixin,
    CellProfilerModule,
):
    """Parent for modules that emit object-label artifacts through declared settings."""

    @classmethod
    def object_location_measurement_row_type(
        cls,
    ) -> type[CellProfilerObjectLocationMeasurementRows]:
        """Declare the native segmentation location-measurement owner."""

        return ObjectLocationMeasurementRows

    @classmethod
    def measurement_object_output_specs_for_request(
        cls,
        request: CellProfilerOutputRecordRequest,
    ) -> tuple[ArtifactSpec, ...]:
        """Resolve exact measured object outputs from the compiled measurement spec."""

        measured_refs = tuple(
            dict.fromkeys(
                relation.source
                for relation in request.spec.relations
                if type(relation) is ArtifactSpecRelation
                and relation.source.plan_type is ArtifactOutputPlan
                and relation.source.artifact_type is ObjectLabelsArtifactType
            )
        )
        declared_outputs = request.callable_contract.artifact_outputs
        measured_outputs: list[ArtifactSpec] = []
        for ref in measured_refs:
            spec = declared_outputs.by_ref(ref)
            if spec is None:
                raise ValueError(
                    f"{cls.__name__} measurement relation refers to undeclared "
                    f"object output {ref!r}."
                )
            measured_outputs.append(spec)
        return tuple(measured_outputs)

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
        """Attach exact object outputs to the module's measurement artifact."""

        outputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_outputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
                artifact_outputs=artifact_outputs,
            )
        )
        object_outputs = outputs.of_artifact_type(ObjectLabelsArtifactType)
        if not object_outputs:
            return outputs.specs
        measurement_outputs = outputs.of_artifact_type(MeasurementsArtifactType)
        if not measurement_outputs:
            return outputs.specs
        if len(measurement_outputs) != 1:
            raise ValueError(
                f"{cls.__name__} requires one measurement output for its object "
                f"outputs, got {measurement_outputs!r}."
            )
        measurement = measurement_outputs[0]
        measurement = replace(
            measurement,
            relations=(
                *measurement.relations,
                *(ArtifactSpecRelation(source=spec.ref()) for spec in object_outputs),
            ),
        )
        resolved_outputs = tuple(
            measurement if spec.ref() == measurement.ref() else spec for spec in outputs
        )
        main_flow_outputs = cls.main_flow_output_specs(
            tuple(spec for spec in resolved_outputs if spec.participates_in_main_flow)
        )
        main_flow_refs = frozenset(spec.ref() for spec in main_flow_outputs)
        artifact_outputs = tuple(
            spec for spec in resolved_outputs if spec.ref() not in main_flow_refs
        )
        if any(
            spec.artifact_type.handle_finalize_artifact_contract_outputs() for spec in main_flow_outputs
        ):
            return (*main_flow_outputs, *artifact_outputs)
        first_object_index = next(
            index
            for index, spec in enumerate(artifact_outputs)
            if spec.artifact_type is ObjectLabelsArtifactType
        )
        measurement_index = next(
            index
            for index, spec in enumerate(artifact_outputs)
            if spec.ref() == measurement.ref()
        )
        if measurement_index < first_object_index:
            return (*main_flow_outputs, *artifact_outputs)
        return (
            *main_flow_outputs,
            *(
                spec
                for spec in artifact_outputs[:first_object_index]
                if spec.ref() != measurement.ref()
            ),
            measurement,
            *(
                spec
                for spec in artifact_outputs[first_object_index:]
                if spec.ref() != measurement.ref()
            ),
        )

    @classmethod
    def measurement_record_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
    ) -> ColumnarRows:
        """Emit canonical count and location rows for declared object outputs."""

        row_batches = []
        for object_spec in cls.measurement_object_output_specs_for_request(request):
            location_rows = cls.object_location_measurement_row_type()(
                request.artifact_output_value(object_spec),
                object_name=object_spec.name,
                domain_scope=request.object_label_output_domain_scope(),
            )
            count_feature = ObjectCountFeatureName.feature(object_spec.name).name
            label_plane_domains = location_rows.label_plane_domains()
            count_fields = (
                FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
                FieldSpec(count_feature, ObjectCountFeature.measurement_dtype),
            )
            row_batches.extend(
                (
                    MeasurementProjectedColumnarRows(
                        {
                            MeasurementRowAxisField.SLICE_INDEX.value: tuple(
                                range(len(label_plane_domains))
                            ),
                            count_feature: tuple(
                                ObjectCountFeature.measurement_dtype(len(object_ids))
                                for _label_plane, object_ids in label_plane_domains
                            ),
                        },
                        fields=count_fields,
                    ),
                    location_rows.rows(),
                )
            )
        row_batches.append(super().measurement_record_rows(request))
        rows = ConcatenatedColumnarRows(tuple(row_batches))
        plane_projection = request.adapter.request.plane_projection
        rows = plane_projection.answer_selects_one_plane(rows, MeasurementRowsAxisProjection)
        return rows

    @classmethod
    def complete_table_measurement_rows(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ColumnarRows:
        """Object outputs derive measurements from labels, not backend summaries."""

        object_outputs = cls.measurement_object_output_specs_for_request(request)
        return super().complete_table_measurement_rows(
            request,
            (
                MeasurementSparseColumnarRows.from_rows((), fields=())
                if object_outputs
                else rows
            ),
        )

    @classmethod
    def measurement_record_source_metadata(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> ImagePayloadMetadata:
        """Compose inherited ownership with exact object-output provenance."""

        object_outputs = cls.measurement_object_output_specs_for_request(request)
        if not object_outputs:
            return super().measurement_record_source_metadata(request, rows)
        return request.measurement_source_metadata(object_outputs)


class LabelDimensionObjectArtifactOutputModule(ObjectArtifactOutputModule):
    """Object producers using native identify utility location measurements."""

    @classmethod
    def object_location_measurement_row_type(
        cls,
    ) -> type[CellProfilerObjectLocationMeasurementRows]:

        return LabelDimensionObjectLocationMeasurementRows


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
    PlaneRuntimeArtifactModule,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
):
    """Parent for one-object-input modules that emit object lineage."""

    input_objects_binding: ClassVar[SettingToKeywordBinding]
    output_objects_binding: ClassVar[SettingToKeywordBinding]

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
