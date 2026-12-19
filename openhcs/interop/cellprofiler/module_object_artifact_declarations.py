from __future__ import annotations

from dataclasses import replace

from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.array_callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import (
    MeasurementProjectedColumnarRows,
    MeasurementRowsAxisProjection,
)
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_tabular_values import ColumnarRows

from arraypipe.artifacts.relations import ArtifactSpecRelation
from openhcs.interop.cellprofiler.measurement_lookup import CellProfilerMeasurementFeatureKind
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_measurement_features import ObjectCountFeature
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import NoObjectNameMeasurementRecordMixin
from openhcs.interop.cellprofiler.runtime.object_location_measurement_rows import (
    CellProfilerObjectLocationMeasurementRows,
    LabelDimensionObjectLocationMeasurementRows,
    ObjectLocationMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest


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
            spec.artifact_type.handle_finalize_artifact_contract_outputs for spec in main_flow_outputs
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
                request.object_label_set_for_value(
                    object_spec, request.artifact_output_value(object_spec)
                ),
                object_name=object_spec.name,
                domain_scope=request.object_label_output_domain_scope(),
            )
            count_feature = CellProfilerMeasurementFeatureKind.OBJECT_COUNT.feature(object_spec.name).name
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
