"""Concrete CellProfiler runtime output recorder strategies."""

from __future__ import annotations

import time
from typing import cast

from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
    SpatialGridArtifactType,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.object_labels.object_label_variants import ObjectLabelSet
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from openhcs.core.payload.aligned_image_output_bundle import ImageOutputBundle
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.core.payload.runtime_image_values import as_runtime_value
from openhcs.core.payload.runtime_output_matching import RuntimeMatchedOutput
from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.image_normalization import (
    attach_source_image_provenance,
    normalize_cellprofiler_image_payload,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.runtime.main_flow import cellprofiler_main_flow_output
from openhcs.interop.cellprofiler.runtime.measurement_source_names import single_source_name
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.runtime.output_recording import CellProfilerOutputRecorder
from openhcs.interop.cellprofiler.runtime.runtime_profile import CellProfilerRuntimeProfileLogger


class ImageOutputRecorder(CellProfilerOutputRecorder):
    """Record image outputs."""

    artifact_type = ImageArtifactType

    def raw_runtime_input_value(
        self, spec: ArtifactSpec, value: RuntimeCallableArgument
    ) -> RuntimeCallableArgument:
        return attach_source_image_provenance(spec.name, value)

    def runtime_input_value(
        self, spec: ArtifactSpec, value: RuntimeCallableArgument
    ) -> RuntimeCallableArgument:
        return normalize_cellprofiler_image_payload(
            self.raw_runtime_input_value(spec, value)
        )

    def source_image_name(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return self.source_image_name_from_value(self.raw_runtime_input_value(spec, value))

    def source_image_name_from_value(
        self,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return single_source_name(
            value.metadata.source_provenance.represented_source_image_names
        )

    def published_main_flow_output(
        self,
        input_value: RuntimeCallableArgument,
        outputs: tuple[RuntimeMatchedOutput, ...],
        plane_projection: RuntimePlaneAxisValueProjection | None,
    ) -> RuntimeCallableArgument:
        """Publish one or more named image outputs with exact plane context."""

        self.validate_main_flow_outputs(outputs)
        if not outputs:
            raise ValueError("Image main-flow publication requires an output.")
        return ImageOutputBundle(
            tuple(
                cellprofiler_main_flow_output(
                    input_value,
                    output_value,
                    plane_projection,
                )
                for _plan, _spec, output_value in outputs
            ),
            AlignedImageSliceContext.main_flow_for_output_plans(
                tuple(plan for plan, _spec, _value in outputs)
            ),
        )

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        module_type = CellProfilerModule.require_callable_contract_owner(
            request.callable_contract
        )
        output_value = module_type.output_value(request)
        source_payload = module_type.source_payload(request)
        value = request.source.contextualize_recorded_output(
            artifact_type=request.output_plan.artifact_type,
            source_payload=source_payload,
            output_value=output_value,
            output_plan=request.output_plan,
            adapter=request.adapter,
        )
        request.adapter.add_image(
            request.spec.name,
            value,
            materialization_source_metadata=(request.materialization_source_metadata()),
        )


class ObjectLabelsOutputRecorder(CellProfilerOutputRecorder):
    """Record object-label outputs."""

    artifact_type = ObjectLabelsArtifactType

    def build_object_label_set_from_image(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> ObjectLabelSet:
        return CellProfilerOutputRecordRequest.build_object_label_set_from_image(
            spec, value
        )

    def object_labels(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> ObjectLabelSet:
        """Return the native object value carrying its source-image provenance."""
        return value.record_as_object_label_set(self, spec)

    def runtime_input_value(
        self, spec: ArtifactSpec, value: RuntimeCallableArgument
    ) -> RuntimeCallableArgument:
        return self.object_labels(spec, value)

    def raw_runtime_input_value(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> RuntimeCallableArgument:
        """Return the nominal label set in the invocation's component scope."""

        return self.object_labels(spec, value)

    def source_image_name(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return self.source_image_name_from_value(self.object_labels(spec, value))

    def source_image_name_from_value(
        self,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return cast(ObjectLabelSet, value).source_image_name

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        module_type = CellProfilerModule.require_callable_contract_owner(
            request.callable_contract
        )
        source_context = module_type.source_context(request)
        if not isinstance(request.output_value, ObjectLabelValue):
            raise TypeError(
                f"CellProfiler object-label output {request.spec.name!r} must be "
                "an ObjectLabelValue."
            )
        construct_started_at = time.perf_counter()
        labels = request.output_value
        object_labels = ObjectLabelSet.from_payload(
            request.spec.name,
            labels,
            source_image_name=request.source.source_image_name
            or labels.source_image_name,
            dimensions=labels.dimensions,
            source_image_payload=source_context.source_payload,
            parent_image_payload=source_context.parent_image_payload,
            source_image_names=request.source.source_aliases,
        )
        source_context.for_source_context_record(object_labels, request)
        CellProfilerRuntimeProfileLogger.object_label_artifact(
            "recorder_construct_object_labels",
            time.perf_counter() - construct_started_at,
            artifact_name=request.spec.name,
            payload_type=type(labels).__name__,
            labels=object_labels,
        )
        request.adapter._record_native_value(
            request.spec.name,
            ObjectLabelsArtifactType,
            object_labels,
        )


class MeasurementsOutputRecorder(CellProfilerOutputRecorder):
    """Record measurement outputs with inferred image/object ownership."""

    artifact_type = MeasurementsArtifactType

    def runtime_input_value(
        self, spec: ArtifactSpec, value: RuntimeCallableArgument
    ) -> RuntimeCallableArgument:
        if not isinstance(value, MeasurementTable):
            raise TypeError(
                f"Measurement artifact {spec.name!r} requires a "
                f"MeasurementTable, got {type(value).__name__}."
            )
        return value.rows

    def source_image_name(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> str | None:
        if not isinstance(value, MeasurementTable):
            raise TypeError(
                f"Measurement artifact {spec.name!r} requires a "
                f"MeasurementTable, got {type(value).__name__}."
            )
        return value.source_image_name

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        module_type = CellProfilerModule.require_callable_contract_owner(
            request.callable_contract
        )
        module_name = module_type.require_module_name()
        function_name = request.callable_contract.function_name
        profile_enabled = CellProfilerRuntimeProfileLogger.enabled()
        if profile_enabled:
            build_started_at = time.perf_counter()
        measurement_table = CellProfilerModule.measurement_table_for_request(request)
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_measurement_record_build",
                time.perf_counter() - build_started_at,
                module=module_name,
                function=function_name,
                artifact=request.spec.name,
                rows=len(measurement_table.rows),
            )
        row_policy = module_type.runtime_object_measurement_row_policy()
        row_policy.validate_table_ownership(measurement_table)
        if profile_enabled:
            materialize_started_at = time.perf_counter()
        request.adapter.add_measurements(measurement_table)
        if profile_enabled:
            CellProfilerRuntimeProfileLogger.log_module_profile(
                "cp_measurement_record_materialize",
                time.perf_counter() - materialize_started_at,
                module=module_name,
                function=function_name,
                artifact=request.spec.name,
                rows=len(measurement_table.rows),
            )


class RelationshipsOutputRecorder(CellProfilerOutputRecorder):
    """Record contract-bound directed object-lineage artifacts."""

    artifact_type = ObjectLineageArtifactType

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        if not isinstance(request.output_value, DirectedObjectRelationshipPayload):
            raise TypeError(
                f"CellProfiler callable {request.callable_contract.function_name!r} "
                "relationship output "
                f"'{request.spec.name}' must be a directed relationship payload, "
                f"got {type(request.output_value).__name__}."
            )
        relations = ArtifactSpecCollection((request.spec,)).relation_refs(
            ObjectRelationshipDeclaration
        )
        if len(relations) != 1:
            raise ValueError(
                f"Relationship output {request.spec.ref()!r} requires exactly one "
                f"ObjectRelationshipDeclaration, got {len(relations)}."
            )
        _relationship_spec, declaration = relations[0]
        source_metadata = as_runtime_value(request.source.payload).image_metadata
        request.adapter.add_relationship(
            ObjectRelationship.from_payload(
                name=request.spec.name,
                declaration=declaration,
                payload=request.output_value,
                source_provenance=source_metadata.source_provenance,
            ),
            artifact_type=request.spec.artifact_type,
        )


class SpatialGridOutputRecorder(CellProfilerOutputRecorder):
    """Record spatial-grid outputs."""

    artifact_type = SpatialGridArtifactType

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        module_type = CellProfilerModule.require_callable_contract_owner(
            request.callable_contract
        )
        grid = SpatialGridArtifactType.normalize_runtime_payload(
            request.spec.name, request.output_value
        )
        request.adapter.add_spatial_grid(
            request.spec.name,
            SpatialGridArtifactType.contextualize_output(
                module_type.source_payload(request),
                grid,
                request.output_plan,
                request.source.output_plane_projection,
            ),
        )
