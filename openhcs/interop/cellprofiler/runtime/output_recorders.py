"""Concrete CellProfiler runtime output recorder strategies."""

from __future__ import annotations
from openhcs.core.boundary_coercion import require_instance

import time

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
    SpatialGridArtifactType,
)
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.object_label_variants import ObjectLabelSet
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.array_artifacts.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.aligned_image_output_bundle import ImageOutputBundle
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.payload.runtime_plane_projection import as_runtime_value
from arraypipe.payload.runtime_output_matching import RuntimeMatchedOutput
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.image_normalization import (
    attach_source_image_provenance,
    normalize_cellprofiler_image_payload,
)
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from arraypipe.payload.runtime_array_values import array_geometry
from arraypipe.payload.runtime_plane_projection import owned_runtime_value
from openhcs.interop.cellprofiler.runtime.measurement_source_names import single_source_name
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.runtime.output_recording import (
    CellProfilerArtifactInputBinding,
    CellProfilerOutputRecorder,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    log_module_profile,
    log_object_label_artifact_profile,
    runtime_profile_enabled,
)


def cellprofiler_main_flow_output(
    input_image: RuntimeCallableArgument,
    output_image: RuntimeCallableArgument,
    plane_projection: RuntimePlaneAxisValueProjection | None = None,
) -> RuntimeCallableArgument:
    """Preserve the declared OpenHCS plane axis on a CP output image."""
    output_image = ImagePayload.of(output_image)
    return output_image.metadata.plane_axis.project_main_flow_output(
        output_image,
        input_image,
        output_shape=array_geometry(output_image).shape,
        input_shape=array_geometry(input_image).shape,
        plane_projection=plane_projection,
    )



class ImageArtifactInputBinding(CellProfilerArtifactInputBinding):
    """Image input coercion and source-name lookup bound to one (spec, value)."""

    def raw_runtime_input_value(self) -> ImagePayload:
        return attach_source_image_provenance(self.spec.name, self.value)

    def runtime_input_value(self) -> ImagePayload:
        return normalize_cellprofiler_image_payload(self.raw_runtime_input_value())

    def source_image_name(self) -> str | None:
        return single_source_name(
            self.raw_runtime_input_value().metadata.source_provenance.represented_source_image_names
        )


class ImageOutputRecorder(CellProfilerOutputRecorder):
    """Record image outputs."""

    artifact_type = ImageArtifactType
    input_binding_cls = ImageArtifactInputBinding

    def source_image_name_from_value(
        self,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return single_source_name(
            ImagePayload.of(value).metadata.source_provenance.represented_source_image_names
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


class ObjectLabelsArtifactInputBinding(CellProfilerArtifactInputBinding):
    """Object-label input coercion and source-name lookup bound to one (spec, value)."""

    def build_object_label_set_from_image(
        self,
        spec: ArtifactSpec,
        value: RuntimeCallableArgument,
    ) -> ObjectLabelSet:
        return CellProfilerOutputRecordRequest.build_object_label_set_from_image(
            spec, ImagePayload.of(value)
        )

    def object_labels(self) -> ObjectLabelSet:
        """Return the native object value carrying its source-image provenance."""
        return ImagePayload.of(self.value).record_as_object_label_set(self, self.spec)

    def runtime_input_value(self) -> RuntimeCallableArgument:
        return self.object_labels()

    def raw_runtime_input_value(self) -> RuntimeCallableArgument:
        """Return the nominal label set in the invocation's component scope."""
        return self.object_labels()

    def source_image_name(self) -> str | None:
        return require_instance(self.object_labels(), ObjectLabelSet).source_image_name


class ObjectLabelsOutputRecorder(CellProfilerOutputRecorder):
    """Record object-label outputs."""

    artifact_type = ObjectLabelsArtifactType
    input_binding_cls = ObjectLabelsArtifactInputBinding

    def source_image_name_from_value(
        self,
        value: RuntimeCallableArgument,
    ) -> str | None:
        return require_instance(value, ObjectLabelSet).source_image_name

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
        log_object_label_artifact_profile(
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


class MeasurementsArtifactInputBinding(CellProfilerArtifactInputBinding):
    """Measurement-table input projection bound to one (spec, value)."""

    def runtime_input_value(self) -> RuntimeCallableArgument:
        if not isinstance(self.value, MeasurementTable):
            raise TypeError(
                f"Measurement artifact {self.spec.name!r} requires a "
                f"MeasurementTable, got {type(self.value).__name__}."
            )
        return self.value.rows

    def source_image_name(self) -> str | None:
        if not isinstance(self.value, MeasurementTable):
            raise TypeError(
                f"Measurement artifact {self.spec.name!r} requires a "
                f"MeasurementTable, got {type(self.value).__name__}."
            )
        return self.value.source_image_name


class MeasurementsOutputRecorder(CellProfilerOutputRecorder):
    """Record measurement outputs with inferred image/object ownership."""

    artifact_type = MeasurementsArtifactType
    input_binding_cls = MeasurementsArtifactInputBinding

    def record(self, request: CellProfilerOutputRecordRequest) -> None:
        module_type = CellProfilerModule.require_callable_contract_owner(
            request.callable_contract
        )
        module_name = module_type.require_module_name()
        function_name = request.callable_contract.function_name
        profile_enabled = runtime_profile_enabled()
        if profile_enabled:
            build_started_at = time.perf_counter()
        measurement_table = CellProfilerModule.measurement_table_for_request(request)
        if profile_enabled:
            log_module_profile(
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
            log_module_profile(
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
