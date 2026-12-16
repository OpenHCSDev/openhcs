from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple, TypeAlias

import numpy as np
from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
    MeasurementProjectedColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.processing.backends.cellprofiler.shared.field_mixins import AnnotatedSliceObjectCountStatsMixin
from arraypipe.memory import numpy
from arraypipe.object_labels.label_declarations import ObjectLabelRepresentation
from arraypipe.object_labels.relationship_payload_strategies import object_label_parent_child_payload
from arraypipe.object_labels.runtime_object_label_domains import (
    ObjectLabelDomain,
    PresentObjectLabelIdsDomainDeclaration,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelPayload,
    ObjectLabelValue,
    ObjectLabelVariantData,
    object_label_value_with_dense_labels,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.pipeline.function_contracts import special_inputs
from arraypipe.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter

from arraypipe.artifacts.relations import (
    InputGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.interop.cellprofiler.database_column_mapping import CellProfilerObjectCoreMeasurementFeature
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import ParentChildLineageArtifactOutputModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy
from openhcs.interop.cellprofiler.setting_names import required_setting_value
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines_strategies import ObjectOutlineBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import CellProfilerObjectInputPolicyMixin
from typing import ClassVar
from arraypipe.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest


class IdentifyTertiaryObjectsModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    CellProfilerObjectInputPolicyMixin,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
    ParentChildLineageArtifactOutputModule,
    MeasurementArtifactOutputModule,
):
    smaller_label_kwarg: ClassVar[str] = "primary_labels"
    larger_label_kwarg: ClassVar[str] = "secondary_labels"
    module_name = "IdentifyTertiaryObjects"
    function_name = "identify_tertiary_objects"

    @classmethod
    def measurement_record_rows(cls, request) -> ColumnarRows:
        """Emit tertiary object locations in CellProfiler's X/Y scope only."""
        feature_field = MeasurementRowAxisField.FEATURE_NAME.value
        center_z = CellProfilerObjectCoreMeasurementFeature.CENTER_Z.value
        rows = super().measurement_record_rows(request)
        retained_indices = (
            tuple(
                row_index
                for row_index, feature_name in enumerate(
                    rows.column_values(feature_field)
                )
                if feature_name != center_z
            )
            if any(field_spec.name == feature_field for field_spec in rows.fields)
            else None
        )
        return MeasurementProjectedColumnarRows.from_columnar_rows(
            rows,
            row_indices=retained_indices,
            declared_object_measurement_domain_covered=(
                rows.covers_declared_object_measurement_domain
            ),
            object_row_identity=rows.object_row_identity,
        )

    @staticmethod
    def object_inputs(
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ArtifactSpec]:
        """Return larger and smaller object inputs in declared role order."""

        object_inputs = artifact_inputs.for_artifact_type(
            ObjectLabelsArtifactType
        ).specs
        if len(object_inputs) != 2:
            raise ValueError(
                "IdentifyTertiaryObjects requires two ordered object inputs, got "
                f"{object_inputs!r}."
            )
        return object_inputs

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[ArtifactSpec, ...]:
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        larger_input, smaller_input = cls.object_inputs(inputs)
        projected_smaller_input = smaller_input.with_group_scope_relation(
            InputGroupLineageSourceRelation(source=larger_input.ref())
        )
        return tuple(
            projected_smaller_input if spec is smaller_input else spec
            for spec in inputs.specs
        )

    @classmethod
    def repeated_return_slots(
        cls,
        artifact_inputs: ArtifactSpecCollection,
    ) -> tuple[int, ...]:
        """With larger == smaller objects both relationship slots (0 and 1 of
        ``artifact_contract_outputs``) declare one relationship; slot 1 repeats it."""
        larger_input, smaller_input = cls.object_inputs(artifact_inputs)
        return (1,) if larger_input.ref() == smaller_input.ref() else ()

    larger_objects_setting = "Select the larger identified objects"
    smaller_objects_setting = "Select the smaller identified objects"
    output_objects_setting = "Name the tertiary objects to be identified"
    shrink_primary_setting = "Shrink smaller object prior to subtraction?"
    larger_objects_binding = SettingToKeywordBinding.input(
        larger_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="secondary_labels",
    )
    smaller_objects_binding = SettingToKeywordBinding.input(
        smaller_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="primary_labels",
    )
    setting_bindings = (
        larger_objects_binding,
        smaller_objects_binding,
        SettingToKeywordBinding.output(
            output_objects_setting, ObjectLabelsArtifactType
        ),
        SettingToKeywordBinding(
            shrink_primary_setting,
            "shrink_primary",
            parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def artifact_contract_outputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        larger_input, smaller_input = cls.object_inputs(artifact_inputs)
        output_name = required_setting_value(module, cls.output_objects_setting)
        output = ArtifactSpec.output(
            output_name,
            ObjectLabelsArtifactType,
            relations=(SourceStackLineageSourceRelation(source=larger_input.ref()),),
        )
        inherited_outputs = super().artifact_contract_outputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        outputs = [
            cls.parent_child_relationship_output_artifact(
                module,
                step_context=step_context,
                parent=larger_input,
                child=output,
                lineage_source=larger_input,
            ),
            cls.parent_child_relationship_output_artifact(
                module,
                step_context=step_context,
                parent=smaller_input,
                child=output,
                lineage_source=larger_input,
            ),
            *cls.outputs_not_redeclared(inherited_outputs, (output.ref(),)),
            output,
        ]
        return tuple(outputs)

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the larger-object input as the paired-label invocation domain."""

        return cls.larger_objects_binding

    @classmethod
    def _bind_validated_object_inputs(
        cls,
        request: RuntimeInputBindingRequest,
        object_inputs: tuple[ArtifactSpec, ...],
        bound: dict[str, RuntimeCallableArgument],
    ) -> None:
        larger, smaller = object_inputs
        bound[cls.smaller_label_kwarg] = request.label_argument_for(
            smaller,
            cls.smaller_label_kwarg,
        )
        bound[cls.larger_label_kwarg] = request.label_argument_for(
            larger,
            cls.larger_label_kwarg,
        )

    @classmethod
    def validate_declared_object_inputs(
        cls,
        *,
        module_name: str,
        object_inputs: tuple[ArtifactSpec, ...],
    ) -> None:
        del cls
        if len(object_inputs) != 2:
            raise ValueError(
                f"{module_name} requires 2 object runtime inputs, "
                f"got {[spec.name for spec in object_inputs]}."
            )


ObjectLabelSource: TypeAlias = ObjectLabelValue


@dataclass(frozen=True, slots=True)
class TertiaryObjectStats(AnnotatedSliceObjectCountStatsMixin):
    """Runtime measurements emitted by IdentifyTertiaryObjects."""

    mean_area: float
    primary_parent_count: int
    secondary_parent_count: int


@dataclass(frozen=True)
class TertiaryObjectLabelOutput:
    """Typed tertiary labels preserving the secondary object-label domain."""

    source: ObjectLabelSource
    labels: np.ndarray

    def value(self) -> ObjectLabelSource:
        return object_label_value_with_dense_labels(
            self.source,
            self.labels,
            domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
            representation=ObjectLabelRepresentation.DENSE_LABELS,
        )


@dataclass(frozen=True)
class TertiaryObjectMeasurement:
    """Nominal measurement summary for one tertiary label plane."""

    labels: np.ndarray

    @property
    def positive_label_count(self) -> int:
        return int(np.count_nonzero(np.bincount(np.asarray(self.labels).ravel())[1:]))

    @property
    def positive_label_mean_area(self) -> tuple[int, float]:
        areas = np.bincount(np.asarray(self.labels).ravel())[1:]
        positive_areas = areas[areas > 0]
        if positive_areas.size == 0:
            return (0, 0.0)
        return (int(positive_areas.size), float(np.mean(positive_areas)))


@dataclass(frozen=True)
class TertiaryLabelPlane:
    """Shared 2-D label plane and positive-label count for tertiary segmentation."""

    plane: np.ndarray

    @property
    def object_count(self) -> int:
        return TertiaryObjectMeasurement(self.plane).positive_label_count


@dataclass(frozen=True)
class TertiaryPrimaryMaskPlane(TertiaryLabelPlane):
    """Primary-object label plane as the mask authority for tertiary segmentation."""

    def retained_secondary_mask(
        self, *, shrink_primary: bool, outline_backend_provider: BackendProviderInput
    ) -> np.ndarray:
        if not shrink_primary:
            return self.plane == 0
        primary_outline = ObjectOutlineBackendStrategy.for_memory_type(
            backend_provider=outline_backend_provider
        ).outline(self.plane)
        return np.logical_or(self.plane == 0, primary_outline > 0)


@dataclass(frozen=True)
class TertiarySecondaryRegionPlane(TertiaryLabelPlane):
    """Secondary-object label plane that supplies tertiary region identities."""

    def initial_tertiary_labels(self) -> np.ndarray:
        return self.plane.copy()


@dataclass(frozen=True)
class TertiaryObjectInputs:
    """Dense aligned label inputs and source payloads for tertiary segmentation."""

    secondary_source: ObjectLabelSource
    primary_plane: TertiaryPrimaryMaskPlane
    region_labels: TertiarySecondaryRegionPlane

    @classmethod
    def from_labels(
        cls, primary_labels: ObjectLabelValue, secondary_labels: ObjectLabelValue
    ) -> TertiaryObjectInputs:
        if not isinstance(primary_labels, ObjectLabelValue) or not isinstance(
            secondary_labels, ObjectLabelValue
        ):
            raise TypeError(
                "IdentifyTertiaryObjects requires runtime-projected ObjectLabelValue inputs."
            )
        aligned_values, _adapters = SourceSpatialDomainAdapter.aligned_values(
            (primary_labels, secondary_labels)
        )
        primary_label_plane, secondary_label_plane = aligned_values
        primary_label_plane = np.asarray(primary_label_plane, dtype=np.int32)
        secondary_label_plane = np.asarray(secondary_label_plane, dtype=np.int32)
        if primary_label_plane.ndim != 2 or secondary_label_plane.ndim != 2:
            raise ValueError(
                "IdentifyTertiaryObjects requires runtime-projected 2-D label planes."
            )
        if primary_label_plane.shape != secondary_label_plane.shape:
            raise ValueError(
                f"Primary and secondary label shapes must match. Got {primary_label_plane.shape} vs {secondary_label_plane.shape}"
            )
        return cls(
            secondary_source=secondary_labels,
            primary_plane=TertiaryPrimaryMaskPlane(primary_label_plane),
            region_labels=TertiarySecondaryRegionPlane(secondary_label_plane),
        )

    def restore_secondary_labels(self, labels: np.ndarray) -> np.ndarray:
        """Return derived labels in the secondary object's native XY domain."""
        adapter = SourceSpatialDomainAdapter.for_value(self.secondary_source)
        if adapter is None:
            raise TypeError(
                "IdentifyTertiaryObjects requires a registered source-spatial "
                "adapter for its secondary object labels."
            )
        return np.asarray(
            adapter.extract_source_array(
                labels,
                spatial_axes_yx=adapter.spatial_axes_yx,
            )
        )


class TertiaryObjectSegmentation:
    """Load-bearing IdentifyTertiaryObjects segmentation policy."""

    def segment(
        self,
        inputs: TertiaryObjectInputs,
        *,
        shrink_primary: bool,
        outline_backend_provider: BackendProviderInput,
    ) -> np.ndarray:
        tertiary_labels = inputs.region_labels.initial_tertiary_labels()
        primary_mask = inputs.primary_plane.retained_secondary_mask(
            shrink_primary=shrink_primary,
            outline_backend_provider=outline_backend_provider,
        )
        tertiary_labels[~primary_mask] = 0
        return tertiary_labels

    def stats(
        self,
        inputs: TertiaryObjectInputs,
        tertiary_labels: np.ndarray,
        *,
        slice_index: int = 0,
    ) -> TertiaryObjectStats:
        object_count, mean_area = TertiaryObjectMeasurement(
            tertiary_labels
        ).positive_label_mean_area
        return TertiaryObjectStats(
            slice_index=slice_index,
            object_count=object_count,
            mean_area=float(mean_area),
            primary_parent_count=inputs.primary_plane.object_count,
            secondary_parent_count=inputs.region_labels.object_count,
        )


@numpy(contract=Pure2DContract)
@special_inputs("secondary_labels", "primary_labels")
def identify_tertiary_objects(
    image: np.ndarray,
    secondary_labels: ObjectLabelValue,
    primary_labels: ObjectLabelValue,
    shrink_primary: bool = True,
    outline_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> Tuple[
    np.ndarray,
    DirectedObjectRelationshipPayload,
    DirectedObjectRelationshipPayload,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
]:
    """Identify tertiary objects by subtracting primary labels from secondary labels.

    Args:
        secondary_labels: Outer object labels from which primary regions are
            subtracted to form tertiary objects.
        primary_labels: Inner object labels removed from each corresponding
            secondary object.
    """
    inputs = TertiaryObjectInputs.from_labels(primary_labels, secondary_labels)
    segmentation = TertiaryObjectSegmentation()
    tertiary_labels = segmentation.segment(
        inputs,
        shrink_primary=shrink_primary,
        outline_backend_provider=outline_backend_provider,
    )
    output_labels = inputs.restore_secondary_labels(tertiary_labels)
    tertiary_output = TertiaryObjectLabelOutput(
        inputs.secondary_source, output_labels
    ).value()
    return (
        image,
        object_label_parent_child_payload(inputs.region_labels.plane, tertiary_labels),
        object_label_parent_child_payload(
            inputs.primary_plane.plane,
            tertiary_labels,
            child_region_labels=inputs.region_labels.plane,
        ),
        DataclassMeasurementColumnarRows(
            (segmentation.stats(inputs, tertiary_labels),),
            row_type=TertiaryObjectStats,
        ),
        tertiary_output,
    )


@processing_prepare(identify_tertiary_objects)
def _prepare_identify_tertiary_objects() -> None:
    """Compile tertiary-object kernels before benchmarked execution."""
    image = np.zeros((32, 32), dtype=np.float32)
    primary = np.zeros((32, 32), dtype=np.int32)
    secondary = np.zeros((32, 32), dtype=np.int32)
    primary[10:20, 10:20] = 1
    secondary[6:24, 6:24] = 1
    identify_tertiary_objects.__wrapped__(
        image,
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=secondary),
            domain=ObjectLabelDomain(declared_object_ids=(1,)),
        ),
        ObjectLabelPayload(
            variant_data=ObjectLabelVariantData(labels=primary),
            domain=ObjectLabelDomain(declared_object_ids=(1,)),
        ),
        shrink_primary=True,
    )
