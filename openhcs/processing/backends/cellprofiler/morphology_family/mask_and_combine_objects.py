from __future__ import annotations

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.object_label_execution_modes import MatchImageStackLabels
from arraypipe.callable.processing_contracts import FlexibleContract, Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)
from arraypipe.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_object_lineage_declarations import ObjectLineageTransformContractModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.object_input_policies import ObjectLabelsInputBindingMixin
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    InputObjectsDomainBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
    optional_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)
from openhcs.processing.backends.cellprofiler.morphology_family.mask_objects_strategies import (
    MaskObjectsNumberingChoice,
    MaskObjectsOverlapHandling,
    MaskObjectsPlaneOperation,
    MaskObjectsStats,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_object_strategies import (
    CombineObjectsMethod,
    CombineObjectsStats,
    CombineObjectsStrategy,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import MaskObjectsOutputLabels
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


class CombineobjectsModule(
    ObjectLabelsInputBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "Combineobjects"
    function_name = "combineobjects"
    first_objects_setting = SettingNameFamily("Select initial object set")
    second_objects_setting = SettingNameFamily("Select object set to combine")
    output_objects_setting = SettingNameFamily("Name the combined object set")
    first_objects_binding = SettingToKeywordBinding.input(
        first_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="object_labels",
    )

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        return cls.first_objects_binding

    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting,
        ObjectLabelsArtifactType,
    )
    setting_bindings = (
        first_objects_binding,
        SettingToKeywordBinding.input(
            second_objects_setting,
            ObjectLabelsArtifactType,
            runtime_parameter_name="object_labels",
        ),
        output_objects_binding,
        SettingToKeywordBinding(
            "Select how to handle overlapping objects",
            "method",
            cellprofiler_enum_setting_parser(CombineObjectsMethod),
        ),
    )

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        binding,
        name,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
        output_position,
    ):
        """Use the declared initial object set as the combined-label domain."""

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
        del name, invocation_key, step_context, output_position
        (source_name,) = cls.artifact_names_for_binding(
            module,
            cls.first_objects_binding,
        )
        source = artifact_inputs.require_by_name_and_artifact_type(
            source_name,
            ObjectLabelsArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)


class MaskObjectsModule(
    InputObjectsDomainBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelDimensionObjectArtifactOutputModule,
    ObjectLineageTransformContractModule,
):
    module_name = "MaskObjects"
    function_name = "mask_objects"
    outline_retention_setting = "Retain outlines of the resulting objects?"
    outline_image_setting = "Name the outline image"
    input_objects_setting = SettingNameFamily(
        "Select the input objects", aliases=("Select objects to be masked",)
    )
    output_objects_setting = SettingNameFamily(
        "Name the output objects", aliases=("Name the masked objects",)
    )
    masking_image_setting = SettingNameFamily("Select the masking image")
    masking_objects_setting = SettingNameFamily("Select the masking object")
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting, ObjectLabelsArtifactType
    )
    masking_image_binding = SettingToKeywordBinding.input(
        masking_image_setting, ImageArtifactType, runtime_parameter_name="mask"
    )
    masking_objects_binding = SettingToKeywordBinding.input(
        masking_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="mask"
    )

    setting_bindings = (
        masking_image_binding,
        input_objects_binding,
        masking_objects_binding,
        output_objects_binding,
        SettingToKeywordBinding(
            "Handling of objects that are partially masked",
            "overlap_handling",
            cellprofiler_enum_setting_parser(MaskObjectsOverlapHandling),
        ),
        SettingToKeywordBinding(
            "Fraction of object that must overlap",
            "overlap_fraction",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Numbering of resulting objects",
            "numbering",
            cellprofiler_enum_setting_parser(MaskObjectsNumberingChoice),
        ),
        SettingToKeywordBinding(
            "Invert the mask?", "invert_mask", parse_cellprofiler_bool
        ),
    )
    ignored_settings = (
        "Mask using a region defined by other objects or by binary image",
        outline_retention_setting,
    )

    @classmethod
    def ignored_settings_for(
        cls, module: ModuleBlock
    ) -> tuple[str | SettingNameFamily, ...]:
        ignored = tuple(cls.ignored_settings)
        if cls.setting_value(module, cls.outline_retention_setting) == "No":
            return (*ignored, cls.outline_image_setting)
        return ignored

    @classmethod
    def _masking_artifact_names(cls, module):
        if module is None:
            return None, None
        masking_image = normalized_symbol_name(
            optional_setting_value(module, cls.masking_image_setting) or ""
        )
        masking_objects = normalized_symbol_name(
            optional_setting_value(module, cls.masking_objects_setting) or ""
        )
        if masking_image is not None and masking_objects is not None:
            raise ValueError(
                "MaskObjects cannot declare both masking image and object inputs."
            )
        return masking_image, masking_objects

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        masking_image, _ = cls._masking_artifact_names(module)
        _, masking_objects = cls._masking_artifact_names(module)
        return tuple(
            binding
            for binding in bindings
            if masking_image is not None or binding is not cls.masking_image_binding
            if masking_objects is not None or binding is not cls.masking_objects_binding
        )


@numpy_decorator(contract=FlexibleContract)
@object_label_input_execution_mode(MatchImageStackLabels)
@special_inputs("labels", "mask")
def mask_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    mask: np.ndarray | ObjectLabelValue,
    overlap_handling: MaskObjectsOverlapHandling = MaskObjectsOverlapHandling.MASK,
    overlap_fraction: float = 0.5,
    numbering: MaskObjectsNumberingChoice = MaskObjectsNumberingChoice.RENUMBER,
    invert_mask: bool = False,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
]:
    """Mask object labels while preserving OpenHCS object-label domain semantics.

    Args:
        labels: Source object labels whose regions are clipped, retained, or removed
            according to the overlap policy.
        mask: Binary image or object-label mask selecting the spatial region used
            to evaluate each source object.
    """
    relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type(
        backend_provider=relationship_backend_provider
    )
    operation = MaskObjectsPlaneOperation(
        overlap_handling=overlap_handling,
        overlap_fraction=overlap_fraction,
        numbering=numbering,
        invert_mask=invert_mask,
        relationship_backend=relationship_backend,
    )
    stack_slice_count = ImagePayload.of(labels).object_label_runtime_slice_plane_count()
    if stack_slice_count is not None:
        (label_stack, mask_stack), stack_adapters = (
            SourceSpatialDomainAdapter.aligned_values((labels, mask))
        )
        SourceSpatialDomainAdapter.require_plane_stacks(
            (label_stack, mask_stack),
            stack_slice_count,
            context="Plane-scoped object-label mask alignment",
        )
        plane_results = tuple(
            operation.apply(
                label_stack[slice_index],
                mask_stack[slice_index],
                slice_index=slice_index,
            )
            for slice_index in range(stack_slice_count)
        )
        label_adapter = stack_adapters[0]
        masked_stack = label_adapter.extract_source_array(
            np.stack([result.labels for result in plane_results], axis=0),
            spatial_axes_yx=label_adapter.spatial_axes_yx,
        )
        if not isinstance(labels, ObjectLabelValue):
            raise TypeError(
                "Runtime-slice MaskObjects labels require an ObjectLabelValue."
            )
        source_domain = labels.object_label_domain()
        masked_payload = object_label_value_with_dense_labels(
            labels,
            masked_stack,
            domain_declaration=source_domain.scope.present_ids_domain_declaration(
                labels
            ),
        )
        relationships = DirectedObjectRelationshipPayload(
            source_ids=tuple(
                parent_id
                for result in plane_results
                for parent_id in result.relationships.source_ids
            ),
            target_ids=tuple(
                child_id
                for result in plane_results
                for child_id in result.relationships.target_ids
            ),
            slice_indices=tuple(
                slice_index
                for slice_index, result in enumerate(plane_results)
                for _child_id in result.relationships.target_ids
            ),
            slice_count=stack_slice_count,
        )
        return (
            image,
            DataclassMeasurementColumnarRows(
                tuple(result.stats for result in plane_results),
                row_type=MaskObjectsStats,
            ),
            masked_payload,
            relationships,
        )
    result = operation.apply(labels, mask)
    if not isinstance(labels, ObjectLabelValue):
        raise TypeError("MaskObjects labels require an ObjectLabelValue.")
    masked_labels = MaskObjectsOutputLabels(labels, result.labels).value()
    return (
        image,
        DataclassMeasurementColumnarRows(
            (result.stats,),
            row_type=MaskObjectsStats,
        ),
        masked_labels,
        result.relationships,
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("object_labels")
def combineobjects(
    image: np.ndarray,
    object_labels: tuple[ObjectLabelValue, ...],
    method: CombineObjectsMethod = CombineObjectsMethod.MERGE,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Combine objects from two label images using CellProfiler policies.

    Args:
        object_labels: Exactly two object-label inputs, ordered as the base labels
            and the incoming labels interpreted by ``method``.
    """
    if len(object_labels) != 2:
        raise ValueError(
            f"CombineObjects requires exactly two object-label inputs, got {len(object_labels)}."
        )
    labels_x, labels_y = (
        object_label_dense_array(value, dtype=np.int32) for value in object_labels
    )
    stats, combined_labels = CombineObjectsStrategy.for_method(method).result(
        labels_x, labels_y
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=CombineObjectsStats),
        object_label_value_with_dense_labels(object_labels[0], combined_labels),
    )
