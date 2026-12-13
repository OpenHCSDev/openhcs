from __future__ import annotations

import time
from collections.abc import Callable

import numpy as np
from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.relations import GroupLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.object_label_execution_modes import FullStackLabels
from arraypipe.callable.processing_contracts import Pure2DContract, Pure3DContract
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.object_labels.object_label_domain_strategies import ObjectLabelIdDomainStrategy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.relationship_payload_strategies import (
    object_label_identity_lineage_payload,
    object_label_parent_child_payload,
)
from arraypipe.object_labels.runtime_object_label_domains import (
    ExplicitObjectLabelDomainDeclaration,
    ObjectLabelDomain,
    PresentObjectLabelIdsDomainDeclaration,
)
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing

from openhcs.interop.cellprofiler.cellprofiler_literals import cellprofiler_enum_from_literal
from openhcs.interop.cellprofiler.module_structuring_element_settings import StructuringElementSettingsModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.output_contexts import InputObjectLabelWithoutParentImageOutputSourceContextPolicyMixin
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    required_setting_value,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_object_strategies import MidpointPreservationPolicy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_strategies import (
    ResizeObjectsMethod,
    ResizeObjectsRequest,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology import runtime_profiler
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_module_bases import ObjectLineageTransformModule
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import (
    ErosionStats,
    ResizeObjects3DStats,
    ResizeObjectsStats,
    resize_object_labels_nearest,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
    adapt_structuring_element_rank,
    build_structuring_element,
)


class ErodeObjectsModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    ObjectLineageTransformModule,
    StructuringElementSettingsModule,
):
    module_name = "ErodeObjects"
    function_name = "erode_objects"
    setting_bindings = (
        SettingToKeywordBinding(
            "Prevent object removal", "preserve_midpoints", parse_cellprofiler_bool
        ),
        SettingToKeywordBinding(
            "Relabel resulting objects", "relabel_objects", parse_cellprofiler_bool
        ),
    )


class ResizeObjectsModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    InputObjectLabelWithoutParentImageOutputSourceContextPolicyMixin,
    ObjectLineageTransformModule,
):
    module_name = "ResizeObjects"
    function_name = "resize_objects"
    function_variants = ("resize_objects_3d",)
    desired_dimensions_image_setting = SettingNameFamily(
        "Select the image with the desired dimensions"
    )
    method_setting = SettingNameFamily("Method")
    factor_z_setting = SettingNameFamily("Z Factor")
    planes_setting = SettingNameFamily("Planes (Z)")
    volumetric_settings = (factor_z_setting, planes_setting)
    ignored_settings = (desired_dimensions_image_setting,)
    setting_bindings = (
        SettingToKeywordBinding(
            "Method", "method", normalize_cellprofiler_setting_name
        ),
        SettingToKeywordBinding("X Factor", "factor_x", parse_cellprofiler_float),
        SettingToKeywordBinding("Y Factor", "factor_y", parse_cellprofiler_float),
        SettingToKeywordBinding(factor_z_setting, "factor_z", parse_cellprofiler_float),
        SettingToKeywordBinding("Width (X)", "width", parse_cellprofiler_int),
        SettingToKeywordBinding("Height (Y)", "height", parse_cellprofiler_int),
        SettingToKeywordBinding(planes_setting, "planes", parse_cellprofiler_int),
    )

    @classmethod
    def uses_volumetric_resize(cls, module: ModuleBlock) -> bool:
        """Return whether this declaration changes the input label-stack depth."""

        return any(
            setting_values(module, setting) for setting in cls.volumetric_settings
        )

    @classmethod
    def changes_stack_depth(cls, module: ModuleBlock) -> bool:
        """Return whether the declared resize changes the object stack depth."""

        method = cellprofiler_enum_from_literal(
            ResizeObjectsMethod,
            required_setting_value(module, cls.method_setting),
        )
        if method is ResizeObjectsMethod.DIMENSIONS:
            return True
        return (
            parse_cellprofiler_float(
                required_setting_value(module, cls.factor_z_setting)
            )
            != 1.0
        )

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del contract, source_bindings
        function_name = (
            cls.function_variants[0]
            if cls.uses_volumetric_resize(module)
            else str(cls.function_name)
        )
        return cls.require_callable(function_name)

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
        inherited = super().artifact_output_relations(
            module,
            binding=binding,
            name=name,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
            output_position=output_position,
        )
        if not cls.uses_volumetric_resize(module) or not cls.changes_stack_depth(
            module
        ):
            return inherited
        (source_name,) = cls.artifact_names_for_binding(
            module,
            cls.input_objects_binding,
        )
        source = artifact_inputs.require_by_name_and_artifact_type(
            source_name,
            ObjectLabelsArtifactType,
        )
        return (GroupLineageSourceRelation(source=source.ref()),)


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def erode_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 1,
    preserve_midpoints: bool = True,
    relabel_objects: bool = False,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
]:
    """Erode CellProfiler object labels while preserving optional midpoints.

    Args:
        labels: Two-dimensional object labels to erode while retaining or relabeling
            IDs according to the midpoint settings.
    """
    from skimage.measure import label as relabel

    total_started_at = time.perf_counter()
    source_labels = labels
    labels = object_label_dense_array(source_labels, dtype=np.int32)
    footprint = adapt_structuring_element_rank(
        build_structuring_element(structuring_element, size), labels.ndim
    )
    phase_started_at = time.perf_counter()
    input_labels = ObjectLabelIdDomainStrategy.for_value(labels).present_ids(labels)
    input_count = len(input_labels)
    runtime_profiler.log(
        "erode_objects_input_labels", time.perf_counter() - phase_started_at
    )
    phase_started_at = time.perf_counter()
    eroded = MorphologyBackendStrategy.for_memory_type().erode_labeled_objects(
        labels, footprint
    )
    runtime_profiler.log(
        "erode_objects_backend", time.perf_counter() - phase_started_at
    )
    eroded_labels = ObjectLabelIdDomainStrategy.for_value(eroded).present_ids(eroded)
    if preserve_midpoints:
        phase_started_at = time.perf_counter()
        missing_labels = np.setdiff1d(
            np.asarray(input_labels, dtype=np.int64),
            np.asarray(eroded_labels, dtype=np.int64),
            assume_unique=True,
        )
        preservation = MidpointPreservationPolicy.for_footprint(footprint)
        eroded = preservation.preserve_missing_labels(labels, eroded, missing_labels)
        runtime_profiler.log(
            "erode_objects_preserve_midpoints",
            time.perf_counter() - phase_started_at,
            missing=len(missing_labels),
            policy=type(preservation).__name__,
        )
        output_labels = input_labels
    else:
        output_labels = eroded_labels
    if relabel_objects:
        phase_started_at = time.perf_counter()
        eroded = relabel(eroded > 0).astype(labels.dtype)
        output_labels = tuple(range(1, int(eroded.max()) + 1))
        runtime_profiler.log(
            "erode_objects_relabel", time.perf_counter() - phase_started_at
        )
    output_count = len(output_labels)
    stats = ErosionStats(
        slice_index=0,
        input_object_count=input_count,
        output_object_count=output_count,
        objects_removed=input_count - output_count,
    )
    phase_started_at = time.perf_counter()
    eroded_value = object_label_value_with_dense_labels(
        source_labels,
        eroded,
        domain_declaration=ExplicitObjectLabelDomainDeclaration(
            ObjectLabelDomain(declared_object_ids=output_labels)
        ),
    )
    if relabel_objects:
        relationship = object_label_parent_child_payload(source_labels, eroded_value)
    else:
        relationship = object_label_identity_lineage_payload(
            source_labels, eroded_value
        )
    runtime_profiler.log(
        "erode_objects_lineage", time.perf_counter() - phase_started_at
    )
    runtime_profiler.log(
        "erode_objects_total", time.perf_counter() - total_started_at
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=ErosionStats),
        eroded_value,
        relationship,
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def resize_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    method: ResizeObjectsMethod = ResizeObjectsMethod.FACTOR,
    factor_x: float = 0.25,
    factor_y: float = 0.25,
    factor_z: float = 1.0,
    width: int = 100,
    height: int = 100,
    planes: int = 10,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
]:
    """Resize object labels by CellProfiler nearest-neighbor label semantics.

    Args:
        labels: Two-dimensional object labels to resample by factors or an explicit
            output width and height.
    """
    source_labels = labels
    labels = object_label_dense_array(source_labels, dtype=np.int32)
    original_shape = labels.shape
    request = ResizeObjectsRequest.from_options(
        labels,
        method=method,
        factor_x=factor_x,
        factor_y=factor_y,
        factor_z=factor_z,
        width=width,
        height=height,
        planes=planes,
    )
    resized_labels = resize_object_labels_nearest(labels, request.zoom_factors())
    unique_labels = np.unique(resized_labels)
    object_count = len(unique_labels[unique_labels > 0])
    stats = ResizeObjectsStats(
        slice_index=0,
        original_height=original_shape[-2],
        original_width=original_shape[-1],
        new_height=resized_labels.shape[-2],
        new_width=resized_labels.shape[-1],
        object_count=object_count,
    )
    output_labels = object_label_value_with_dense_labels(
        source_labels,
        resized_labels,
        domain_declaration=PresentObjectLabelIdsDomainDeclaration(),
        source_spatial_domain=(
            source_labels.object_label_source_spatial_domain().with_spatial_resize(
                resized_labels.shape[-2:]
            )
        ),
    )
    output_labels = output_labels.with_variants(
        output_labels.variant_data,
        parent_image_source_voxel_spacing=SourceVoxelSpacing(),
    )
    relationship = object_label_identity_lineage_payload(source_labels, output_labels)
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=ResizeObjectsStats),
        output_labels,
        relationship,
    )


@numpy_decorator(contract=Pure3DContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs("labels")
def resize_objects_3d(
    image: np.ndarray,
    labels: ObjectLabelValue,
    method: ResizeObjectsMethod = ResizeObjectsMethod.FACTOR,
    factor_x: float = 0.25,
    factor_y: float = 0.25,
    factor_z: float = 0.25,
    width: int = 100,
    height: int = 100,
    planes: int = 10,
) -> tuple[
    np.ndarray,
    DataclassMeasurementColumnarRows,
    ObjectLabelValue,
    DirectedObjectRelationshipPayload,
]:
    """Resize 3D object labels by CellProfiler nearest-neighbor semantics.

    Args:
        labels: Three-dimensional object-label volume to resample by factors or an
            explicit plane, height, and width shape.
    """
    source_labels = labels
    labels = object_label_dense_array(source_labels, dtype=np.int32)
    original_shape = labels.shape
    request = ResizeObjectsRequest.from_options(
        labels,
        method=method,
        factor_x=factor_x,
        factor_y=factor_y,
        factor_z=factor_z,
        width=width,
        height=height,
        planes=planes,
    )
    resized_labels = resize_object_labels_nearest(labels, request.zoom_factors())
    output_ids = ObjectLabelIdDomainStrategy.for_value(resized_labels).present_ids(
        resized_labels
    )
    object_count = len(output_ids)
    stats = ResizeObjects3DStats(
        slice_index=0,
        original_depth=original_shape[0],
        original_height=original_shape[1],
        original_width=original_shape[2],
        new_depth=resized_labels.shape[0],
        new_height=resized_labels.shape[1],
        new_width=resized_labels.shape[2],
        object_count=object_count,
    )
    output_labels = object_label_value_with_dense_labels(
        source_labels,
        resized_labels,
        domain_declaration=ExplicitObjectLabelDomainDeclaration(
            ObjectLabelDomain(declared_object_ids=output_ids)
        ),
        source_spatial_domain=(
            source_labels.object_label_source_spatial_domain().with_spatial_resize(
                resized_labels.shape[-2:]
            )
        ),
    )
    output_labels = output_labels.with_variants(
        output_labels.variant_data,
        parent_image_source_voxel_spacing=SourceVoxelSpacing(),
    )
    relationship = object_label_identity_lineage_payload(source_labels, output_labels)
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=ResizeObjects3DStats),
        output_labels,
        relationship,
    )
