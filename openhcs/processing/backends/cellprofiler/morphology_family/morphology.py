"""Morphology backend strategies for CellProfiler-compatible processing.

This module is the OpenHCS processing-backend seam for CellProfiler-compatible
semantics.  The default implementation is independent NumPy/SciPy/skimage code;
the optional Centrosome provider is allowed for matching legacy morphology
behavior when explicitly requested.
"""
from __future__ import annotations
from openhcs.core.callable.callable_decorators import runtime_image_execution_mode
from openhcs.core.callable.object_label_execution_modes import (
    FullStackLabels,
    MatchImageStackLabels,
)
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.interop.cellprofiler.module_declarations import ValidatedHighConfidenceModule

from collections.abc import Callable
import numpy as np
from openhcs.core.payload.aligned_image_payload import FullStackExecution
from openhcs.core.payload.runtime_profile import RuntimeProfiler
from openhcs.core.artifacts.kinds import ImageArtifactType, ObjectLabelsArtifactType
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.relations import (
    GroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.config.pipeline_config import StepSourceBindingsConfig
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import (
    ObjectLabelDrivenPrimaryImageInputPolicy,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    LabelsObjectInputPolicy,
    ObjectLabelsInputBindingMixin,
)
from openhcs.interop.cellprofiler.runtime.output_contexts import (
    InputObjectLabelWithoutParentImageOutputSourceContextPolicyMixin,
)
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
    ObjectLineageTransformContractModule,
    PlaneRuntimeArtifactModule,
)
from openhcs.interop.cellprofiler.module_structuring_element_settings import (
    StructuringElementSettingBinding,
    StructuringElementSettingsModule,
)
from openhcs.interop.cellprofiler.setting_names import (
    normalized_symbol_name,
    optional_setting_value,
    required_setting_value,
    setting_values,
)
from openhcs.interop.cellprofiler.cellprofiler_literals import (
    cellprofiler_enum_from_literal,
)

from openhcs.core.callable.callable_contract import CallableContract
from openhcs.interop.cellprofiler.parser import ModuleBlock
import logging
import time
from typing import ClassVar
from arraybridge.types import MemoryType
from openhcs.core.memory.decorators import numpy as numpy_decorator
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.core.pipeline.function_contracts import (object_label_input_execution_mode, special_inputs)
from openhcs.core.object_labels.runtime_object_label_domains import (
    DenseObjectLabelConsecutiveRelabelingStrategy,
    ExplicitObjectLabelDomainDeclaration,
    ObjectLabelDomain,
    ObjectLabelIdDomainStrategy,
    PresentObjectLabelIdsDomainDeclaration,
)
from openhcs.core.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    object_label_identity_lineage_payload,
    object_label_parent_child_payload,
)
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.object_labels.runtime_object_labels import (
    object_label_value_with_dense_labels,
)
from openhcs.core.source.source_metadata import SourceVoxelSpacing
from openhcs.core.source.source_spatial_domain import SourceSpatialDomainAdapter
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import (
    CentroidStats,
    DilationStats,
    DilationStats3D,
    ErosionStats,
    ExpandOrShrinkObjectsKernelPreparation,
    MaskObjectsOutputLabels,
    ResizeObjects3DStats,
    ResizeObjectsStats,
    resize_object_labels_nearest,
)
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
    adapt_structuring_element_rank,
    build_structuring_element,
)
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
    CellProfilerBackendProvider,
)
from openhcs.processing.backends.analysis.region_properties import (
    LabelRegionPropertiesBackendStrategy,
)
from arraybridge import SliceBySliceRuntimeParameter
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    Pure2DContract,
    Pure3DContract,
)
MORPHOLOGY_STRATEGY_REGISTRY_KEY = "strategy_label"
logger = logging.getLogger(__name__)
runtime_profiler = RuntimeProfiler(logger)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_strategies import (
    CombineObjectsMethod,
    CombineObjectsStats,
    CombineObjectsStrategy,
    ExpandShrinkMode,
    ExpandShrinkOperationStrategy,
    FillMode,
    FillObjectsModeStrategy,
    FillObjectsRequest,
    HoleRemovalDiameterPolicy,
    MaskObjectsNumberingChoice,
    MaskObjectsOverlapHandling,
    MaskObjectsPlaneOperation,
    MaskObjectsStats,
    MidpointPreservationPolicy,
    MorphOperation,
    MorphOperationRequest,
    MorphOperationStrategy,
    RepeatMode,
    RepeatModeStrategy,
    ResizeObjectsMethod,
    ResizeObjectsRequest,
    SplitOrMergeConvexHull,
    SplitOrMergeIntensityMethod,
    SplitOrMergeMergeMethod,
    SplitOrMergeMergeMethodStrategy,
    SplitOrMergeOperation,
    SplitOrMergeOutputObjectType,
    SplitOrMergeRequest,
    _execute_split_or_merge_objects,
    _morph_image_payload,
    _morph_image_pixels,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy


class FillObjectConvexHullStrategy(FillObjectsModeStrategy):
    """Replace each object support with its convex hull."""

    mode = FillMode.CONVEX_HULL

    def fill(self, request: FillObjectsRequest) -> np.ndarray:
        filled_labels = np.zeros_like(request.label_array)
        morphology = MorphologyBackendStrategy.for_callable(
            fill_objects, backend_provider=request.morphology_backend_provider
        )
        region_props = (
            LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
                request.label_array
            )
        )
        for index, label_id in enumerate(region_props.label):
            label_int = int(label_id)
            obj_mask = request.label_array == label_int
            minr = int(region_props.bbox_min_y[index])
            minc = int(region_props.bbox_min_x[index])
            maxr = int(region_props.bbox_max_y[index])
            maxc = int(region_props.bbox_max_x[index])
            obj_crop = obj_mask[minr:maxr, minc:maxc]
            if obj_crop.sum() > 2:
                hull = morphology.convex_hull_image(obj_crop)
                filled_labels[minr:maxr, minc:maxc][hull] = label_int
            else:
                filled_labels[obj_mask] = label_int
        return filled_labels


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def closing(
    image: ImagePayload,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    morphology_backend_provider: BackendProviderInput = CellProfilerBackendProvider.NATIVE,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply CellProfiler-compatible grayscale closing to an image plane."""
    morphology = MorphologyBackendStrategy.for_callable(
        closing, backend_provider=morphology_backend_provider
    )
    return _morph_image_payload(
        image,
        structuring_element,
        size,
        morphology.grayscale_closing,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def opening(
    image: ImagePayload,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    morphology_backend_provider: BackendProviderInput = CellProfilerBackendProvider.NATIVE,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply CellProfiler-compatible grayscale opening to an image plane."""
    morphology = MorphologyBackendStrategy.for_callable(
        opening, backend_provider=morphology_backend_provider
    )
    return _morph_image_payload(
        image,
        structuring_element,
        size,
        morphology.grayscale_opening,
    )


class ParentSplitOrMergeMergeMethodStrategy(SplitOrMergeMergeMethodStrategy):
    method = SplitOrMergeMergeMethod.PER_PARENT

    def merge(self, request: SplitOrMergeRequest) -> np.ndarray:
        parent_labels = request.require_parent_labels()
        from skimage.measure import regionprops

        output_labels = np.zeros_like(request.labels)
        for prop in regionprops(request.labels):
            child_mask = request.labels == prop.label
            parent_values = parent_labels[child_mask]
            parent_values = parent_values[parent_values > 0]
            if len(parent_values) > 0:
                output_labels[child_mask] = np.bincount(parent_values).argmax()
            else:
                output_labels[child_mask] = prop.label
        if request.output_object_type == SplitOrMergeOutputObjectType.CONVEX_HULL:
            output_labels = SplitOrMergeConvexHull().labels(
                output_labels,
                MorphologyBackendStrategy.for_callable(
                    split_or_merge_objects,
                    backend_provider=request.morphology_backend_provider,
                ),
            )
        return DenseObjectLabelConsecutiveRelabelingStrategy.for_labels(
            output_labels
        ).relabel(output_labels)


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def split_or_merge_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    operation: SplitOrMergeOperation = SplitOrMergeOperation.MERGE,
    merge_method: SplitOrMergeMergeMethod = SplitOrMergeMergeMethod.DISTANCE,
    output_object_type: SplitOrMergeOutputObjectType = SplitOrMergeOutputObjectType.DISCONNECTED,
    distance_threshold: int = 0,
    use_guide_image: bool = False,
    minimum_intensity_fraction: float = 0.9,
    intensity_method: SplitOrMergeIntensityMethod = SplitOrMergeIntensityMethod.CENTROIDS,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Split objects or merge them by distance without a guide image.

    Args:
        labels: Object-label plane to split into connected regions or merge by the
            configured distance policy.
    """
    return _execute_split_or_merge_objects(
        image,
        labels,
        operation=operation,
        merge_method=merge_method,
        output_object_type=output_object_type,
        distance_threshold=distance_threshold,
        use_guide_image=use_guide_image,
        minimum_intensity_fraction=minimum_intensity_fraction,
        intensity_method=intensity_method,
        parent_labels=None,
        morphology_backend_provider=morphology_backend_provider,
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def fill_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    mode: FillMode = FillMode.HOLES,
    diameter: float = 64.0,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> ObjectLabelValue:
    """Fill object holes or replace objects with convex hull labels.

    Args:
        labels: Object-label plane whose internal holes or concavities are filled.
        mode: Fill holes up to the diameter threshold or replace each object with
            its convex hull.
        diameter: Maximum hole diameter in pixels for ``holes`` mode; converted to
            a circular area threshold.
    """
    label_array = object_label_dense_array(labels, dtype=np.int32)
    if label_array.max() == 0:
        return object_label_value_with_dense_labels(labels, label_array.copy())
    filled_labels = FillObjectsModeStrategy.for_mode(mode).fill(
        FillObjectsRequest(
            image=image,
            label_array=label_array,
            diameter=diameter,
            morphology_backend_provider=morphology_backend_provider,
        )
    )
    return object_label_value_with_dense_labels(
        labels,
        filled_labels.astype(label_array.dtype, copy=False),
    )


class ImageStructuringElementModule(
    StructuringElementSettingsModule,
):
    """Shared declaration for image morphology modules with one image output."""

    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        setting = cls.declared_structuring_element_setting(module)
        footprint = build_structuring_element(
            setting.structuring_element,
            setting.size,
        )
        return BoundModuleSettings(
            {
                **bound.kwargs,
                SliceBySliceRuntimeParameter.require_parameter_name(): (
                    footprint.ndim == 2
                ),
            },
            bound.unmapped_kwargs,
            bound.setting_coverage,
        )


class ClosingModule(ValidatedHighConfidenceModule, ImageStructuringElementModule):
    module_name = "Closing"
    function_name = "closing"


class ObjectTransformContractModule(
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    PlaneRuntimeArtifactModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
):
    """Shared declaration for object modules that emit measurements plus objects."""

    input_objects_setting = SettingNameFamily(
        "Select the input objects",
        aliases=("Select the input object", "Select objects to be masked"),
    )
    output_objects_setting = SettingNameFamily(
        "Name the output objects",
        aliases=("Name the output object", "Name the masked objects"),
    )
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting,
        ObjectLabelsArtifactType,
    )
    setting_bindings = (
        input_objects_binding,
        output_objects_binding,
    )


class ObjectLineageTransformModule(ObjectLineageTransformContractModule):
    """Shared declaration for object transforms that also emit parent-child lineage."""

    input_objects_setting = SettingNameFamily(
        "Select the input object", aliases=("Select the input objects",)
    )
    output_objects_setting = SettingNameFamily(
        "Name the output object", aliases=("Name the output objects",)
    )
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting,
        ObjectLabelsArtifactType,
    )
    setting_bindings = (
        input_objects_binding,
        output_objects_binding,
    )


class CombineobjectsModule(
    ValidatedHighConfidenceModule,
    ObjectLabelsInputBindingMixin,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    PlaneRuntimeArtifactModule,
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


class DilateImageModule(ValidatedHighConfidenceModule, ImageStructuringElementModule):
    module_name = "DilateImage"
    function_name = "dilate_image"
    aliases = ("Dilation",)


class ZStackFunctionVariantModule:
    """Select the declared volumetric callable for a source Z stack."""

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del module, contract
        function_name = (
            cls.function_variants[0]
            if any(
                axis.is_stack_axis()
                for axis in source_bindings.source_stack_components
            )
            else str(cls.function_name)
        )
        return cls.require_callable(function_name)


class DilateObjectsModule(
    ValidatedHighConfidenceModule, ZStackFunctionVariantModule,
    ObjectTransformContractModule,
    StructuringElementSettingsModule,
):
    module_name = "DilateObjects"
    function_name = "dilate_objects"
    function_variants = ("dilate_objects_3d",)
    structuring_element_binding = StructuringElementSettingBinding(
        shape_keyword="structuring_element_shape",
        size_keyword="structuring_element_size",
    )


class ErodeImageModule(ValidatedHighConfidenceModule, ImageStructuringElementModule):
    module_name = "ErodeImage"
    function_name = "erode_image"
    aliases = ("Erosion",)


class ErodeObjectsModule(
    ValidatedHighConfidenceModule, ObjectLabelDrivenPrimaryImageInputPolicy,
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


class ExpandOrShrinkObjectsModule(
    ValidatedHighConfidenceModule, LabelDimensionObjectArtifactOutputModule,
    ObjectTransformContractModule,
):
    module_name = "ExpandOrShrinkObjects"
    function_name = "expand_or_shrink_objects"
    input_objects_setting = SettingNameFamily("Select the input objects")
    output_objects_setting = SettingNameFamily("Name the output objects")
    setting_bindings = (
        SettingToKeywordBinding(
            "Select the operation",
            "mode",
            lambda value: (
                ExpandShrinkOperationStrategy.mode_for_cellprofiler_operation(
                    value
                ).value
            ),
        ),
        SettingToKeywordBinding(
            "Number of pixels by which to expand or shrink",
            "iterations",
            parse_cellprofiler_int,
        ),
        SettingToKeywordBinding(
            "Fill holes in objects so that all objects shrink to a single point?",
            "fill_holes",
            parse_cellprofiler_bool,
        ),
    )


class MaskObjectsModule(
    ValidatedHighConfidenceModule, ObjectLabelDrivenPrimaryImageInputPolicy,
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

    @classmethod
    def primary_image_domain_input_binding(cls) -> SettingToKeywordBinding:
        """Use the objects being masked, not the masking object, as the domain."""

        return cls.input_objects_binding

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


class OpeningModule(ValidatedHighConfidenceModule, ImageStructuringElementModule):
    module_name = "Opening"
    function_name = "opening"


class RemoveHolesModule(
    ValidatedHighConfidenceModule, ZStackFunctionVariantModule,
    CellProfilerModule,
):
    module_name = "RemoveHoles"
    function_name = "remove_holes"
    function_variants = ("remove_holes_3d",)
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
        SettingToKeywordBinding(
            "Size of holes to fill", "diameter", parse_cellprofiler_float
        ),
    )


class ResizeObjectsModule(
    ValidatedHighConfidenceModule, ObjectLabelDrivenPrimaryImageInputPolicy,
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


def apply_morph_operation(
    image: np.ndarray,
    operation: MorphOperation = MorphOperation.THIN,
    repeat_mode: RepeatMode = RepeatMode.ONCE,
    custom_repeats: int = 2,
    rescale_values: bool = True,
    line_length: int = 3,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    memory_type: MemoryType = MemoryType.NUMPY,
) -> np.ndarray:
    """Apply one CellProfiler Morph operation through registered backend policies."""
    iterations = RepeatModeStrategy.for_enum_member(repeat_mode).repeat_count(
        custom_repeats
    )
    return MorphOperationStrategy.for_enum_member(operation).apply(
        MorphOperationRequest(
            image=image,
            iterations=iterations,
            rescale_values=rescale_values,
            line_length=line_length,
            backend_provider=morphology_backend_provider,
            memory_type=memory_type,
        )
    )


@numpy_decorator(contract=Pure2DContract)
def morph(
    image: np.ndarray,
    operation: MorphOperation = MorphOperation.THIN,
    repeat_mode: RepeatMode = RepeatMode.ONCE,
    custom_repeats: int = 2,
    rescale_values: bool = True,
    line_length: int = 3,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> np.ndarray:
    """Decorated CellProfiler Morph entrypoint backed by registered strategies.

    Args:
        operation: Morphological operation to apply to the binary foreground.
        repeat_mode: Iteration policy: once, a bounded 10,000-pass approximation
            of ``forever``, or ``custom``.
        custom_repeats: Number of passes used when ``repeat_mode`` is ``custom``.
        rescale_values: Normalize the distance-transform result to 0..1 when using
            the ``distance`` operation.
        line_length: Structuring-line length in pixels for the ``openlines``
            operation.
    """
    return apply_morph_operation(
        image=image,
        operation=operation,
        repeat_mode=repeat_mode,
        custom_repeats=custom_repeats,
        rescale_values=rescale_values,
        line_length=line_length,
        morphology_backend_provider=morphology_backend_provider,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def dilate_image(
    image: np.ndarray,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply grayscale dilation to an image plane."""
    from skimage.morphology import dilation

    dilated = _morph_image_pixels(
        image,
        structuring_element,
        size,
        lambda spatial_image, footprint: dilation(spatial_image, footprint),
    )
    return dilated.astype(image.dtype)


@runtime_image_execution_mode(FullStackExecution)
@numpy_decorator(contract=FlexibleContract)
def erode_image(
    image: np.ndarray,
    structuring_element: StructuringElementInput = StructuringElement.DISK,
    size: StructuringElementSize = 3,
    *,
    slice_by_slice: bool = True,
) -> np.ndarray:
    """Apply grayscale erosion to an image plane."""
    from skimage.morphology import erosion

    eroded = _morph_image_pixels(
        image,
        structuring_element,
        size,
        lambda spatial_image, footprint: erosion(spatial_image, footprint),
    )
    return eroded.astype(image.dtype, copy=False)


@numpy_decorator(contract=Pure2DContract)
def remove_holes(image: np.ndarray, diameter: float = 1.0) -> np.ndarray:
    """Fill binary holes smaller than the CellProfiler diameter threshold."""
    return HoleRemovalDiameterPolicy(diameter=diameter, volumetric=False).apply(image)


@numpy_decorator(contract=Pure3DContract)
def remove_holes_3d(image: np.ndarray, diameter: float = 1.0) -> np.ndarray:
    """Fill volumetric holes smaller than the CellProfiler diameter threshold."""
    return HoleRemovalDiameterPolicy(diameter=diameter, volumetric=True).apply(image)


@numpy_decorator(contract=Pure2DContract)
def morphological_skeleton_2d(image: np.ndarray) -> np.ndarray:
    """Compute the 2-D morphological skeleton of a binary image."""
    from skimage.morphology import skeletonize

    return skeletonize(image > 0).astype(np.float32)


@numpy_decorator(contract=Pure3DContract)
def morphological_skeleton_3d(image: np.ndarray) -> np.ndarray:
    """Compute the 3-D morphological skeleton of a binary volume."""
    from skimage.morphology import skeletonize_3d

    return skeletonize_3d(image > 0).astype(np.float32)


@numpy_decorator(contract=Pure2DContract)
def morphologicalskeleton(image: np.ndarray) -> np.ndarray:
    """Compute CellProfiler MorphologicalSkeleton on one image plane."""
    from skimage.morphology import skeletonize

    return skeletonize(image > 0).astype(np.float32)


def prepare_expand_or_shrink_objects() -> None:
    """Prepare the kernels through their declared registry obligation."""
    ExpandOrShrinkObjectsKernelPreparation().execute()


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def expand_or_shrink_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    mode: ExpandShrinkMode = ExpandShrinkMode.EXPAND_DEFINED_PIXELS,
    iterations: int = 1,
    fill_holes: bool = True,
) -> tuple[object, MeasurementSparseColumnarRows, ObjectLabelValue]:
    """Expand or shrink labeled objects using CellProfiler-compatible semantics.

    Args:
        labels: Object-label plane whose regions are expanded, shrunk, skeletonized,
            or reduced to points according to ``mode``.
    """
    labels_int = object_label_dense_array(labels, dtype=np.int32)
    operation = ExpandShrinkOperationStrategy.for_mode(mode)
    result_labels = operation.apply(
        labels_int, iterations=iterations, fill_holes=fill_holes
    )
    return (
        image,
        MeasurementSparseColumnarRows.from_rows((), fields=()),
        object_label_value_with_dense_labels(
            labels,
            result_labels.astype(np.int32, copy=False),
        ),
    )


expand_or_shrink_objects.__openhcs_prepare__ = prepare_expand_or_shrink_objects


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


from openhcs._registry import KeyedAutoRegistry


class SplitOrMergeInputTopology(KeyedAutoRegistry, registry_key="function_name"):
    """Exact public callable ABI selected by SplitOrMergeObjects settings.

    Each topology is a subclass keyed by the function it runs.
    """

    __registry__: ClassVar[dict[str, type[SplitOrMergeInputTopology]]] = {}

    @classmethod
    def active_bindings_for_module(
        cls,
        bindings: tuple[object, ...],
        *,
        guide_image_binding: object,
        parent_objects_binding: object,
    ) -> tuple[object, ...]:
        """Filter declared module artifact bindings to those active for this topology."""
        return tuple(
            binding
            for binding in bindings
            if binding is not guide_image_binding
            and binding is not parent_objects_binding
        )

    @staticmethod
    def from_values(
        *,
        operation: SplitOrMergeOperation,
        merge_method: SplitOrMergeMergeMethod,
        use_guide_image: bool,
    ) -> type[SplitOrMergeInputTopology]:
        if operation.is_split:
            return SplitOrMergeLabelsOnly
        if merge_method is SplitOrMergeMergeMethod.PER_PARENT:
            return SplitOrMergePerParent
        return SplitOrMergeWithGuideImage if use_guide_image else SplitOrMergeLabelsOnly


class SplitOrMergeLabelsOnly(SplitOrMergeInputTopology):
    function_name = "split_or_merge_objects"


class SplitOrMergeWithGuideImage(SplitOrMergeInputTopology):
    function_name = "split_or_merge_objects_with_guide_image"

    @classmethod
    def active_bindings_for_module(
        cls,
        bindings: tuple[object, ...],
        *,
        guide_image_binding: object,
        parent_objects_binding: object,
    ) -> tuple[object, ...]:
        del guide_image_binding
        return tuple(
            binding for binding in bindings if binding is not parent_objects_binding
        )


class SplitOrMergePerParent(SplitOrMergeInputTopology):
    function_name = "split_or_merge_objects_per_parent"

    @classmethod
    def active_bindings_for_module(
        cls,
        bindings: tuple[object, ...],
        *,
        guide_image_binding: object,
        parent_objects_binding: object,
    ) -> tuple[object, ...]:
        del parent_objects_binding
        return tuple(
            binding for binding in bindings if binding is not guide_image_binding
        )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def split_or_merge_objects_with_guide_image(
    image: np.ndarray,
    labels: ObjectLabelValue,
    operation: SplitOrMergeOperation = SplitOrMergeOperation.MERGE,
    merge_method: SplitOrMergeMergeMethod = SplitOrMergeMergeMethod.DISTANCE,
    output_object_type: SplitOrMergeOutputObjectType = SplitOrMergeOutputObjectType.DISCONNECTED,
    distance_threshold: int = 0,
    use_guide_image: bool = True,
    minimum_intensity_fraction: float = 0.9,
    intensity_method: SplitOrMergeIntensityMethod = SplitOrMergeIntensityMethod.CENTROIDS,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Merge objects by distance using the declared guide image.

    Args:
        labels: Object-label plane whose distance-based merges are filtered by the
            intensities in the primary guide image.
    """
    return _execute_split_or_merge_objects(
        image,
        labels,
        operation=operation,
        merge_method=merge_method,
        output_object_type=output_object_type,
        distance_threshold=distance_threshold,
        use_guide_image=use_guide_image,
        minimum_intensity_fraction=minimum_intensity_fraction,
        intensity_method=intensity_method,
        parent_labels=None,
        morphology_backend_provider=morphology_backend_provider,
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels", "parent_labels")
def split_or_merge_objects_per_parent(
    image: np.ndarray,
    labels: ObjectLabelValue,
    parent_labels: ObjectLabelValue,
    operation: SplitOrMergeOperation = SplitOrMergeOperation.MERGE,
    merge_method: SplitOrMergeMergeMethod = SplitOrMergeMergeMethod.PER_PARENT,
    output_object_type: SplitOrMergeOutputObjectType = SplitOrMergeOutputObjectType.DISCONNECTED,
    distance_threshold: int = 0,
    use_guide_image: bool = False,
    minimum_intensity_fraction: float = 0.9,
    intensity_method: SplitOrMergeIntensityMethod = SplitOrMergeIntensityMethod.CENTROIDS,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Merge child objects through the declared parent-object input.

    Args:
        labels: Child object-label plane whose regions are grouped by overlapping
            parent identity.
        parent_labels: Parent object-label plane assigning each child to the parent
            used for the per-parent merge.
    """
    return _execute_split_or_merge_objects(
        image,
        labels,
        operation=operation,
        merge_method=merge_method,
        output_object_type=output_object_type,
        distance_threshold=distance_threshold,
        use_guide_image=use_guide_image,
        minimum_intensity_fraction=minimum_intensity_fraction,
        intensity_method=intensity_method,
        parent_labels=parent_labels,
        morphology_backend_provider=morphology_backend_provider,
    )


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
def dilate_objects(
    image: np.ndarray,
    labels: ObjectLabelValue,
    structuring_element_shape: StructuringElementInput = StructuringElement.DISK,
    structuring_element_size: StructuringElementSize = 1,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Dilate labels with CellProfiler's higher-label-overwrites policy.

    Args:
        labels: Two-dimensional object labels whose regions are expanded by the
            selected structuring element.
    """
    from scipy.ndimage import grey_dilation

    label_array = object_label_dense_array(labels, dtype=np.int32)
    props_before = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        label_array
    )
    mean_area_before = (
        float(np.mean(props_before.area)) if props_before.label.size else 0.0
    )
    footprint = build_structuring_element(
        structuring_element_shape, structuring_element_size
    )
    footprint = adapt_structuring_element_rank(footprint, label_array.ndim)
    dilated_labels = grey_dilation(label_array, footprint=footprint)
    props_after = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        dilated_labels.astype(np.int32, copy=False)
    )
    mean_area_after = (
        float(np.mean(props_after.area)) if props_after.label.size else 0.0
    )
    stats = DilationStats(
        slice_index=0,
        object_count=int(props_after.label.size),
        mean_area_before=mean_area_before,
        mean_area_after=mean_area_after,
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=DilationStats),
        object_label_value_with_dense_labels(
            labels, dilated_labels.astype(np.int32, copy=False)
        ),
    )


@numpy_decorator(contract=Pure3DContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs("labels")
def dilate_objects_3d(
    image: np.ndarray,
    labels: ObjectLabelValue,
    structuring_element_shape: StructuringElementInput = StructuringElement.BALL,
    structuring_element_size: StructuringElementSize = 1,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Dilate 3D labels with CellProfiler's higher-label-overwrites policy.

    Args:
        labels: Three-dimensional object-label volume whose regions are expanded
            by the selected volumetric structuring element.
    """
    from scipy.ndimage import grey_dilation
    from skimage.measure import regionprops

    label_array = object_label_dense_array(labels, dtype=np.int32)
    props_before = regionprops(label_array)
    volumes_before = [prop.area for prop in props_before]
    mean_volume_before = float(np.mean(volumes_before)) if volumes_before else 0.0
    footprint = build_structuring_element(
        structuring_element_shape, structuring_element_size
    )
    dilated_labels = grey_dilation(label_array, footprint=footprint)
    props_after = regionprops(dilated_labels)
    volumes_after = [prop.area for prop in props_after]
    mean_volume_after = float(np.mean(volumes_after)) if volumes_after else 0.0
    stats = DilationStats3D(
        object_count=len(props_after),
        mean_volume_before=mean_volume_before,
        mean_volume_after=mean_volume_after,
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=DilationStats3D),
        object_label_value_with_dense_labels(
            labels, dilated_labels.astype(np.int32, copy=False)
        ),
    )


@numpy_decorator(contract=Pure2DContract)
@special_inputs("labels")
def shrink_to_object_centers(
    image: np.ndarray, labels: ObjectLabelValue
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Transform labeled objects into single-pixel centroid labels.

    Args:
        labels: Two-dimensional object labels reduced to one labeled centroid pixel
            per region.
    """
    label_array = object_label_dense_array(labels, dtype=np.int32)
    region_props = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
        label_array
    )
    output_labels = np.zeros_like(label_array, dtype=np.int32)
    for index, label_id in enumerate(region_props.label):
        centroid_int = (
            int(round(float(region_props.centroid_y[index]))),
            int(round(float(region_props.centroid_x[index]))),
        )
        if all(
            (
                0 <= centroid_int[axis] < label_array.shape[axis]
                for axis in range(len(centroid_int))
            )
        ):
            output_labels[centroid_int] = int(label_id)
    return (
        image,
        DataclassMeasurementColumnarRows(
            (
                CentroidStats(
                    slice_index=0,
                    object_count=int(region_props.label.size),
                ),
            ),
            row_type=CentroidStats,
        ),
        object_label_value_with_dense_labels(labels, output_labels),
    )


@numpy_decorator(contract=Pure3DContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs("labels")
def shrink_to_object_centers_3d(
    image: np.ndarray, labels: ObjectLabelValue
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Transform 3D labeled objects into single-voxel centroid labels.

    Args:
        labels: Three-dimensional object labels reduced to one labeled centroid
            voxel per region.
    """
    from skimage.measure import regionprops

    label_array = object_label_dense_array(labels, dtype=np.int32)
    props = regionprops(label_array)
    output_labels = np.zeros_like(label_array, dtype=np.int32)
    for region in props:
        centroid_int = tuple((int(round(coordinate)) for coordinate in region.centroid))
        if all(
            (
                0 <= centroid_int[axis] < label_array.shape[axis]
                for axis in range(len(centroid_int))
            )
        ):
            output_labels[centroid_int] = region.label
    return (
        image,
        DataclassMeasurementColumnarRows(
            (CentroidStats(slice_index=0, object_count=len(props)),),
            row_type=CentroidStats,
        ),
        object_label_value_with_dense_labels(labels, output_labels),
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
    request = ResizeObjectsRequest(
        labels=labels,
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
    request = ResizeObjectsRequest(
        labels=labels,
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


class FillObjectsModule(
    ValidatedHighConfidenceModule,
    ObjectLabelDrivenPrimaryImageInputPolicy,
    LabelsObjectInputPolicy,
    ObjectArtifactInputModule,
    ObjectArtifactOutputModule,
):
    module_name = "FillObjects"
    function_name = "fill_objects"
    input_objects_setting = SettingNameFamily("Select the input objects")
    output_objects_setting = SettingNameFamily("Name the output objects")
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="labels",
    )
    setting_bindings = (
        input_objects_binding,
        SettingToKeywordBinding.output(
            output_objects_setting, ObjectLabelsArtifactType
        ),
    )


class MorphModule(ValidatedHighConfidenceModule, CellProfilerModule):
    module_name = "Morph"
    function_name = "morph"
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )


class MorphologicalskeletonModule(
    ZStackFunctionVariantModule,
    CellProfilerModule,
):
    module_name = "Morphologicalskeleton"
    function_name = "morphologicalskeleton"
    function_variants = ("morphological_skeleton_3d",)
    validated = True
    confidence = 0.95
    input_image_setting = SettingNameFamily("Select the input image")
    output_image_setting = SettingNameFamily("Name the output image")
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
    )


class ShrinkToObjectCentersModule(
    ValidatedHighConfidenceModule, ZStackFunctionVariantModule,
    ObjectTransformContractModule,
):
    module_name = "ShrinkToObjectCenters"
    function_name = "shrink_to_object_centers"
    function_variants = ("shrink_to_object_centers_3d",)


class SplitOrMergeObjectsModule(
    ValidatedHighConfidenceModule, PlaneRuntimeArtifactModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "SplitOrMergeObjects"
    function_name = SplitOrMergeLabelsOnly.function_name
    function_variants = tuple(
        name
        for name in SplitOrMergeInputTopology.__registry__
        if name != SplitOrMergeLabelsOnly.function_name
    )
    input_objects_setting = SettingNameFamily("Select the input objects")
    output_objects_setting = SettingNameFamily("Name the new objects")
    guide_image_setting = SettingNameFamily(
        "Select the grayscale image to guide merging"
    )
    parent_objects_setting = SettingNameFamily("Select the parent object")
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting, ObjectLabelsArtifactType, runtime_parameter_name="labels"
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting,
        ObjectLabelsArtifactType,
    )
    parent_objects_binding = SettingToKeywordBinding.input(
        parent_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="parent_labels",
    )
    guide_image_binding = SettingToKeywordBinding.input(
        guide_image_setting, ImageArtifactType
    )
    operation_binding = SettingToKeywordBinding(
        "Operation",
        "operation",
        cellprofiler_enum_setting_parser(SplitOrMergeOperation),
    )
    merge_method_binding = SettingToKeywordBinding(
        "Merging method",
        "merge_method",
        cellprofiler_enum_setting_parser(SplitOrMergeMergeMethod),
    )
    use_guide_image_binding = SettingToKeywordBinding(
        "Merge using a grayscale image?",
        "use_guide_image",
        parse_cellprofiler_bool,
    )
    setting_bindings = (
        input_objects_binding,
        parent_objects_binding,
        output_objects_binding,
        guide_image_binding,
        operation_binding,
        SettingToKeywordBinding(
            "Maximum distance within which to merge objects",
            "distance_threshold",
            parse_cellprofiler_int,
        ),
        use_guide_image_binding,
        SettingToKeywordBinding(
            "Minimum intensity fraction",
            "minimum_intensity_fraction",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            "Method to find object intensity",
            "intensity_method",
            cellprofiler_enum_setting_parser(SplitOrMergeIntensityMethod),
        ),
        merge_method_binding,
        SettingToKeywordBinding(
            "Output object type",
            "output_object_type",
            cellprofiler_enum_setting_parser(SplitOrMergeOutputObjectType),
        ),
    )

    @classmethod
    def input_topology(
        cls, module: ModuleBlock
    ) -> type[SplitOrMergeInputTopology]:
        return SplitOrMergeInputTopology.from_values(
            operation=coerce_cellprofiler_enum(
                SplitOrMergeOperation,
                required_setting_value(module, cls.operation_binding.setting_name),
            ),
            merge_method=coerce_cellprofiler_enum(
                SplitOrMergeMergeMethod,
                required_setting_value(
                    module,
                    cls.merge_method_binding.setting_name,
                ),
            ),
            use_guide_image=parse_cellprofiler_bool(
                required_setting_value(
                    module,
                    cls.use_guide_image_binding.setting_name,
                )
            ),
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        topology = cls.input_topology(module)
        return topology.active_bindings_for_module(
            bindings,
            guide_image_binding=cls.guide_image_binding,
            parent_objects_binding=cls.parent_objects_binding,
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
        source_names = cls.artifact_names_for_binding(
            module,
            cls.input_objects_binding,
        )
        if len(source_names) != 1:
            raise ValueError(
                f"SplitOrMergeObjects requires exactly one source object artifact, "
                f"got {source_names!r}."
            )
        source = artifact_inputs.require_by_name_and_artifact_type(
            source_names[0],
            ObjectLabelsArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract: CallableContract,
        source_bindings: StepSourceBindingsConfig,
    ) -> Callable[..., object]:
        del contract, source_bindings
        return cls.require_callable(cls.input_topology(module).function_name)

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls, blocks, *, invocation, step_context
    ) -> tuple[ModuleBlock, ...]:
        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        for block in blocks:
            topology = cls.input_topology(block)
            if invocation.contract.function_name != topology.function_name:
                raise ValueError(
                    f"{cls.module_name} callable {invocation.contract.function_name!r} "
                    f"does not match declared input topology {topology.__name__}."
                )
        return blocks


