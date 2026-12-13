from __future__ import annotations

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.callable.object_label_execution_modes import FullStackLabels
from arraypipe.callable.processing_contracts import Pure2DContract, Pure3DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    special_inputs,
)

from openhcs.interop.cellprofiler.module_artifact_declarations import ObjectArtifactInputModule
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_object_artifact_declarations import (
    LabelDimensionObjectArtifactOutputModule,
    ObjectArtifactOutputModule,
)
from openhcs.interop.cellprofiler.module_structuring_element_settings import (
    StructuringElementSettingBinding,
    StructuringElementSettingsModule,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import LabelsObjectInputPolicy
from openhcs.interop.cellprofiler.runtime.primary_image_input_policies import ObjectLabelDrivenPrimaryImageInputPolicy
from openhcs.interop.cellprofiler.setting_names import SettingNameFamily
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_operation_strategies import HoleRemovalDiameterPolicy
from openhcs.processing.backends.cellprofiler.morphology_family.morph_strategies import (
    ExpandShrinkMode,
    ExpandShrinkOperationStrategy,
    FillMode,
    FillObjectsModeStrategy,
    FillObjectsRequest,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_module_bases import (
    ObjectTransformContractModule,
    ZStackFunctionVariantModule,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_structuring_elements import (
    CentroidStats,
    DilationStats,
    DilationStats3D,
    ExpandOrShrinkObjectsKernelPreparation,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)
from openhcs.processing.backends.cellprofiler.shared.structuring_elements import (
    StructuringElement,
    StructuringElementInput,
    StructuringElementSize,
    adapt_structuring_element_rank,
    build_structuring_element,
)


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


class DilateObjectsModule(
    ZStackFunctionVariantModule,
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


class ExpandOrShrinkObjectsModule(
    LabelDimensionObjectArtifactOutputModule,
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


class RemoveHolesModule(ZStackFunctionVariantModule, CellProfilerModule):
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


@numpy_decorator(contract=Pure2DContract)
def remove_holes(image: np.ndarray, diameter: float = 1.0) -> np.ndarray:
    """Fill binary holes smaller than the CellProfiler diameter threshold."""
    return HoleRemovalDiameterPolicy.apply_to(image, diameter=diameter, volumetric=False)


@numpy_decorator(contract=Pure3DContract)
def remove_holes_3d(image: np.ndarray, diameter: float = 1.0) -> np.ndarray:
    """Fill volumetric holes smaller than the CellProfiler diameter threshold."""
    return HoleRemovalDiameterPolicy.apply_to(image, diameter=diameter, volumetric=True)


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


class FillObjectsModule(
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


class ShrinkToObjectCentersModule(
    ZStackFunctionVariantModule,
    ObjectTransformContractModule,
):
    module_name = "ShrinkToObjectCenters"
    function_name = "shrink_to_object_centers"
    function_variants = ("shrink_to_object_centers_3d",)
