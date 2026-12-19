"""CellProfiler-compatible skeleton measurement backends."""

from __future__ import annotations
from collections.abc import Callable

from arraypipe.array_artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.array_callable.processing_contracts import (
    Pure2DContract,
    Pure3DContract,
)
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import RuntimeMeasurementFeature
from arraypipe.memory.decorators import numpy as numpy_backend
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_slice_context import AlignedImageSliceContext
from arraypipe.payload.payload_axes import ColourSampleAxisSpec
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.callable.function_contracts import special_inputs

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    PreservesMainFlowOutputModule,
)
import numpy as np
from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from typing import Annotated
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import MeasurementFeatureRecord
from openhcs.processing.backends.cellprofiler.shared.field_mixins import (
    ObjectSliceMeasurementFieldsMixin,
)
import scipy.ndimage
from skimage.morphology import remove_small_holes
from skimage.morphology import skeletonize
from dataclasses import dataclass


SeedObjectLabelsInput = Annotated[
    ObjectLabelValue,
    (
        "Seed-object labels that assign skeleton pixels, branches, and endpoint "
        "measurements to their originating objects."
    ),
]

EIGHT_NEIGHBOR_KERNEL = np.array([[1, 1, 1], [1, 0, 1], [1, 1, 1]], dtype=np.uint8)

@dataclass(frozen=True, slots=True)
class SkeletonMeasurement(MeasurementFeatureRecord):
    """Measurements from skeleton analysis."""

    slice_index: Annotated[int, MeasurementRowAxisField.SLICE_INDEX]
    branches: int
    endpoints: int

@dataclass(frozen=True, slots=True)
class ObjectSkeletonMeasurement(ObjectSliceMeasurementFieldsMixin):
    """Measurements for skeleton branching structures per seed object."""

    number_trunks: int
    number_non_trunk_branches: int
    number_branch_ends: int
    total_skeleton_length: float

@dataclass(frozen=True, slots=True)
class ObjectSkeletonSliceResult:
    """Measurements and the exact CellProfiler branchpoint visualization."""

    measurements: tuple[ObjectSkeletonMeasurement, ...]
    branchpoint_image: np.ndarray

def measure_skeleton_neighborhood(
    image: np.ndarray, *, slice_index: int = 0
) -> SkeletonMeasurement:
    """Compute neighbor-count branches and endpoints for a 2-D or 3-D skeleton."""
    binary = (image > 0).astype(np.uint8)
    padding = np.pad(binary, 1, mode="constant", constant_values=0)
    response = (
        3**binary.ndim
        * scipy.ndimage.uniform_filter(padding.astype(np.float64), size=3)
        - 1
    )
    interior = tuple(slice(1, -1) for _ in range(binary.ndim))
    neighbors = (response * (padding > 0))[interior].astype(np.uint16)
    return SkeletonMeasurement(
        slice_index=slice_index,
        branches=int(np.count_nonzero(neighbors > 2)),
        endpoints=int(np.count_nonzero(neighbors == 1)),
    )

def analyze_object_skeleton_slice(
    skeleton: np.ndarray,
    seed_labels: np.ndarray,
    *,
    slice_index: int = 0,
    fill_small_holes: bool = False,
    maximum_hole_size: int = 10,
) -> ObjectSkeletonSliceResult:
    """Compute seed-relative skeleton measurements for one 2-D plane."""
    labels = seed_labels.astype(np.int32)
    label_count = int(np.max(labels))
    label_range = np.arange(1, label_count + 1, dtype=np.int32)
    radius = 1.5
    extent = int(radius + 0.5)
    yy, xx = np.ogrid[-extent : extent + 1, -extent : extent + 1]
    disk = (xx * xx + yy * yy <= radius * radius).astype(np.uint8)
    dilated_labels = scipy.ndimage.grey_dilation(labels, footprint=disk)
    combined_skeleton = (skeleton > 0) | (dilated_labels > 0)
    closed_labels = scipy.ndimage.grey_erosion(dilated_labels, footprint=disk)
    combined_skeleton = combined_skeleton & ~(closed_labels > 0)
    if fill_small_holes:
        combined_skeleton = remove_small_holes(
            combined_skeleton, area_threshold=maximum_hole_size
        )
    combined_skeleton = skeletonize(combined_skeleton)
    outside_skeleton = combined_skeleton & (dilated_labels == 0)

    distance_map = scipy.ndimage.distance_transform_edt(dilated_labels == 0)
    propagated_labels = dilated_labels.copy()
    max_distance = (
        int(np.max(distance_map[combined_skeleton])) + 1
        if np.any(combined_skeleton)
        else 0
    )
    for _ in range(max_distance):
        dilated = scipy.ndimage.grey_dilation(propagated_labels, size=3)
        propagated_labels = np.where(
            (propagated_labels == 0) & combined_skeleton, dilated, propagated_labels
        )

    combined_skeleton = combined_skeleton & (propagated_labels > 0)
    neighbor_counts = scipy.ndimage.convolve(
        combined_skeleton.astype(np.uint8),
        EIGHT_NEIGHBOR_KERNEL,
        mode="constant",
        cval=0,
    )
    positive_skeleton = combined_skeleton > 0
    branch_points = positive_skeleton & (neighbor_counts > 2)
    end_points = positive_skeleton & (neighbor_counts == 1)
    branching_counts = np.clip(neighbor_counts - 2, 0, 2)
    branching_counts[~combined_skeleton] = 0
    dilated_skeleton = scipy.ndimage.binary_dilation(
        outside_skeleton, structure=np.ones((3, 3))
    )
    branching_counts[~dilated_skeleton] = 0

    nearby_labels = propagated_labels.copy()
    nearby_labels[distance_map > 1.5] = 0
    outside_labels = propagated_labels.copy()
    outside_labels[nearby_labels > 0] = 0
    trunk_counts = np.array(
        [int(np.sum(branching_counts[nearby_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    branch_counts = np.array(
        [int(np.sum(branch_points[outside_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    end_counts = np.array(
        [int(np.sum(end_points[outside_labels == label])) for label in label_range],
        dtype=np.int32,
    )
    outside_propagated = propagated_labels * outside_skeleton.astype(np.int32)
    total_distance = (
        np.zeros(0)
        if len(label_range) == 0
        else np.atleast_1d(
            scipy.ndimage.sum(outside_propagated > 0, outside_propagated, label_range)
        ).astype(float)
    )
    measurements = tuple(
        ObjectSkeletonMeasurement(
            slice_index=slice_index,
            object_label=int(label),
            number_trunks=int(trunk_counts[index]),
            number_non_trunk_branches=int(branch_counts[index]),
            number_branch_ends=int(end_counts[index]),
            total_skeleton_length=(
                float(total_distance[index]) if index < len(total_distance) else 0.0
            ),
        )
        for index, label in enumerate(label_range)
    )
    trunk_mask = (branching_counts > 0) & (nearby_labels != 0)
    branch_mask = branch_points & (outside_labels != 0)
    end_mask = end_points & (outside_labels != 0)
    branchpoint_image = np.zeros((*skeleton.shape, 3), dtype=float)
    branchpoint_image[outside_skeleton, :] = 1
    branchpoint_image[trunk_mask | branch_mask | end_mask, :] = 0
    branchpoint_image[trunk_mask, 0] = 1
    branchpoint_image[branch_mask, 1] = 1
    branchpoint_image[end_mask, 2] = 1
    branchpoint_image[dilated_labels != 0, :] *= 0.875
    branchpoint_image[dilated_labels != 0, :] += 0.1
    return ObjectSkeletonSliceResult(measurements, branchpoint_image)




@numpy_backend(contract=Pure2DContract)
def measure_image_skeleton(
    image: np.ndarray,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure branches and endpoints in a 2-D skeletonized image."""
    return (
        image,
        DataclassMeasurementColumnarRows(
            (measure_skeleton_neighborhood(image),),
            row_type=SkeletonMeasurement,
        ),
    )


@numpy_backend(contract=Pure3DContract)
def measure_image_skeleton_3d(
    image: np.ndarray,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure branches and endpoints in a 3-D skeletonized image."""
    return (
        image,
        DataclassMeasurementColumnarRows(
            (measure_skeleton_neighborhood(image),),
            row_type=SkeletonMeasurement,
        ),
    )


@numpy_backend(contract=Pure2DContract)
@special_inputs("seed_labels")
def measure_object_skeleton(
    image: np.ndarray,
    seed_labels: SeedObjectLabelsInput,
    fill_small_holes: bool = True,
    maximum_hole_size: int = 10,
) -> tuple[RuntimeArrayData, DataclassMeasurementColumnarRows]:
    """Measure branching structures in skeletonized images relative to seed objects."""

    result = _object_skeleton_slice_analysis(
        image,
        seed_labels,
        fill_small_holes=fill_small_holes,
        maximum_hole_size=maximum_hole_size,
    )
    return (
        image,
        DataclassMeasurementColumnarRows(
            result.measurements,
            row_type=ObjectSkeletonMeasurement,
        ),
    )


@numpy_backend(contract=Pure2DContract)
@special_inputs("seed_labels")
def measure_object_skeleton_with_branchpoint_image(
    image: ImagePayload,
    seed_labels: SeedObjectLabelsInput,
    fill_small_holes: bool = True,
    maximum_hole_size: int = 10,
    branchpoint_image_name: str = "BranchpointImage",
) -> tuple[RuntimeArrayData, DataclassMeasurementColumnarRows]:
    """Measure object skeletons and retain the named branchpoint RGB image."""

    if not branchpoint_image_name.strip():
        raise ValueError(
            "MeasureObjectSkeleton branchpoint image name cannot be blank."
        )
    result = _object_skeleton_slice_analysis(
        image,
        seed_labels,
        fill_small_holes=fill_small_holes,
        maximum_hole_size=maximum_hole_size,
    )
    branchpoint_payload = image.with_pixels(result.branchpoint_image,
        metadata=image.metadata.with_axis(ColourSampleAxisSpec(), -1),)
    branchpoint_image = pack_aligned_image_outputs(
        (branchpoint_payload,),
        slice_contexts=(
            AlignedImageSliceContext.main_flow(
                branchpoint_image_name,
                artifact_kind=ImageArtifactType.value,
            ),
        ),
    )
    return (
        branchpoint_image,
        DataclassMeasurementColumnarRows(
            result.measurements,
            row_type=ObjectSkeletonMeasurement,
        ),
    )


def _object_skeleton_slice_analysis(
    image: np.ndarray,
    seed_labels: ObjectLabelValue,
    *,
    fill_small_holes: bool,
    maximum_hole_size: int,
) -> ObjectSkeletonSliceResult:
    if not isinstance(seed_labels, ObjectLabelValue):
        raise TypeError(
            "MeasureObjectSkeleton requires a runtime-projected ObjectLabelValue."
        )
    image_plane = np.asarray(image)
    label_plane = object_label_dense_array(seed_labels, dtype=np.int32)
    if image_plane.ndim != 2 or label_plane.ndim != 2:
        raise ValueError(
            "MeasureObjectSkeleton requires runtime-projected 2-D image and label planes."
        )
    return analyze_object_skeleton_slice(
        skeleton=image_plane,
        seed_labels=label_plane,
        slice_index=0,
        fill_small_holes=fill_small_holes,
        maximum_hole_size=maximum_hole_size,
    )


class MeasureImageSkeletonModule(
    SourceQualifiedWideMeasurementRowsModule,
    ImageMeasurementInputModule,
):
    module_name = "MeasureImageSkeleton"
    function_name = "measure_image_skeleton"
    function_variants = ("measure_image_skeleton_3d",)
    measurement_category_prefixes = (("skeleton",),)

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Image-skeleton feature families emitted by CellProfiler."""

        BRANCHES = "Branches"
        ENDPOINTS = "Endpoints"


class MeasureObjectSkeletonModule(
    PreservesMainFlowOutputModule,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "MeasureObjectSkeleton"
    function_name = "measure_object_skeleton"
    function_variants = ("measure_object_skeleton_with_branchpoint_image",)

    seed_objects_setting = "Select the seed objects"
    skeleton_image_setting = "Select the skeletonized image"
    retain_branchpoint_image_setting = "Retain the branchpoint image?"
    branchpoint_image_setting = "Name the branchpoint image"
    fill_small_holes_setting = "Fill small holes?"
    maximum_hole_size_setting = "Maximum hole size"
    export_graph_setting = "Export the skeleton graph relationships?"
    intensity_image_setting = "Intensity image"
    graph_directory_setting = "File output directory"
    vertex_file_setting = "Vertex file name"
    edge_file_setting = "Edge file name"
    branchpoint_image_binding = SettingToKeywordBinding.output(
        branchpoint_image_setting,
        ImageArtifactType,
        "branchpoint_image_name",
    )
    setting_bindings = (
        SettingToKeywordBinding.input(skeleton_image_setting, ImageArtifactType),
        SettingToKeywordBinding.input(
            seed_objects_setting,
            ObjectLabelsArtifactType,
            runtime_parameter_name="seed_labels",
        ),
        branchpoint_image_binding,
        SettingToKeywordBinding(
            fill_small_holes_setting,
            "fill_small_holes",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            maximum_hole_size_setting,
            "maximum_hole_size",
            parse_cellprofiler_int,
        ),
    )
    ignored_settings = (
        retain_branchpoint_image_setting,
        export_graph_setting,
        intensity_image_setting,
        graph_directory_setting,
        vertex_file_setting,
        edge_file_setting,
    )

    @classmethod
    def retain_branchpoint_image(cls, module: ModuleBlock) -> bool:
        return parse_cellprofiler_bool(
            required_setting_value(module, cls.retain_branchpoint_image_setting)
        )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        retain_setting = optional_setting_value(
            module,
            cls.retain_branchpoint_image_setting,
        )
        if retain_setting is None:
            if invocation_key is None:
                required_setting_value(
                    module,
                    cls.retain_branchpoint_image_setting,
                )
            retain_branchpoint_image = (
                invocation_key.function_name == cls.function_variants[0]
            )
        else:
            retain_branchpoint_image = parse_cellprofiler_bool(retain_setting)
        return tuple(
            binding
            for binding in bindings
            if retain_branchpoint_image or binding is not cls.branchpoint_image_binding
        )

    @classmethod
    def bind_settings(cls, module, *, binder):
        graph_setting = optional_setting_value(module, cls.export_graph_setting)
        if graph_setting is not None and parse_cellprofiler_bool(graph_setting):
            raise NotImplementedError(
                "MeasureObjectSkeleton graph export is not supported by the "
                "absorbed callable."
            )
        return super().bind_settings(module, binder=binder)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the retained-image ABI from the declared retain setting."""

        del contract, source_bindings
        return cls.require_callable(
            cls.function_variants[0]
            if cls.retain_branchpoint_image(module)
            else cls.function_name
        )

    @classmethod
    def _collect_leading_derived_identity_settings(
        cls,
        records,
        *,
        invocation,
        existing_records,
        existing_names,
    ):
        """Reconstruct the retain condition from the explicit callable ABI."""
        del existing_records
        cls._append_missing_setting_record(
            records,
            cls.retain_branchpoint_image_setting,
            (
                "Yes"
                if invocation.contract.function_name == cls.function_variants[0]
                else "No"
            ),
            existing_names=existing_names,
        )


__all__ = public_names_from_objects(
    measure_image_skeleton,
    measure_image_skeleton_3d,
    measure_object_skeleton,
    measure_object_skeleton_with_branchpoint_image,
)
