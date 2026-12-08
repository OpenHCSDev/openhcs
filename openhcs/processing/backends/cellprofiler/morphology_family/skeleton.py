"""CellProfiler-compatible skeleton measurement backends."""

from __future__ import annotations
from collections.abc import Callable
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
    Pure3DContract,
)
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.payload.aligned_image_slice_context import AlignedImageSliceContext
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    ImageMeasurementInputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    PreservesMainFlowOutputModule,
)
import numpy as np
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.artifacts.kinds import ObjectLabelsArtifactType, ImageArtifactType
from openhcs.core.memory.decorators import numpy as numpy_backend
from openhcs.core.measurements.measurement_row_materialization import (
    DataclassMeasurementColumnarRows,
)
from openhcs.core.measurements.runtime_measurements import RuntimeMeasurementFeature
from openhcs.core.pipeline.function_contracts import special_inputs
from python_introspect import public_names_from_objects
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedWideMeasurementRowsModule
from openhcs.interop.cellprofiler.parser import ModuleSetting
from openhcs.interop.cellprofiler.setting_names import (
    optional_setting_value,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.core.payload.payload_axes import ColourSampleAxisSpec
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.processing.backends.cellprofiler.morphology_family.skeleton_measurements import (
    ObjectSkeletonMeasurement,
    ObjectSkeletonSliceMeasurement,
    ObjectSkeletonSliceResult,
    SeedObjectLabelsInput,
    SkeletonMeasurement,
    SkeletonNeighborhood,
)

from openhcs.interop.cellprofiler.parser import ModuleBlock


@numpy_backend(contract=Pure2DContract)
def measure_image_skeleton(
    image: np.ndarray,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure branches and endpoints in a 2-D skeletonized image."""
    return (
        image,
        DataclassMeasurementColumnarRows(
            (SkeletonNeighborhood(image).measurement(),),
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
            (SkeletonNeighborhood(image).measurement(),),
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
    return ObjectSkeletonSliceMeasurement(
        skeleton=image_plane,
        seed_labels=label_plane,
        slice_index=0,
        fill_small_holes=fill_small_holes,
        maximum_hole_size=maximum_hole_size,
    ).analyze()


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
    def _derived_identity_setting_records(
        cls,
        *,
        invocation,
        block_position,
        existing_records,
        step_context,
    ):
        """Reconstruct the retain condition from the explicit callable ABI."""

        setting_key = cls.normalize_setting_name(cls.retain_branchpoint_image_setting)
        own_records = (
            ()
            if setting_key in cls._normalized_record_setting_names(existing_records)
            else (
                ModuleSetting(
                    cls.retain_branchpoint_image_setting,
                    (
                        "Yes"
                        if invocation.contract.function_name == cls.function_variants[0]
                        else "No"
                    ),
                ),
            )
        )
        return (
            *own_records,
            *super()._derived_identity_setting_records(
                invocation=invocation,
                block_position=block_position,
                existing_records=(*existing_records, *own_records),
                step_context=step_context,
            ),
        )


__all__ = public_names_from_objects(
    measure_image_skeleton,
    measure_image_skeleton_3d,
    measure_object_skeleton,
    measure_object_skeleton_with_branchpoint_image,
)
