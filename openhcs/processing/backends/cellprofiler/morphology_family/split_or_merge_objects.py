from __future__ import annotations

from collections.abc import Callable

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_contract import CallableContract
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.config.pipeline_config import StepSourceBindingsConfig
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.pipeline.function_contracts import special_inputs

from openhcs.interop.cellprofiler.module_artifact_declarations import (
    DeclaredObjectsInputOutputBindingsMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    required_setting_value,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_object_strategies import (
    SplitOrMergeIntensityMethod,
    SplitOrMergeMergeMethod,
    SplitOrMergeOperation,
    SplitOrMergeOutputObjectType,
)
from openhcs.processing.backends.cellprofiler.morphology_family.morph_strategies import _execute_split_or_merge_objects
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)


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
        morphology_backend_provider=morphology_backend_provider,
    )


def _split_or_merge_function_name(
    *,
    operation: SplitOrMergeOperation,
    merge_method: SplitOrMergeMergeMethod,
    use_guide_image: bool,
) -> str:
    if operation.is_split:
        return "split_or_merge_objects"
    if merge_method is SplitOrMergeMergeMethod.PER_PARENT:
        return "split_or_merge_objects_per_parent"
    return (
        "split_or_merge_objects_with_guide_image"
        if use_guide_image
        else "split_or_merge_objects"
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
        parent_array=object_label_dense_array(parent_labels, dtype=np.int32),
        morphology_backend_provider=morphology_backend_provider,
    )


class SplitOrMergeObjectsModule(
    DeclaredObjectsInputOutputBindingsMixin,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "SplitOrMergeObjects"
    function_name = "split_or_merge_objects"
    function_variants = (
        "split_or_merge_objects_with_guide_image",
        "split_or_merge_objects_per_parent",
    )
    input_objects_setting = SettingNameFamily("Select the input objects")
    output_objects_setting = SettingNameFamily("Name the new objects")
    guide_image_setting = SettingNameFamily(
        "Select the grayscale image to guide merging"
    )
    parent_objects_setting = SettingNameFamily("Select the parent object")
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
        parent_objects_binding,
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
    def _resolved_function_name(cls, module: ModuleBlock) -> str:
        return _split_or_merge_function_name(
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
        fn_name = cls._resolved_function_name(module)
        excluded = set()
        if fn_name != "split_or_merge_objects_with_guide_image":
            excluded.add(cls.guide_image_binding)
        if fn_name != "split_or_merge_objects_per_parent":
            excluded.add(cls.parent_objects_binding)
        return tuple(binding for binding in bindings if binding not in excluded)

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
        source = cls._require_single_object_input_spec(
            module,
            cls.input_objects_binding,
            artifact_inputs,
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
        return cls.require_callable(cls._resolved_function_name(module))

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
            expected_fn = cls._resolved_function_name(block)
            if invocation.contract.function_name != expected_fn:
                raise ValueError(
                    f"{cls.module_name} callable {invocation.contract.function_name!r} "
                    f"does not match declared input topology {expected_fn!r}."
                )
        return blocks
