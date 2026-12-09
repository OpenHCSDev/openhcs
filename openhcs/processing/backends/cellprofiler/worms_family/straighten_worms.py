from __future__ import annotations

import inspect
from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from openhcs.core.artifacts.relations import (
    ArtifactSpecRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.axes.axis_declarations import ColourAxis, TileAxis
from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.core.callable.object_label_execution_modes import SliceAlignedLabels
from openhcs.core.callable.processing_contracts import FlexibleContract
from openhcs.core.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from openhcs.core.memory.decorators import numpy
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from openhcs.core.payload.aligned_image_payload import pack_aligned_image_outputs
from openhcs.core.payload.aligned_image_stacks import AlignedImageStack
from openhcs.core.payload.runtime_array_values import RuntimeArrayData
from openhcs.core.payload.runtime_image_values import ImagePayload
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.pipeline.function_contracts import (
    object_label_input_execution_mode,
    required_axis_roles,
    runtime_bound_parameters,
    special_inputs,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_object_artifact_declarations import LabelDimensionObjectArtifactOutputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    optional_setting_value,
    repeating_setting_blocks,
    required_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.interop.cellprofiler.worm_measurements import WormControlPointMeasurementSchema
from openhcs.processing.backends.cellprofiler.worms_family.straighten_worms_slice_request import (
    FlipMode,
    StraightenWormControlPoints,
    StraightenWormsSliceRequest,
)
from openhcs.processing.backends.cellprofiler.worms_family.worms import UntangleWormsModule


class _StraightenWormControlPointsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound control points reconstructed from producer measurements."""

    parameter_name = "control_points"
    annotation_type = np.ndarray | None
    parameter_default = None


class StraightenWormsSpecialInputPolicy:
    """Resolve worm labels plus producer-derived control points."""

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        object_inputs = request.object_inputs
        measurement_inputs = request.declared_measurement_specs
        bound = super().bind_runtime_inputs(request)
        if not measurement_inputs:
            return bound
        if "num_control_points" in request.kwargs:
            num_control_points = int(request.kwargs["num_control_points"])
        else:
            parameter = inspect.signature(request.func).parameters["num_control_points"]
            if parameter.default is inspect.Parameter.empty:
                raise ValueError(
                    f"{cls.module_name} requires num_control_points to reconstruct "
                    "producer control-point measurements."
                )
            num_control_points = int(parameter.default)
        control_points = WormControlPointMeasurementSchema(
            num_control_points=num_control_points
        ).control_points_from_rows(
            request.runtime_value_for_spec(measurement_inputs[0]),
            object_name=object_inputs[0].name,
        )
        if control_points is not None:
            bound[
                _StraightenWormControlPointsRuntimeParameter.require_parameter_name()
            ] = control_points
        return bound


class StraightenWormsModule(
    StraightenWormsSpecialInputPolicy,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "StraightenWorms"
    function_name = "straighten_worms"
    group_by_role = TileAxis

    input_objects_setting = "Select the input untangled worm objects"
    output_objects_setting = "Name the output straightened worm objects"
    input_image_setting = "Select an input image to straighten"
    output_image_setting = "Name the output straightened image"
    worm_width_setting = "Worm width"
    measure_intensity_setting = "Measure intensity distribution?"
    transverse_segments_setting = "Number of transverse segments"
    longitudinal_stripes_setting = "Number of longitudinal stripes"
    alignment_setting = "Align worms?"
    alignment_image_setting = "Alignment image"
    image_count_setting = "Image count"
    training_file_location_setting = "Training set file location"
    training_file_name_setting = "Training set file name"
    input_objects_binding = SettingToKeywordBinding.input(
        input_objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="worm_labels",
    )
    output_objects_binding = SettingToKeywordBinding.output(
        output_objects_setting, ObjectLabelsArtifactType
    )
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType, repeated=True
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType, repeated=True
    )
    worm_width_binding = SettingToKeywordBinding(
        worm_width_setting,
        "worm_width",
        parse_cellprofiler_int,
    )
    measure_intensity_binding = SettingToKeywordBinding(
        measure_intensity_setting,
        "measure_intensity",
        parse_cellprofiler_bool,
    )
    transverse_segments_binding = SettingToKeywordBinding(
        transverse_segments_setting,
        "number_of_segments",
        parse_cellprofiler_int,
    )
    longitudinal_stripes_binding = SettingToKeywordBinding(
        longitudinal_stripes_setting,
        "number_of_stripes",
        parse_cellprofiler_int,
    )
    alignment_binding = SettingToKeywordBinding(
        alignment_setting,
        "flip_mode",
        lambda value: coerce_cellprofiler_enum(FlipMode, value),
    )
    setting_bindings = (
        worm_width_binding,
        measure_intensity_binding,
        transverse_segments_binding,
        longitudinal_stripes_binding,
        alignment_binding,
        input_objects_binding,
        output_objects_binding,
        input_image_binding,
        output_image_binding,
    )

    @classmethod
    def bind_settings(cls, module: ModuleBlock, *, binder) -> BoundModuleSettings:
        """Bind ordered image rows and their shared alignment semantics."""

        image_bindings = cls.image_bindings(module)
        image_count = optional_setting_value(module, cls.image_count_setting)
        if image_count is not None and int(float(image_count)) != len(image_bindings):
            raise ValueError(
                f"StraightenWorms({module.module_num}) declares image count "
                f"{image_count!r} but contains {len(image_bindings)} image rows."
            )

        output_names = tuple(binding.output_image_name for binding in image_bindings)
        kwargs: dict[str, Any] = {
            cls.output_image_binding.require_parameter_name(): (
                output_names[0] if len(output_names) == 1 else output_names
            )
        }
        alignment_image = optional_setting_value(module, cls.alignment_image_setting)
        if alignment_image is not None:
            matching_indexes = tuple(
                index
                for index, binding in enumerate(image_bindings)
                if binding.input_image_name == alignment_image
            )
            if len(matching_indexes) != 1:
                raise ValueError(
                    f"StraightenWorms({module.module_num}) alignment image "
                    f"{alignment_image!r} must select exactly one input image."
                )
            kwargs["alignment_image_index"] = matching_indexes[0]

        training_name = optional_setting_value(
            module,
            cls.training_file_name_setting,
        )
        if training_name is not None:
            training_kwargs = UntangleWormsModule.training_parameter_kwargs(
                module,
                binder=binder,
            )
            if not training_kwargs:
                raise FileNotFoundError(
                    f"StraightenWorms({module.module_num}) could not load training "
                    f"model {training_name!r}."
                )
            if "num_control_points" in training_kwargs:
                kwargs["num_control_points"] = training_kwargs["num_control_points"]

        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(kwargs).with_consumed_settings(
            cls.alignment_image_setting,
            cls.image_count_setting,
            cls.training_file_location_setting,
            cls.training_file_name_setting,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def artifact_output_relations(
        cls,
        module: ModuleBlock,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        """Anchor each straightened artifact to its exact declared input."""

        if binding is cls.output_objects_binding:
            del name, invocation_key, step_context, output_position
            source = artifact_inputs.require_by_name_and_artifact_type(
                cls.input_objects_name(module),
                ObjectLabelsArtifactType,
            )
            return (SourceStackLineageSourceRelation(source=source.ref()),)
        del invocation_key, step_context, name
        image_bindings = cls.image_bindings(module)
        if output_position >= len(image_bindings):
            raise ValueError(
                f"StraightenWorms({module.module_num}) output position "
                f"{output_position} has no declared image row."
            )
        source = artifact_inputs.require_by_name_and_artifact_type(
            image_bindings[output_position].input_image_name,
            ImageArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct all ordered input/output image pairs exactly once."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        reconstructed: list[ModuleBlock] = []
        output_offset = 0
        for block in blocks:
            rebuilt = cls._block_with_image_bindings(
                block,
                output_offset=output_offset,
                step_context=step_context,
            )
            reconstructed.append(rebuilt)
            output_offset += len(cls.image_bindings(rebuilt))
        return tuple(reconstructed)

    @classmethod
    def derives_missing_output_identity(
        cls,
        binding: SettingToKeywordBinding,
    ) -> bool:
        """Leave repeated image-output cardinality with its row owner."""

        return (
            False
            if binding is cls.output_image_binding
            else super().derives_missing_output_identity(binding)
        )

    @classmethod
    def _block_with_image_bindings(
        cls,
        block: ModuleBlock,
        *,
        output_offset: int,
        step_context: ArtifactDeclarationStepContext,
    ) -> ModuleBlock:
        input_names = cls._required_image_names(
            block,
            setting=cls.input_image_setting,
        )
        output_names = cls._image_names(
            block,
            setting=cls.output_image_setting,
        )
        if not output_names:
            output_names = tuple(
                cls.canonical_output_artifact_name(
                    artifact_type=ImageArtifactType,
                    output_position=output_position,
                    block_position=output_offset,
                    step_context=step_context,
                )
                for output_position in range(len(input_names))
            )
        if len(output_names) != len(input_names):
            raise ValueError(
                "StraightenWorms public image identity kwargs must contain "
                "the same number of input and output image names."
            )

        records = [
            record
            for record in block.iter_settings()
            if not (
                setting_name_matches(
                    record.name,
                    cls.input_image_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.output_image_binding.setting_name,
                )
            )
        ]
        for input_name, output_name in zip(input_names, output_names, strict=True):
            records.extend(
                (
                    ModuleSetting(cls.input_image_setting, input_name),
                    ModuleSetting(cls.output_image_setting, output_name),
                )
            )
        return replace(
            block,
            setting_records=records,
        )

    @classmethod
    def _required_image_names(
        cls,
        block: ModuleBlock,
        *,
        setting: str | SettingNameFamily,
    ) -> tuple[str, ...]:
        names = cls._image_names(block, setting=setting)
        if not names:
            raise ValueError(
                "StraightenWorms row reconstruction requires at least one "
                f"value for {setting_names(setting)[0]!r}."
            )
        return names

    @classmethod
    def _image_names(
        cls,
        block: ModuleBlock,
        *,
        setting: str | SettingNameFamily,
    ) -> tuple[str, ...]:
        return tuple(
            name
            for value in setting_values(block, setting)
            if (name := normalized_symbol_name(value)) is not None
        )

    @dataclass(frozen=True, slots=True)
    class ImageBinding:
        input_image_name: str
        output_image_name: str

    @classmethod
    def input_objects_name(cls, module: ModuleBlock) -> str:
        return required_setting_value(module, cls.input_objects_binding.setting_name)

    @classmethod
    def image_bindings(
        cls, module: ModuleBlock
    ) -> tuple[StraightenWormsModule.ImageBinding, ...]:
        blocks = repeating_setting_blocks(
            module.iter_settings(), start_name=cls.input_image_binding.setting_name
        )
        bindings = tuple(cls._image_binding(module, block) for block in blocks)
        if not bindings:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares no "
                "StraightenWorms image rows."
            )
        return bindings

    @classmethod
    def _image_binding(
        cls,
        module: ModuleBlock,
        block: Sequence[ModuleSetting],
    ) -> StraightenWormsModule.ImageBinding:
        input_name = normalized_symbol_name(
            block_setting_value(block, cls.input_image_binding.setting_name)
        )
        output_name = normalized_symbol_name(
            block_setting_value(block, cls.output_image_binding.setting_name)
        )
        if input_name is None or output_name is None:
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires an input and "
                "output image name for every StraightenWorms row."
            )
        return cls.ImageBinding(input_name, output_name)

    @classmethod
    def producer_measurement_input(
        cls,
        object_input: ArtifactSpec,
        *,
        step_context: ArtifactDeclarationStepContext,
    ) -> ArtifactSpec | None:
        """Select the measurement artifact related to one exact object output."""

        if object_input.artifact_type is not ObjectLabelsArtifactType:
            raise TypeError(
                f"{cls.__name__} requires an object-label input, got "
                f"{object_input.artifact_type.value}."
            )
        object_output_ref = object_input.ref().for_plan_type(ArtifactOutputPlan)
        producer_measurements = ArtifactSpecCollection(
            spec
            for spec, relation in step_context.available_artifacts.relation_refs(
                ArtifactSpecRelation
            )
            if spec.artifact_type is MeasurementsArtifactType
            and relation.source == object_output_ref
        ).unique(conflict_context=f"{cls.__name__} producer measurement")
        if not producer_measurements:
            return None
        if len(producer_measurements) != 1:
            raise ValueError(
                f"{cls.__name__} found multiple measurement artifacts related to "
                f"{object_output_ref!r}: "
                f"{tuple(spec.ref() for spec in producer_measurements)!r}."
            )
        return producer_measurements[0].for_plan_type(ArtifactInputPlan)

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        input_objects_name = cls.input_objects_name(module)
        inputs = super().artifact_contract_inputs(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        input_objects = ArtifactSpecCollection(
            inputs
        ).require_by_name_and_artifact_type(
            input_objects_name,
            ObjectLabelsArtifactType,
        )
        producer_measurements = cls.producer_measurement_input(
            input_objects,
            step_context=step_context,
        )
        if producer_measurements is None:
            return inputs
        return (*inputs, producer_measurements)


@required_axis_roles(ColourAxis)
@numpy(contract=FlexibleContract)
@object_label_input_execution_mode(SliceAlignedLabels)
@special_inputs("worm_labels")
@runtime_bound_parameters(_StraightenWormControlPointsRuntimeParameter)
def straighten_worms(
    image: ImagePayload,
    worm_labels: ObjectLabelValue,
    control_points: np.ndarray | None = None,
    worm_width: int = 20,
    num_control_points: int = 21,
    flip_mode: FlipMode = FlipMode.NONE,
    alignment_image_index: int = 0,
    number_of_segments: int = 4,
    number_of_stripes: int = 3,
    measure_intensity: bool = True,
) -> tuple[
    RuntimeArrayData | AlignedImageStack,
    ColumnarRows,
    ObjectLabelValue,
]:
    """Straighten labeled worms using sampled or provided control points.

    Args:
        worm_labels: Segmented worm regions that define each body to straighten.
        num_control_points: Number of centerline samples used to warp each worm;
            must be positive.
        alignment_image_index: Zero-based channel used to plan a common worm
            orientation for every input channel.
    """
    del number_of_segments, number_of_stripes
    flip_mode.validate_headless_supported()
    image_data = np.asarray(image.data)
    image_stack = image_data[np.newaxis, :, :] if image_data.ndim == 2 else image_data
    source_metadata = image.metadata
    if image_stack.shape[0] > 1:
        source_metadata.plane_axis.require_leading_data(
            "StraightenWorms requires a declared leading plane axis for "
            "multiple input images."
        )
    if not isinstance(worm_labels, ObjectLabelValue):
        raise TypeError(
            "StraightenWorms requires a runtime-projected ObjectLabelValue."
        )
    label_plane = object_label_dense_array(worm_labels, dtype=np.int32)
    if label_plane.ndim != 2:
        raise ValueError(
            "StraightenWorms requires one runtime-projected 2-D object-label plane; "
            f"got shape {label_plane.shape!r}, plane axis {worm_labels.plane_axis!r}, "
            f"and domain scope {worm_labels.domain.scope!r}."
        )
    if not 0 <= alignment_image_index < image_stack.shape[0]:
        raise ValueError(
            "StraightenWorms alignment_image_index must address the input image "
            f"stack, got {alignment_image_index} for {image_stack.shape[0]} images."
        )
    normalized_control_points = StraightenWormControlPoints(
        points=control_points,
        labels=label_plane,
        num_control_points=num_control_points,
    ).normalized
    placements = StraightenWormsSliceRequest(
        image=image_stack[alignment_image_index],
        labels=label_plane,
        control_points=normalized_control_points,
        worm_width=worm_width,
        num_control_points=num_control_points,
        flip_mode=flip_mode,
        measure_intensity=measure_intensity,
        slice_index=alignment_image_index,
    ).planned_placements()
    straightened_images: list[RuntimeArrayData] = []
    straightened_labels: np.ndarray | None = None
    measurement_batches: list[ColumnarRows] = []
    for slice_index in range(image_stack.shape[0]):
        slice_image, slice_labels, measurements = StraightenWormsSliceRequest(
            image=image_stack[slice_index],
            labels=label_plane,
            control_points=normalized_control_points,
            worm_width=worm_width,
            num_control_points=num_control_points,
            flip_mode=FlipMode.NONE,
            measure_intensity=measure_intensity,
            slice_index=slice_index,
        ).execute(placements)
        output_metadata = source_metadata.plane_axis.source_plane_metadata_at(
            source_metadata, slice_index
        )
        output_spatial_shape = output_metadata.spatial_shape_yx(slice_image)
        if output_spatial_shape is None:
            raise ValueError(
                "StraightenWorms output does not declare two spatial axes."
            )
        output_metadata = output_metadata.with_spatial_resize(output_spatial_shape)
        straightened_images.append(output_metadata.payload_with(slice_image))
        if slice_index == alignment_image_index:
            straightened_labels = slice_labels
        measurement_batches.append(measurements)
    if straightened_labels is None:
        raise RuntimeError("StraightenWorms did not execute its alignment image.")
    return (
        pack_aligned_image_outputs(straightened_images),
        ConcatenatedColumnarRows(tuple(measurement_batches)),
        object_label_value_with_dense_labels(
            worm_labels,
            straightened_labels,
            source_spatial_domain=(
                worm_labels.object_label_source_spatial_domain().with_spatial_resize(
                    straightened_labels.shape[-2:]
                )
            ),
        ),
    )
