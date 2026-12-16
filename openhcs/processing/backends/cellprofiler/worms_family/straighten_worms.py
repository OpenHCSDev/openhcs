from __future__ import annotations

import inspect
from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import Any

import numpy as np
from arraypipe.artifacts.payload_kinds import (
    ImageArtifactType,
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.axes.axis_declarations import ColourAxis, TileAxis
from openhcs.interop.cellprofiler.runtime.object_input_policies import OptionalArrayRuntimeParameter
from arraypipe.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from arraypipe.callable.invocation_artifacts import ArtifactDeclarationStepContext
from arraypipe.callable.object_label_execution_modes import SliceAlignedLabels
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.payload.aligned_image_payload import pack_aligned_image_outputs
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.pipeline.function_contracts import (
    object_label_input_execution_mode,
    required_axis_roles,
    runtime_bound_parameters,
    special_inputs,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from arraypipe.artifacts.relations import ArtifactSpecRelation, SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    DeclaredImageInputOutputBindingsMixin,
    DeclaredObjectsInputOutputBindingsMixin,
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
from openhcs.processing.backends.cellprofiler.shared.worm_geometry import (
    control_points_for_label_image,
)
from openhcs.processing.backends.cellprofiler.worms_family.straighten_worms_slice_request import (
    FlipMode,
    normalize_straighten_worm_control_points,
    StraightenWormsSliceRequest,
    WormTrainingFileSettingsMixin,
)

from arraypipe.measurements.qualified_measurement_rows import (
    MeasurementRowQualifier,
    QualifiedMeasurementColumnarRows,
)
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import CurrentPayloadMeasurementRecordMixin
from openhcs.interop.cellprofiler.settings_binder import (
    SettingsBinder,
    parse_cellprofiler_float,
)
from typing import Callable, ClassVar
from xml.dom.minidom import parse
from python_introspect import set_signature_analysis_target
from openhcs.interop.cellprofiler.runtime.measurement_rows import measurement_table_rows
from openhcs.interop.cellprofiler.runtime.output_record_request import (
CellProfilerOutputRecordRequest,
)
from openhcs.processing.backends.cellprofiler.worms_family.worms_execution import (
    OverlapStyle,
    _execute_untangle_worms,
    coerce_overlap_style,
)

class UntangleWormsModule(
    WormTrainingFileSettingsMixin,
    CurrentPayloadMeasurementRecordMixin,
    MeasurementArtifactOutputModule,
    LabelDimensionObjectArtifactOutputModule,
):
    module_name = "UntangleWorms"
    function_name = "untangle_worms"

    @classmethod
    def declared_function_names(cls) -> tuple[str, ...]:
        return tuple(
            dict.fromkeys(
                (
                    cls.function_name,
                    *(style.callable_name for style in OverlapStyle),
                )
            )
        )

    calculated_measurement_feature_prefixes = (
        ("worm",),
        ("fat", "regions"),
        ("mean", "fat", "regions"),
    )
    input_image_setting = SettingNameFamily(
        "Select the input binary image", aliases=("Select the input image",)
    )
    overlapping_objects_setting = "Name the output overlapping worm objects"
    nonoverlapping_objects_setting = "Name the output non-overlapping worm objects"
    overlap_style_setting = "Overlap style"
    num_control_points_setting = "Number of control points"
    overlapping_object_output_binding = SettingToKeywordBinding.output(
        overlapping_objects_setting, ObjectLabelsArtifactType
    )
    nonoverlapping_object_output_binding = SettingToKeywordBinding.output(
        nonoverlapping_objects_setting, ObjectLabelsArtifactType
    )
    retain_overlapping_outline_setting = "Retain outlines of the overlapping objects?"
    overlapping_outline_colormap_setting = "Outline colormap?"
    overlapping_outline_name_setting = "Name the overlapped outline image"
    retain_nonoverlapping_outline_setting = (
        "Retain outlines of the non-overlapping worms?"
    )
    nonoverlapping_outline_name_setting = "Name the non-overlapped outlines image"
    overlapping_outline_output_binding = SettingToKeywordBinding.output(
        overlapping_outline_name_setting,
        ImageArtifactType,
        "overlapping_outline_name",
    )
    nonoverlapping_outline_output_binding = SettingToKeywordBinding.output(
        nonoverlapping_outline_name_setting,
        ImageArtifactType,
        "nonoverlapping_outline_name",
    )
    use_training_weights_setting = "Use training set weights?"
    execution_mode_setting = "Train or untangle worms?"
    overlap_weight_setting = "Overlap weight"
    leftover_weight_setting = "Leftover weight"
    minimum_area_percentile_setting = "Minimum area percentile"
    minimum_area_factor_setting = "Minimum area factor"
    maximum_area_percentile_setting = "Maximum area percentile"
    maximum_area_factor_setting = "Maximum area factor"
    minimum_length_percentile_setting = "Minimum length percentile"
    minimum_length_factor_setting = "Minimum length factor"
    maximum_length_percentile_setting = "Maximum length percentile"
    maximum_length_factor_setting = "Maximum length factor"
    maximum_cost_percentile_setting = "Maximum cost percentile"
    maximum_cost_factor_setting = "Maximum cost factor"
    maximum_radius_percentile_setting = "Maximum radius percentile"
    maximum_radius_factor_setting = "Maximum radius factor"
    maximum_complexity_setting = "Maximum complexity"
    custom_complexity_setting = "Custom complexity"
    training_adjustment_settings = (
        minimum_area_percentile_setting,
        minimum_area_factor_setting,
        maximum_area_percentile_setting,
        maximum_area_factor_setting,
        minimum_length_percentile_setting,
        minimum_length_factor_setting,
        maximum_length_percentile_setting,
        maximum_length_factor_setting,
        maximum_cost_percentile_setting,
        maximum_cost_factor_setting,
        maximum_radius_percentile_setting,
        maximum_radius_factor_setting,
    )
    overlap_style_binding = SettingToKeywordBinding(
        overlap_style_setting,
        "overlap_style",
        lambda value: coerce_overlap_style(value),
    )
    num_control_points_binding = SettingToKeywordBinding(
        num_control_points_setting,
        "num_control_points",
        parse_cellprofiler_int,
    )
    setting_bindings = (
        SettingToKeywordBinding.input(input_image_setting, ImageArtifactType),
        overlapping_object_output_binding,
        nonoverlapping_object_output_binding,
        overlapping_outline_output_binding,
        nonoverlapping_outline_output_binding,
        overlap_style_binding,
        num_control_points_binding,
        SettingToKeywordBinding(
            overlap_weight_setting,
            "overlap_weight",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            leftover_weight_setting,
            "leftover_weight",
            parse_cellprofiler_float,
        ),
        SettingToKeywordBinding(
            retain_overlapping_outline_setting,
            "retain_overlapping_outline",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            overlapping_outline_colormap_setting,
            "overlapping_outline_colormap",
        ),
        SettingToKeywordBinding(
            retain_nonoverlapping_outline_setting,
            "retain_nonoverlapping_outline",
            parse_cellprofiler_bool,
        ),
    )
    training_parameter_tags: ClassVar[tuple[tuple[str, str, type], ...]] = (
        ("min-area", "min_worm_area", float),
        ("max-area", "max_worm_area", float),
        ("cost-threshold", "cost_threshold", float),
        ("num-control-points", "num_control_points", int),
        ("max-radius", "max_radius", float),
        ("max-skel-length", "max_skel_length", float),
        ("min-path-length", "min_path_length", float),
        ("max-path-length", "max_path_length", float),
        ("median-worm-area", "median_worm_area", float),
        ("overlap-weight", "overlap_weight", float),
        ("leftover-weight", "leftover_weight", float),
    )
    training_vector_tags: ClassVar[tuple[tuple[str, str], ...]] = (
        ("mean-angles", "mean_angles"),
        ("radii-from-training", "radii_from_training"),
    )
    training_matrix_tags: ClassVar[tuple[tuple[str, str], ...]] = (
        ("inv-angles-covariance-matrix", "inv_angles_covariance_matrix"),
    )

    @classmethod
    def overlap_output_strategy(
        cls,
        module: ModuleBlock,
    ) -> OverlapStyle:
        """Return the nominal output topology selected by the module settings."""

        return coerce_overlap_style(
            required_setting_value(module, cls.overlap_style_setting)
        )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Return object and outline outputs active for the overlap style."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        object_outputs = cls.overlap_output_strategy(module).select(
            overlapping=cls.overlapping_object_output_binding,
            nonoverlapping=cls.nonoverlapping_object_output_binding,
        )
        outline_outputs = cls.overlap_output_strategy(module).select(
            overlapping=(
                cls.overlapping_outline_output_binding
                if cls._retains_outline(
                    module,
                    cls.retain_overlapping_outline_setting,
                )
                else None
            ),
            nonoverlapping=(
                cls.nonoverlapping_outline_output_binding
                if cls._retains_outline(
                    module,
                    cls.retain_nonoverlapping_outline_setting,
                )
                else None
            ),
        )
        selected = frozenset(
            (*object_outputs, *(item for item in outline_outputs if item is not None))
        )
        declared_outputs = frozenset(
            cls.declared_artifact_bindings(plan_type=ArtifactOutputPlan)
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in declared_outputs or binding in selected
        )

    @classmethod
    def _retains_outline(
        cls,
        module: ModuleBlock,
        setting_name: str,
    ) -> bool:
        value = optional_setting_value(module, setting_name)
        return value is not None and parse_cellprofiler_bool(value)

    @classmethod
    def resolve_function(
        cls,
        module: ModuleBlock,
        *,
        contract,
        source_bindings,
    ) -> Callable[..., object]:
        """Select the callable whose static label ABI matches the overlap style."""

        del contract, source_bindings
        return cls.require_callable(cls.overlap_output_strategy(module).callable_name)

    @classmethod
    def bind_settings(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> BoundModuleSettings:
        """Expand one training model into ordinary typed callable kwargs."""

        execution_mode = optional_setting_value(module, cls.execution_mode_setting)
        if execution_mode is not None and execution_mode.casefold() != "untangle":
            raise NotImplementedError("UntangleWorms training mode is interactive.")
        use_training_weights = optional_setting_value(
            module,
            cls.use_training_weights_setting,
        )
        if use_training_weights is not None and not parse_cellprofiler_bool(
            use_training_weights
        ):
            raise NotImplementedError(
                "UntangleWorms custom percentile/factor weights are not supported."
            )
        maximum_complexity = optional_setting_value(
            module,
            cls.maximum_complexity_setting,
        )
        if (
            maximum_complexity is not None
            and maximum_complexity.casefold() != "process all clusters"
        ):
            raise NotImplementedError(
                "UntangleWorms custom cluster complexity is not supported."
            )

        training_kwargs = cls.training_parameter_kwargs(module, binder=binder)
        if use_training_weights is not None and not training_kwargs:
            raise FileNotFoundError(
                f"UntangleWorms({module.module_num}) could not load training model "
                f"{optional_setting_value(module, cls.training_file_name_setting)!r}."
            )
        bound = cls._bind_declared_settings(module, binder=binder)
        bound = bound.with_kwargs(training_kwargs).with_consumed_settings(
            cls.execution_mode_setting,
            cls.training_file_location_setting,
            cls.training_file_name_setting,
            cls.use_training_weights_setting,
            cls.maximum_complexity_setting,
            cls.custom_complexity_setting,
            *cls.training_adjustment_settings,
        )
        return cls._finalize_bound_settings(module, binder=binder, bound=bound)

    @classmethod
    def measurement_record_rows(
        cls, request: CellProfilerOutputRecordRequest
    ) -> ColumnarRows:
        rows = measurement_table_rows(request.output_value)
        object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
        object_number_field = MeasurementRowAxisField.OBJECT_NUMBER.value
        field_names = frozenset(field_spec.name for field_spec in rows.fields)
        row_batches: list[ColumnarRows] = []
        if rows.row_count():
            if (
                object_name_field in field_names
                or object_number_field not in field_names
            ):
                row_batches.append(rows)
            else:
                row_batches.extend(
                    QualifiedMeasurementColumnarRows(
                        rows,
                        (
                            MeasurementRowQualifier(
                                field_name=object_name_field,
                                value=object_name,
                            ),
                        ),
                    )
                    for object_name in (
                        object_spec.name
                        for object_spec in cls.measurement_object_output_specs_for_request(
                            request
                        )
                    )
                )
        row_batches.append(super().measurement_record_rows(request))
        return ConcatenatedColumnarRows(tuple(row_batches))

    @classmethod
    def training_parameter_kwargs(
        cls,
        module: ModuleBlock,
        *,
        binder: SettingsBinder,
    ) -> dict[str, float | int | tuple[Any, ...]]:
        file_name = optional_setting_value(module, cls.training_file_name_setting)
        if not file_name:
            return {}
        training_path = binder.resolve_source_file(file_name)
        doc = parse(str(training_path))
        kwargs: dict[str, float | int | tuple[Any, ...]] = {}
        for tag_name, parameter_name, coerce in cls.training_parameter_tags:
            elements = doc.documentElement.getElementsByTagName(tag_name)
            if len(elements) != 1:
                continue
            text = "".join(
                (
                    node.data
                    for node in elements[0].childNodes
                    if node.nodeType == doc.TEXT_NODE
                )
            ).strip()
            if text:
                kwargs[parameter_name] = (
                    coerce(float(text)) if coerce is int else coerce(text)
                )
        for tag_name, parameter_name in cls.training_vector_tags:
            values = cls.xml_vector_values(doc, tag_name)
            if values:
                kwargs[parameter_name] = values
        for tag_name, parameter_name in cls.training_matrix_tags:
            rows = cls.xml_matrix_values(doc, tag_name)
            if rows:
                kwargs[parameter_name] = rows
        return kwargs

    @classmethod
    def xml_vector_values(cls, doc: Any, tag_name: str) -> tuple[float, ...]:
        elements = doc.documentElement.getElementsByTagName(tag_name)
        if len(elements) != 1:
            return ()
        return tuple(
            (
                cls.xml_float(value_element, doc)
                for value_element in elements[0].getElementsByTagName("value")
            )
        )

    @classmethod
    def xml_matrix_values(
        cls, doc: Any, tag_name: str
    ) -> tuple[tuple[float, ...], ...]:
        elements = doc.documentElement.getElementsByTagName(tag_name)
        if len(elements) != 1:
            return ()
        return tuple(
            (
                tuple(
                    (
                        cls.xml_float(value_element, doc)
                        for value_element in values_element.getElementsByTagName(
                            "value"
                        )
                    )
                )
                for values_element in elements[0].getElementsByTagName("values")
            )
        )

    @staticmethod
    def xml_float(element: Any, doc: Any) -> float:
        text = "".join(
            (node.data for node in element.childNodes if node.nodeType == doc.TEXT_NODE)
        ).strip()
        return float(text)

for _function_name in UntangleWormsModule.declared_function_names():
    set_signature_analysis_target(
        UntangleWormsModule.require_callable(_function_name),
        _execute_untangle_worms,
    )

del _function_name



class _StraightenWormControlPointsRuntimeParameter(OptionalArrayRuntimeParameter):
    """Runtime-bound control points reconstructed from producer measurements."""

    parameter_name = "control_points"


class StraightenWormsModule(
    WormTrainingFileSettingsMixin,
    DeclaredObjectsInputOutputBindingsMixin,
    DeclaredImageInputOutputBindingsMixin,
    ObjectArtifactInputModule,
    LabelDimensionObjectArtifactOutputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "StraightenWorms"
    function_name = "straighten_worms"
    group_by_role = TileAxis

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
    input_objects_runtime_parameter_name = "worm_labels"
    input_image_repeated = True
    output_image_repeated = True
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
    normalized_control_points = (
        control_points_for_label_image(label_plane, num_control_points)
        if control_points is None
        else normalize_straighten_worm_control_points(control_points, num_control_points)
    )
    alignment_request = StraightenWormsSliceRequest(
        image=image_stack[alignment_image_index],
        labels=label_plane,
        control_points=normalized_control_points,
        worm_width=worm_width,
        num_control_points=num_control_points,
        flip_mode=flip_mode,
        measure_intensity=measure_intensity,
        slice_index=alignment_image_index,
    )
    placements = alignment_request.planned_placements()
    straightened_images: list[RuntimeArrayData] = []
    straightened_labels: np.ndarray | None = None
    measurement_batches: list[ColumnarRows] = []
    for slice_index in range(image_stack.shape[0]):
        slice_image, slice_labels, measurements = alignment_request.for_slice(
            image=image_stack[slice_index],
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
