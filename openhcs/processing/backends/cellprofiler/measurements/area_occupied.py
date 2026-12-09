"""
Converted from CellProfiler: MeasureImageAreaOccupied
Measures the total area in an image that is occupied by objects or foreground.
"""
from __future__ import annotations

from openhcs.core.callable.callable_request_decorators import processing_prepare
from openhcs.core.callable.function_pattern_syntax import (
    FunctionInvocationKey,
    NormalizedFunctionItem,
)
from openhcs.core.callable.object_label_execution_modes import FullStackLabels
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.object_labels.object_label_storage import object_label_dense_array
from openhcs.core.payload.field_spec import FieldSpec

from dataclasses import dataclass, replace
from typing import ClassVar, Sequence, Tuple

import numpy as np

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.kinds import (
    ImageArtifactType,
    ObjectLabelsArtifactType,
)
from openhcs.core.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from openhcs.core.memory.decorators import numpy
from openhcs.core.pipeline.function_contracts import (
    composed_image_payload,
    object_label_input_execution_mode,
    runtime_bound_parameters,
    special_inputs,
)
from openhcs.core.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    RuntimeMeasurementFeature,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_measurement_artifact_declarations import SourceQualifiedMeasurementFeatureModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.runtime.field_derived_measurement_features import FieldDerivedMeasurementFeatureModule
from openhcs.interop.cellprofiler.runtime.measurement_record_mixins import (
    NoObjectNameMeasurementRecordMixin,
    SourceQualifiedInputPayloadMeasurementRecordMixin,
)
from openhcs.interop.cellprofiler.runtime.measurement_rows import (
    ModuleOwnedResultMeasurementRows,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    block_setting_value,
    normalized_symbol_name,
    repeating_setting_blocks,
    setting_name_matches,
    setting_names,
    setting_values,
    split_symbol_names,
)
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.core.callable.processing_contracts import (
    FlexibleContract,
    Pure3DContract,
)
from openhcs.core.payload.runtime_image_values import ImagePayload

from openhcs.core.callable.invocation_artifacts import ArtifactDeclarationStepContext
from openhcs.processing.backends.cellprofiler.measurements.area_occupied_requests import (
    AreaOccupiedMeasurement,
    AreaOccupiedRow,
    AreaOccupiedRowsRuntimeParameter,
    AreaOccupiedRuntimeInputPolicy,
    BinaryAreaOccupiedRequest,
    ObjectLabelsAreaOccupiedRequest,
    OperandChoice,
    SurfaceAreaRequest,
    VolumeOccupiedMeasurement,
    VolumeOccupiedRequest,
    VolumeOccupiedVoxelSpacingInput,
    _binary_images_from_payload,
)




class MeasureImageAreaOccupiedBinaryModule(
    AreaOccupiedRuntimeInputPolicy,
    NoObjectNameMeasurementRecordMixin,
    SourceQualifiedInputPayloadMeasurementRecordMixin,
    FieldDerivedMeasurementFeatureModule,
    SourceQualifiedMeasurementFeatureModule,
    ObjectArtifactInputModule,
    MeasurementArtifactOutputModule,
):
    module_name = "MeasureImageAreaOccupiedBinary"
    function_name = "measure_image_area_occupied"
    validated = True
    aliases = ("MeasureImageAreaOccupied",)
    function_variants = (
        "measure_image_volume_occupied_binary",
        "measure_image_volume_occupied_objects",
    )
    confidence = 1.0
    measurement_category_prefixes = (("area", "occupied"),)
    measurement_feature_family = "AreaOccupied"
    ignored_settings = ("Hidden",)

    class MeasurementFeature(RuntimeMeasurementFeature):
        """Feature families emitted by MeasureImageAreaOccupied."""

        AREA_OCCUPIED = "AreaOccupied"
        PERIMETER = "Perimeter"
        TOTAL_AREA = "TotalArea"

    @dataclass(frozen=True, slots=True)
    class MeasurementRows(ModuleOwnedResultMeasurementRows):
        """Project AreaOccupied result records into source-qualified CP features."""

        default_source_image_name: str | None = None

        @classmethod
        def for_request(cls, module_type, request):
            return cls(
                request.output_value,
                module_type=module_type,
                default_source_image_name=request.source.source_image_name,
            )

        def rows(self) -> MeasurementSparseColumnarRows:
            source_rows = self.results
            source_fields = {
                field_spec.name: field_spec for field_spec in source_rows.fields
            }
            axis_names = MeasurementRowAxisField.field_names()
            feature_fields = tuple(
                field_spec
                for field_spec in source_rows.fields
                if field_spec.name not in axis_names
            )
            projected_rows: list[dict[str, object]] = []
            slice_field_name = MeasurementRowAxisField.SLICE_INDEX.value
            source_field_name = MeasurementRowAxisField.SOURCE_IMAGE_NAME.value
            projected_fields: list[FieldSpec] = [
                source_fields[slice_field_name],
                FieldSpec(source_field_name, str, required=False),
            ]
            for source_record in source_rows.iter_row_mappings():
                source_image_name = source_record.get(
                    source_field_name,
                    self.default_source_image_name,
                )
                if source_image_name is None:
                    raise ValueError(
                        "MeasureImageAreaOccupied requires exact source-image "
                        "ownership for every measurement row."
                    )
                source_image_name = str(source_image_name)
                projected_row = {
                    slice_field_name: source_record[slice_field_name],
                    source_field_name: source_image_name,
                }
                for field_spec in feature_fields:
                    feature_name = self.module_type.measurement_feature_name(
                        field_spec.name,
                        source_image_name,
                    )
                    projected_row[feature_name] = source_record[field_spec.name]
                    projected_fields.append(
                        FieldSpec(feature_name, field_spec.dtype, required=False)
                    )
                projected_rows.append(projected_row)
            return MeasurementSparseColumnarRows.from_rows(
                projected_rows,
                fields=FieldSpec.merge_exact(
                    (projected_fields,),
                    context="MeasureImageAreaOccupied fields",
                ),
            )

    mode_setting = SettingNameFamily(
        "Measure the area occupied in a binary image, or in objects?",
        aliases=("Measure the area occupied by",),
    )
    binary_image_setting = SettingNameFamily(
        "Select a binary image to measure", aliases=("Select binary images to measure",)
    )
    objects_setting = SettingNameFamily(
        "Select objects to measure", aliases=("Select object sets to measure",)
    )
    operand_choices_binding = SettingToKeywordBinding(
        mode_setting,
        "operand_choices",
    )
    binary_image_binding = SettingToKeywordBinding.input(
        binary_image_setting, ImageArtifactType, repeated=True
    )
    objects_binding = SettingToKeywordBinding.input(
        objects_setting,
        ObjectLabelsArtifactType,
        runtime_parameter_name="object_labels",
        repeated=True,
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        binary_image_binding,
        objects_binding,
        operand_choices_binding,
    )

    @classmethod
    def postprocess_bound_settings(
        cls,
        module: ModuleBlock,
        bound: BoundModuleSettings,
    ) -> BoundModuleSettings:
        rows = cls.measurement_rows(module)
        kwargs: dict[str, object] = {
            cls.operand_choices_binding.require_parameter_name(): tuple(
                row.operand for row in rows
            ),
        }
        for binding, operand in (
            (cls.binary_image_binding, OperandChoice.BINARY_IMAGE),
            (cls.objects_binding, OperandChoice.OBJECTS),
        ):
            names = tuple(row.input_name for row in rows if row.operand is operand)
            if names:
                kwargs[binding.require_parameter_name()] = (
                    names[0] if len(names) == 1 else names
                )
        return bound.with_kwargs(kwargs)

    @classmethod
    def _operand_choices(
        cls,
        module: ModuleBlock,
    ) -> tuple[OperandChoice, ...]:
        operands = tuple(
            cls._operand_from_literal(value)
            for value in setting_values(module, cls.mode_setting)
        )
        if not operands:
            raise ValueError(
                "MeasureImageAreaOccupied requires at least one operand choice."
            )
        return operands

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        operands = frozenset(cls._operand_choices(module))
        return tuple(
            binding
            for binding in bindings
            if OperandChoice.BINARY_IMAGE in operands
            or binding is not cls.binary_image_binding
            if OperandChoice.OBJECTS in operands or binding is not cls.objects_binding
        )

    @classmethod
    def finalize_module_blocks_for_invocation(
        cls,
        blocks,
        *,
        invocation: NormalizedFunctionItem,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ModuleBlock, ...]:
        """Reconstruct ordered AreaOccupied rows from public behavior and flow."""

        blocks = super().finalize_module_blocks_for_invocation(
            blocks,
            invocation=invocation,
            step_context=step_context,
        )
        reconstructed_blocks = tuple(
            reconstructed
            for block in blocks
            if (reconstructed := cls._block_with_measurement_rows(block)) is not None
        )
        return reconstructed_blocks

    @classmethod
    def _block_with_measurement_rows(cls, block: ModuleBlock) -> ModuleBlock | None:
        operands = cls._operand_choices(block)
        binary_names = cls._row_names(
            block,
            setting=cls.binary_image_setting,
        )
        object_names = cls._row_names(
            block,
            setting=cls.objects_setting,
        )
        if len(binary_names) != sum(
            operand.is_binary_image for operand in operands
        ) or len(object_names) != sum(
            operand.is_objects for operand in operands
        ):
            return None
        binary_iter = iter(binary_names)
        object_iter = iter(object_names)

        records: list[ModuleSetting] = []
        records.extend(
            record
            for record in block.iter_settings()
            if not (
                setting_name_matches(
                    record.name,
                    cls.operand_choices_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.binary_image_binding.setting_name,
                )
                or setting_name_matches(
                    record.name,
                    cls.objects_binding.setting_name,
                )
            )
        )
        for operand in operands:
            input_name = operand.next_item(
                binary_iter=binary_iter,
                objects_iter=object_iter,
            )
            records.extend(
                cls._setting_records_for_row(
                    operand,
                    input_name=input_name,
                )
            )
        return replace(
            block,
            setting_records=records,
        )

    @classmethod
    def _row_names(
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

    @classmethod
    def measurement_rows(cls, module: ModuleBlock) -> tuple[AreaOccupiedRow, ...]:
        rows: list[AreaOccupiedRow] = []
        for block in repeating_setting_blocks(
            module.iter_settings(), start_name=cls.mode_setting
        ):
            rows.extend(cls._expanded_rows_from_block(module, block))
        return tuple(rows)

    @classmethod
    def _expanded_rows_from_block(
        cls, module: ModuleBlock, block: Sequence[ModuleSetting]
    ) -> tuple[AreaOccupiedRow, ...]:
        operand = cls._operand_from_literal(
            block_setting_value(block, cls.mode_setting)
        )
        binary_image_name = normalized_symbol_name(
            block_setting_value(block, cls.binary_image_setting)
        )
        objects_name = normalized_symbol_name(
            block_setting_value(block, cls.objects_setting)
        )
        input_name = cls._input_name_for_operand(
            module,
            operand,
            binary_image_name=binary_image_name,
            objects_name=objects_name,
        )
        expanded_input_names = cls._expanded_input_names(
            module, operand, input_name=input_name, block=block
        )
        return tuple(
            (
                AreaOccupiedRow(
                    operand=operand,
                    input_name=expanded_input_name,
                )
                for expanded_input_name in expanded_input_names
            )
        )

    @classmethod
    def _operand_from_literal(cls, value: str) -> OperandChoice:
        try:
            return OperandChoice.from_literal(value)
        except ValueError as exc:
            raise ValueError(
                f"Unsupported MeasureImageAreaOccupied mode {value!r}."
            ) from exc

    @classmethod
    def _setting_records_for_row(
        cls,
        operand: OperandChoice,
        *,
        input_name: str,
    ) -> tuple[ModuleSetting, ...]:
        binary_image_name = operand.choose(binary_value=input_name, objects_value="None")
        objects_name = operand.choose(binary_value="None", objects_value=input_name)
        return (
            ModuleSetting(
                setting_names(cls.mode_setting)[0],
                operand.cellprofiler_mode_label,
            ),
            ModuleSetting(
                setting_names(cls.binary_image_setting)[0], binary_image_name
            ),
            ModuleSetting(setting_names(cls.objects_setting)[0], objects_name),
        )

    @classmethod
    def _input_name_for_operand(
        cls,
        module: ModuleBlock,
        operand: OperandChoice,
        *,
        binary_image_name: str | None,
        objects_name: str | None,
    ) -> str:
        input_name = operand.choose(
            binary_value=binary_image_name,
            objects_value=objects_name,
        )
        if input_name is None:
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an area-occupied row with no {operand.role_label} input."
            )
        return input_name

    @classmethod
    def _expanded_input_names(
        cls,
        module: ModuleBlock,
        operand: OperandChoice,
        *,
        input_name: str,
        block: Sequence[ModuleSetting],
    ) -> tuple[str, ...]:
        setting = operand.choose(
            binary_value=cls.binary_image_setting,
            objects_value=cls.objects_setting,
        )
        names = split_symbol_names(block_setting_value(block, setting))
        if not names:
            raise ValueError(
                f"Module {module.name}({module.module_num}) has an area-occupied "
                f"row whose selected input {input_name!r} cannot be reconstructed."
            )
        return names

    @classmethod
    def artifact_contract_inputs(
        cls,
        module: ModuleBlock,
        *,
        invocation_key: FunctionInvocationKey,
        step_context: ArtifactDeclarationStepContext,
    ) -> tuple[ArtifactSpec, ...]:
        """Preserve mixed image/object row order for runtime row alignment."""

        rows = cls.measurement_rows(module)
        if not rows:
            raise ValueError(
                f"Module {module.name}({module.module_num}) declares no MeasureImageAreaOccupied measurement rows."
            )
        return tuple(
            cls.require_available_artifact_input(
                module,
                binding=row.operand.choose(
                    binary_value=cls.binary_image_binding,
                    objects_value=cls.objects_binding,
                ),
                name=row.input_name,
                invocation_key=invocation_key,
                step_context=step_context,
            )
            for row in rows
        )


@composed_image_payload
@numpy(contract=FlexibleContract)
@special_inputs("object_labels")
@runtime_bound_parameters(
    AreaOccupiedRowsRuntimeParameter,
    SliceIndexRuntimeParameter,
)
def measure_image_area_occupied(
    image: ImagePayload,
    *,
    operand_choices: Sequence[OperandChoice] = (OperandChoice.BINARY_IMAGE,),
    area_occupied_rows: Sequence[AreaOccupiedRow] = (),
    object_labels: Sequence[ObjectLabelValue] = (),
    slice_by_slice: bool = True,
    slice_index: int | None = None,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """Measure area occupied for ordered binary-image and object rows.

    Args:
        object_labels: Object-label planes for rows whose operand is an object
            set, in the same order as those rows in ``area_occupied_rows``.
    """
    rows = tuple(area_occupied_rows)
    if not rows:
        raise ValueError(
            "MeasureImageAreaOccupied requires runtime-bound AreaOccupiedRow "
            "declarations."
        )
    if any(False for row in rows):
        raise TypeError(
            "MeasureImageAreaOccupied area_occupied_rows must contain only "
            "AreaOccupiedRow values."
        )
    configured_operands = tuple(operand_choices)
    row_operands = tuple(row.operand for row in rows)
    if configured_operands != row_operands:
        raise ValueError(
            "MeasureImageAreaOccupied runtime rows do not match configured "
            f"operand choices: {row_operands!r} != {configured_operands!r}."
        )
    binary_images = _binary_images_from_payload(
        image,
        tuple(row.input_name for row in rows if row.operand.is_binary_image),
    )
    expected_object_rows = sum(row.operand.is_objects for row in rows)
    if len(object_labels) != expected_object_rows:
        raise ValueError(
            "MeasureImageAreaOccupied object_labels count must match object rows: "
            f"got {len(object_labels)} object label input(s) for "
            f"{expected_object_rows} object row(s) from "
            f"operand_choices={tuple(row.operand.value for row in rows)!r}, "
            f"row_sources={tuple(row.input_name for row in rows)!r}; "
            f"object_labels_type={type(object_labels).__name__}, "
            f"object_label_item_types={tuple(type(label).__name__ for label in object_labels)!r}."
        )
    binary_iter = iter(binary_images)
    object_iter = iter(object_labels)
    measurement_slice_index = 0 if slice_index is None else int(slice_index)
    measurements = [
        row.operand.choose(
            binary_value=lambda: BinaryAreaOccupiedRequest(
                image=next(binary_iter),
                slice_index=measurement_slice_index,
                source_image_name=row.input_name,
            ).measure(),
            objects_value=lambda: ObjectLabelsAreaOccupiedRequest(
                labels=next(object_iter),
                slice_index=measurement_slice_index,
                source_image_name=row.input_name,
            ).measure(),
        )()
        for row in rows
    ]
    measurement_rows = DataclassMeasurementColumnarRows(
        tuple(measurements),
        row_type=AreaOccupiedMeasurement,
    )
    return (image, measurement_rows)


@numpy(contract=Pure3DContract)
def measure_image_volume_occupied_binary(
    image: np.ndarray, spacing: VolumeOccupiedVoxelSpacingInput = None
) -> Tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """
    Measure volume occupied by foreground in a 3D binary image.

    Args:
        image: 3D binary image (D, H, W) where foreground > 0

    Returns:
        Tuple of original image and exact volume-measurement rows.
    """
    binary_mask = image > 0
    volume_occupied = float(np.sum(binary_mask))
    if volume_occupied > 0:
        surface_area_value = SurfaceAreaRequest(
            binary_mask.astype(np.int32), spacing=spacing
        ).surface_area()
    else:
        surface_area_value = 0.0
    total_volume = float(np.prod(image.shape))
    measurement = VolumeOccupiedRequest(
        volume_occupied=volume_occupied,
        surface_area=surface_area_value,
        total_volume=total_volume,
    ).measurement()
    return (
        image,
        DataclassMeasurementColumnarRows(
            (measurement,),
            row_type=VolumeOccupiedMeasurement,
        ),
    )


@numpy(contract=Pure3DContract)
@object_label_input_execution_mode(FullStackLabels)
@special_inputs(
    MeasureImageAreaOccupiedBinaryModule.objects_binding.require_runtime_parameter_name()
)
def measure_image_volume_occupied_objects(
    image: np.ndarray,
    object_labels: ObjectLabelValue,
    spacing: VolumeOccupiedVoxelSpacingInput = None,
) -> Tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """
    Measure volume occupied by labeled objects in 3D.

    Args:
        image: 3D intensity image (D, H, W)
        object_labels: 3D label image from segmentation (D, H, W)

    Returns:
        Tuple of original image and exact volume-measurement rows.
    """
    labels_array = object_label_dense_array(object_labels, dtype=np.int32)
    if labels_array.ndim != 3 or labels_array.shape != np.asarray(image).shape:
        raise ValueError(
            "MeasureImageVolumeOccupied requires labels already projected into "
            f"the 3-D image domain; got image {np.asarray(image).shape!r} and "
            f"labels {labels_array.shape!r}."
        )
    volume_occupied = float(np.count_nonzero(labels_array))
    if volume_occupied > 0:
        surface_area_value = SurfaceAreaRequest(
            labels_array, spacing=spacing
        ).surface_area()
    else:
        surface_area_value = 0.0
    total_volume = float(np.prod(labels_array.shape))
    measurement = VolumeOccupiedRequest(
        volume_occupied=volume_occupied,
        surface_area=surface_area_value,
        total_volume=total_volume,
    ).measurement()
    return (
        image,
        DataclassMeasurementColumnarRows(
            (measurement,),
            row_type=VolumeOccupiedMeasurement,
        ),
    )


@processing_prepare(measure_image_area_occupied)
def _prepare_measure_image_area_occupied() -> None:
    """Compile reusable area/perimeter kernels before timed execution."""
    binary = np.zeros((64, 64), dtype=np.float32)
    binary[8:40, 12:48] = 1.0
    labels = np.zeros((64, 64), dtype=np.int32)
    labels[8:24, 8:24] = 1
    labels[32:56, 32:56] = 2
    BinaryAreaOccupiedRequest(binary).measure()
    ObjectLabelsAreaOccupiedRequest(labels).measure()
