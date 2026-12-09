from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import replace
from enum import Enum
from typing import Any, ClassVar

import numpy as np
from arraypipe.artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.payload_relations import InputStackBroadcastSourceRelation
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.memory.decorators import numpy
from arraypipe.payload.runtime_array_values import RuntimeArrayData
from arraypipe.payload.runtime_image_values import ImagePayload
from arraypipe.pipeline.function_contracts import special_inputs
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import EnumKeyedStrategyMixin

from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock, ModuleSetting
from openhcs.interop.cellprofiler.setting_names import setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    coerce_cellprofiler_enum,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.shared._backend import MethodKeyedStrategy


class IlluminationCorrectionMethod(Enum):
    DIVIDE = "divide"
    SUBTRACT = "subtract"


class CorrectIlluminationApplyModule(CellProfilerModule):
    module_name = "CorrectIlluminationApply"
    function_name = "correct_illumination_apply"

    input_image_setting = "Select the input image"
    output_image_setting = "Name the output image"
    illumination_function_setting = "Select the illumination function"
    method_setting = "Select how the illumination function is applied"
    truncate_low_setting = "Set output image values less than 0 equal to 0?"
    truncate_high_setting = "Set output image values greater than 1 equal to 1?"
    input_image_binding = SettingToKeywordBinding.input(
        input_image_setting, ImageArtifactType
    )
    illumination_function_binding = SettingToKeywordBinding.input(
        illumination_function_setting,
        ImageArtifactType,
        runtime_parameter_name="illumination_function",
    )
    output_image_binding = SettingToKeywordBinding.output(
        output_image_setting, ImageArtifactType
    )
    setting_bindings: ClassVar[tuple[SettingToKeywordBinding, ...]] = (
        input_image_binding,
        illumination_function_binding,
        output_image_binding,
        SettingToKeywordBinding(
            method_setting,
            "method",
            cellprofiler_enum_setting_parser(IlluminationCorrectionMethod),
        ),
        SettingToKeywordBinding(
            truncate_low_setting,
            "truncate_low",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            truncate_high_setting,
            "truncate_high",
            parse_cellprofiler_bool,
        ),
    )

    @classmethod
    def finalize_artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        inputs = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        image_names = setting_values(module, cls.input_image_setting)
        illumination_names = setting_values(
            module,
            cls.illumination_function_setting,
        )
        if not illumination_names:
            return inputs.specs
        if len(image_names) != len(illumination_names):
            raise ValueError(
                f"Module {module.name}({module.module_num}) requires one "
                "illumination function for each input image."
            )
        related_inputs = ArtifactSpecCollection(
            illumination.with_group_scope_relation(
                InputStackBroadcastSourceRelation(source=image.ref()),
            )
            for image_name, illumination_name in zip(
                image_names,
                illumination_names,
                strict=True,
            )
            for image in (
                inputs.require_by_name_and_artifact_type(
                    image_name,
                    ImageArtifactType,
                ),
            )
            for illumination in (
                inputs.require_by_name_and_artifact_type(
                    illumination_name,
                    ImageArtifactType,
                ),
            )
            if illumination.ref() != image.ref()
        ).unique(conflict_context="illumination stack-broadcast input")
        replacements = {spec.ref(): spec for spec in related_inputs}
        return tuple(replacements.get(spec.ref(), spec) for spec in inputs.specs)

    @classmethod
    def artifact_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        binding,
        name,
        artifact_inputs: ArtifactSpecCollection,
        output_position: int,
    ):
        del (
            invocation_key,
            step_context,
            binding,
        )
        image_names = setting_values(module, cls.input_image_setting)
        if not image_names or output_position >= len(image_names):
            raise ValueError(
                f"Module {module.name}({module.module_num}) output {name!r} at "
                f"position {output_position} has no corresponding input image."
            )
        source = artifact_inputs.require_by_name_and_artifact_type(
            image_names[output_position],
            ImageArtifactType,
        )
        return (SourceStackLineageSourceRelation(source=source.ref()),)

    @classmethod
    def invocation_module_blocks(cls, module: ModuleBlock) -> tuple[ModuleBlock, ...]:
        """Keep each repeated image/function/output tuple as one invocation."""

        image_names = setting_values(module, cls.input_image_setting)
        illumination_names = setting_values(module, cls.illumination_function_setting)
        output_names = setting_values(module, cls.output_image_setting)
        pair_count = len(image_names)
        if (
            pair_count <= 1
            or len(illumination_names) != pair_count
            or len(output_names) != pair_count
        ):
            return super().invocation_module_blocks(module)

        pair_setting_names = {
            cls.input_image_setting,
            cls.illumination_function_setting,
            cls.output_image_setting,
            cls.method_setting,
            cls.truncate_low_setting,
            cls.truncate_high_setting,
        }
        split_blocks: list[ModuleBlock] = []
        for pair_index in range(pair_count):
            occurrences: dict[str, int] = {}
            records: list[ModuleSetting] = []
            for record in module.iter_settings():
                if record.name not in pair_setting_names:
                    records.append(record)
                    continue
                values = module.get_setting_values(record.name)
                if len(values) != pair_count:
                    records.append(record)
                    continue
                occurrence = occurrences.get(record.name, 0)
                occurrences[record.name] = occurrence + 1
                if occurrence == pair_index:
                    records.append(record)
            module_num = module.module_num * 1000 + pair_index + 1
            split_blocks.append(
                replace(
                    module,
                    module_num=module_num,
                    setting_records=records,
                    metadata={**module.metadata, "module_num": str(module_num)},
                )
            )
        return tuple(split_blocks)

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        repeated_kwargs: dict[str, Any] = {}
        method_values = setting_values(module, cls.method_setting)
        if len(method_values) > 1:
            repeated_kwargs["method"] = tuple(
                coerce_cellprofiler_enum(IlluminationCorrectionMethod, value)
                for value in method_values
            )
        repeated_kwargs.update(
            cls._repeated_bool_setting(
                module,
                cls.truncate_low_setting,
                "truncate_low",
            )
        )
        repeated_kwargs.update(
            cls._repeated_bool_setting(
                module,
                cls.truncate_high_setting,
                "truncate_high",
            )
        )
        return bound.with_kwargs(repeated_kwargs)

    @staticmethod
    def _repeated_bool_setting(
        module: ModuleBlock, setting_name: str, parameter_name: str
    ) -> dict[str, tuple[bool, ...]]:
        values = setting_values(module, setting_name)
        if len(values) <= 1:
            return {}
        return {
            parameter_name: tuple((parse_cellprofiler_bool(value) for value in values))
        }


class IlluminationCorrectionStrategy(
    MethodKeyedStrategy,
    EnumKeyedStrategyMixin[IlluminationCorrectionMethod], ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal correction implementation for one CellProfiler method."""

    method: ClassVar[IlluminationCorrectionMethod]

    @abstractmethod
    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        """Apply the correction method."""


class DivideIlluminationCorrectionStrategy(IlluminationCorrectionStrategy):
    method = IlluminationCorrectionMethod.DIVIDE

    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        output_dtype = np.result_type(image_pixels, illumination_function, 1e-10)
        output = np.empty(image_pixels.shape, dtype=output_dtype)
        nonzero = illumination_function != 0
        np.divide(image_pixels, illumination_function, out=output, where=nonzero)
        if not np.all(nonzero):
            np.divide(
                image_pixels, output_dtype.type(1e-10), out=output, where=~nonzero
            )
        return output


class SubtractIlluminationCorrectionStrategy(IlluminationCorrectionStrategy):
    method = IlluminationCorrectionMethod.SUBTRACT

    def apply(
        self, image_pixels: np.ndarray, illumination_function: np.ndarray
    ) -> np.ndarray:
        output = np.empty(
            image_pixels.shape,
            dtype=np.result_type(image_pixels, illumination_function, 0.0),
        )
        np.subtract(image_pixels, illumination_function, out=output)
        return output


@numpy(contract=Pure2DContract)
@special_inputs("illumination_function")
def correct_illumination_apply(
    image: ImagePayload,
    *,
    illumination_function: RuntimeArrayData,
    method: IlluminationCorrectionMethod = IlluminationCorrectionMethod.DIVIDE,
    truncate_low: bool = True,
    truncate_high: bool = True,
) -> RuntimeArrayData:
    """Apply one illumination artifact to one runtime image slice.

    Args:
        illumination_function: Correction-function image with the same shape as
            the input, divided into or subtracted from it according to ``method``.
    """

    image_pixels = np.asarray(image.data)
    illumination_pixels = np.asarray(ImagePayload.of(illumination_function).data)
    if image_pixels.shape != illumination_pixels.shape:
        raise ValueError(
            f"Input image shape {image_pixels.shape} and illumination function "
            f"shape {illumination_pixels.shape} must be equal."
        )
    output_pixels = IlluminationCorrectionStrategy.for_enum_member(method).apply(
        image_pixels, illumination_pixels
    )
    if truncate_low:
        np.maximum(output_pixels, 0.0, out=output_pixels)
    if truncate_high:
        np.minimum(output_pixels, 1.0, out=output_pixels)
    mask = image.mask
    return (
        image.metadata
        .without_unit_interval_intensity_scale()
        .payload_with(
            output_pixels, None if mask is None else np.asarray(mask, dtype=bool)
        )
    )
