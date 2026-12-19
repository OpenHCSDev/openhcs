"""ImageMath operation semantics for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.array_artifacts.payload_kinds import ImageArtifactType
from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.array_callable.function_pattern_syntax import FunctionInvocationKey
from arraypipe.array_callable.processing_contracts import FlexibleContract
from arraypipe.memory.decorators import numpy as numpy_decorator
from arraypipe.payload.runtime_array_values import RuntimeArrayData, array_geometry
from arraypipe.payload.runtime_image_values import (
    ImagePayload,
    ImagePayloadMetadata,
)
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    SourceBindingPlaneAxis,
)
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection


from collections.abc import Callable
from dataclasses import dataclass
from enum import Enum
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin

import numpy as np
import skimage.util

from arraypipe.artifacts.relations import SourceStackLineageSourceRelation
from openhcs.interop.cellprofiler.module_declarations import CellProfilerModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    optional_setting_value,
    setting_name_matches,
    setting_names,
    setting_values,
    split_symbol_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    coerce_cellprofiler_enum,
    normalize_cellprofiler_setting_name,
    parse_cellprofiler_bool,
    parse_cellprofiler_float,
)
from typing import TypeAlias
from arraypipe.payload.runtime_image_values import (
    project_image_mask_to_data_domain,
)


ImageMathMask: TypeAlias = RuntimeArrayData | None

def meaningful_image_math_mask(mask: ImageMathMask) -> ImageMathMask:
    """Return ``None`` when an ImageMath mask excludes no output pixels."""
    if mask is None:
        return None
    mask_array = np.asarray(mask, dtype=bool)
    if bool(np.all(mask_array)):
        return None
    return mask

def operand_image_math_masks(
    operands: tuple[RuntimeArrayData, ...],
) -> tuple[ImageMathMask, ...]:
    return tuple(operand.mask for operand in operands)

def combine_image_math_masks(
    current_mask: ImageMathMask, next_mask: ImageMathMask
) -> ImageMathMask:
    if current_mask is None:
        return next_mask
    if next_mask is None:
        return current_mask
    return np.asarray(current_mask, dtype=bool) & np.asarray(next_mask, dtype=bool)

def output_image_math_mask(
    operand_masks: tuple[ImageMathMask, ...],
    *,
    ignore_masks: bool,
) -> ImageMathMask:
    if ignore_masks or not operand_masks:
        return None
    output_mask = operand_masks[0]
    for mask in operand_masks[1:]:
        output_mask = combine_image_math_masks(output_mask, mask)
    return meaningful_image_math_mask(output_mask)

def apply_image_math_output_mask(
    pixel_data: np.ndarray,
    output_mask: ImageMathMask,
    *,
    metadata: ImagePayloadMetadata,
) -> np.ndarray:
    if output_mask is None:
        return pixel_data
    projected_mask = project_image_mask_to_data_domain(
        output_mask,
        pixel_data,
        metadata=metadata,
    )
    if projected_mask is None:
        return pixel_data
    return pixel_data * metadata.mask_domain(pixel_data).broadcast_to_data(
        projected_mask
    )



_ImageMathApplyFn = Callable[
    [np.ndarray, list[np.ndarray], tuple[float, ...]],
    np.ndarray,
]


def _operands_are_logical(pixel_data: list[np.ndarray]) -> bool:
    return all((pd.dtype == bool for pd in pixel_data if not np.isscalar(pd)))


def _logical_subtract_in_place(
    lhs: np.ndarray,
    rhs: np.ndarray,
    /,
    *,
    out: np.ndarray,
) -> np.ndarray:
    del lhs
    out[rhs.astype(bool)] = False
    return out


def _abs_subtract_in_place(
    lhs: np.ndarray,
    rhs: np.ndarray,
    /,
    *,
    out: np.ndarray,
) -> np.ndarray:
    np.subtract(lhs, rhs, out=out)
    np.abs(out, out=out)
    return out


def _pairwise_image_math_op(
    pairwise_operator: Callable[..., np.ndarray],
    logical_pairwise_operator: Callable[..., np.ndarray] | None = None,
) -> _ImageMathApplyFn:
    def _apply(
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        operator = (
            logical_pairwise_operator
            if logical_pairwise_operator is not None
            and _operands_are_logical(pixel_data)
            else pairwise_operator
        )
        for pd in pixel_data[1:]:
            operator(output_pixel_data, pd, out=output_pixel_data)
        return output_pixel_data

    return _apply


def _average_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    for pd in pixel_data[1:]:
        np.add(output_pixel_data, pd, out=output_pixel_data)
    if not _operands_are_logical(pixel_data):
        np.divide(
            output_pixel_data,
            sum(factors[: len(pixel_data)]),
            out=output_pixel_data,
        )
    return output_pixel_data


def _stdev_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del output_pixel_data, factors
    return np.std(np.array(pixel_data), axis=0)


def _invert_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del pixel_data, factors
    return skimage.util.invert(output_pixel_data)


def _log_transform_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del pixel_data, factors
    return np.log2(output_pixel_data + 1)


def _noop_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del pixel_data, factors
    return output_pixel_data


def _logical_reduction_image_math_op(
    logical_operator: np.ufunc,
) -> _ImageMathApplyFn:
    def _apply(
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        for pd in pixel_data[1:]:
            output_pixel_data = logical_operator(output_pixel_data, pd)
        return output_pixel_data.astype(np.float64)

    return _apply


def _not_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del pixel_data, factors
    return np.logical_not(output_pixel_data).astype(np.float64)


def _equals_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del output_pixel_data, factors
    result = np.ones(pixel_data[0].shape, dtype=bool)
    comparator = pixel_data[0]
    for pd in pixel_data[1:]:
        result = result & (comparator == pd)
    return result.astype(np.float64)


def _unsupported_image_math_op(
    output_pixel_data: np.ndarray,
    pixel_data: list[np.ndarray],
    factors: tuple[float, ...],
) -> np.ndarray:
    del output_pixel_data, pixel_data, factors
    raise KeyError("Unsupported ImageMath operation: log_transform_legacy")


class ImageMathOperation(CellProfilerLiteralEnumMixin, Enum):
    """ImageMath operation literals, arity, and execution semantics."""

    cellprofiler_literals: tuple[str, ...]
    single_image: bool
    binary_output: bool
    _apply_fn: _ImageMathApplyFn

    def __new__(
        cls,
        absorbed_value: str,
        extra_literals: tuple[str, ...],
        apply_fn: _ImageMathApplyFn,
        single_image: bool = False,
        binary_output: bool = False,
    ) -> ImageMathOperation:
        member = object.__new__(cls)
        member._value_ = absorbed_value
        member.cellprofiler_literals = (absorbed_value, *extra_literals)
        member.single_image = single_image
        member.binary_output = binary_output
        member._apply_fn = apply_fn
        return member

    ADD = ("add", (), _pairwise_image_math_op(np.add))
    SUBTRACT = (
        "subtract",
        (),
        _pairwise_image_math_op(np.subtract, _logical_subtract_in_place),
    )
    DIFFERENCE = (
        "absolute_difference",
        ("difference",),
        _pairwise_image_math_op(_abs_subtract_in_place, np.logical_xor),
    )
    MULTIPLY = (
        "multiply",
        (),
        _pairwise_image_math_op(np.multiply, np.logical_and),
    )
    DIVIDE = ("divide", (), _pairwise_image_math_op(np.divide))
    AVERAGE = ("average", (), _average_image_math_op)
    MINIMUM = ("minimum", (), _pairwise_image_math_op(np.minimum))
    MAXIMUM = ("maximum", (), _pairwise_image_math_op(np.maximum))
    STDEV = ("standard_deviation", ("stdev",), _stdev_image_math_op)
    INVERT = ("invert", (), _invert_image_math_op, True)
    COMPLEMENT = ("complement", (), _invert_image_math_op, True)
    LOG_TRANSFORM = (
        "log_transform_base2",
        ("log_transform", "log_transform_base_2"),
        _log_transform_image_math_op,
        True,
    )
    LOG_TRANSFORM_LEGACY = ("log_transform_legacy", (), _unsupported_image_math_op)
    NONE = ("none", (), _noop_image_math_op, True)
    OR = ("or", (), _logical_reduction_image_math_op(np.logical_or), False, True)
    AND = ("and", (), _logical_reduction_image_math_op(np.logical_and), False, True)
    NOT = ("not", (), _not_image_math_op, True, True)
    EQUALS = ("equals", (), _equals_image_math_op, False, True)

    def matches_cellprofiler_literal(self, value: str) -> bool:
        """Return whether a CP setting literal names this operation."""
        normalized = normalize_cellprofiler_setting_name(value)
        return normalized in {
            normalize_cellprofiler_setting_name(literal)
            for literal in (self.name, *self.cellprofiler_literals)
        }

    @classmethod
    def from_cellprofiler_literal(cls, value: str) -> ImageMathOperation:
        """Return the operation named by a CellProfiler setting literal."""
        matches = tuple(
            (
                operation
                for operation in cls
                if operation.matches_cellprofiler_literal(value)
            )
        )
        if len(matches) == 1:
            return matches[0]
        return coerce_cellprofiler_enum(cls, value)

    @staticmethod
    def select_multi_image_operand_bindings(
        module: ModuleBlock,
        *,
        declared_bindings: tuple[SettingToKeywordBinding, ...],
        operand_settings: tuple[SettingNameFamily, ...],
    ) -> tuple[SettingToKeywordBinding, ...]:
        return tuple(
            binding
            for binding, setting in zip(declared_bindings, operand_settings, strict=True)
            if any(
                split_symbol_names(value) for value in setting_values(module, setting)
            )
        )

    def select_active_image_operand_bindings(
        self,
        module: ModuleBlock,
        *,
        declared_bindings: tuple[SettingToKeywordBinding, ...],
        operand_settings: tuple[SettingNameFamily, ...],
    ) -> tuple[SettingToKeywordBinding, ...]:
        if self.single_image:
            return declared_bindings[:1]
        return self.select_multi_image_operand_bindings(
            module,
            declared_bindings=declared_bindings,
            operand_settings=operand_settings,
        )

    @staticmethod
    def multi_operand_setting_count(
        module_cls: type[ImageMathModule],
        existing_records,
        *,
        available_image_count: int,
    ) -> int:
        explicit_positions = tuple(
            position + 1
            for position, setting in enumerate(module_cls.image_operand_settings)
            if module_cls._image_names_for_setting_records(existing_records, setting)
        )
        return max((1, available_image_count, *explicit_positions))

    def operand_setting_count(
        self,
        module_cls: type[ImageMathModule],
        existing_records,
        *,
        available_image_count: int,
    ) -> int:
        if self.single_image:
            return 1
        return self.multi_operand_setting_count(
            module_cls, existing_records, available_image_count=available_image_count
        )

    def validate_source_payload_count(self, payload_count: int) -> None:
        if self.single_image and payload_count != 1:
            raise ValueError(
                f"ImageMath {self.value!r} requires exactly "
                f"one declared image operand, got {payload_count}."
            )

    def active_operand_count(self, prepared_operands: ImageMathPreparedOperands) -> int:
        return 1 if self.single_image else prepared_operands.image_count

    def scale_operand(self, factor: float, pixel: np.ndarray) -> np.ndarray:
        if not self.binary_output and factor != 1.0:
            return pixel * factor
        return pixel

    def prepare_initial_output(
        self,
        image: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        if not self.single_image:
            return pixel_data[0]
        output = image.astype(np.float64, copy=True)
        if not self.binary_output and factors[0] != 1.0:
            output *= factors[0]
        return output

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        """Apply this ImageMath operation to prepared operands."""
        return self._apply_fn(output_pixel_data, pixel_data, factors)

    def apply_post_operation_adjustments(
        self,
        exponent: float,
        output_pixel_data: np.ndarray,
        after_factor: float,
        addend: float,
        truncate_low: bool,
        truncate_high: bool,
        replace_nan: bool,
    ) -> np.ndarray:
        if self.binary_output:
            return output_pixel_data
        if exponent != 1.0:
            output_pixel_data = output_pixel_data ** exponent
        if after_factor != 1.0:
            output_pixel_data = output_pixel_data * after_factor
        if addend != 0.0:
            output_pixel_data = output_pixel_data + addend
        if truncate_low:
            output_pixel_data[output_pixel_data < 0] = 0
        if truncate_high:
            output_pixel_data[output_pixel_data > 1] = 1
        if replace_nan:
            output_pixel_data[np.isnan(output_pixel_data)] = 0
        return output_pixel_data


def parse_image_math_operation(value: str) -> str:
    """Return the absorbed-function operation literal for a CP setting."""
    return ImageMathOperation.from_cellprofiler_literal(value).value


class ImageMathModule(CellProfilerModule):
    module_name = "ImageMath"
    function_name = "image_math"
    first_image_setting = SettingNameFamily("Select the first image")
    second_image_setting = SettingNameFamily("Select the second image")
    third_image_setting = SettingNameFamily("Select the third image")
    fourth_image_setting = SettingNameFamily("Select the fourth image")
    image_operand_settings = (
        first_image_setting,
        second_image_setting,
        third_image_setting,
        fourth_image_setting,
    )
    output_image_setting = SettingNameFamily("Name the output image")
    operand_factor_settings = (
        "Multiply the first image by",
        "Multiply the second image by",
        "Multiply the third image by",
        "Multiply the fourth image by",
    )
    operand_choice_setting = SettingNameFamily("Image or measurement?")
    measurement_operand_setting = SettingNameFamily("Measurement")
    operation_setting = SettingNameFamily("Operation")
    operation_binding = SettingToKeywordBinding(
        operation_setting,
        "operation",
        parse_image_math_operation,
    )
    setting_bindings = (
        *tuple(
            SettingToKeywordBinding.input(setting, ImageArtifactType)
            for setting in image_operand_settings
        ),
        SettingToKeywordBinding.output(output_image_setting, ImageArtifactType),
        operation_binding,
        SettingToKeywordBinding(
            "Raise the power of the result by", "exponent", parse_cellprofiler_float
        ),
        SettingToKeywordBinding(
            "Multiply the result by", "after_factor", parse_cellprofiler_float
        ),
        SettingToKeywordBinding("Add to result", "addend", parse_cellprofiler_float),
        SettingToKeywordBinding(
            "Set values less than 0 equal to 0?",
            "truncate_low",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Set values greater than 1 equal to 1?",
            "truncate_high",
            parse_cellprofiler_bool,
        ),
        SettingToKeywordBinding(
            "Replace invalid values with 0?", "replace_nan", parse_cellprofiler_bool
        ),
        SettingToKeywordBinding(
            "Ignore the image masks?", "ignore_masks", parse_cellprofiler_bool
        ),
    )

    @classmethod
    def active_artifact_bindings(
        cls,
        module: ModuleBlock | None = None,
        *,
        invocation_key: FunctionInvocationKey | None = None,
    ) -> tuple[SettingToKeywordBinding, ...]:
        """Expose only the image operands active for this module value."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        active_operands = frozenset(cls._active_image_operand_bindings(module))
        declared_operands = frozenset(
            cls.declared_artifact_bindings(
                plan_type=ArtifactInputPlan,
                artifact_type=ImageArtifactType,
            )
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in declared_operands or binding in active_operands
        )

    @classmethod
    def artifact_input_bindings_for_reconstruction(
        cls,
        module,
        *,
        invocation_key,
        step_context,
    ):
        """Select operation-owned operands before root ordered assignment."""

        bindings = super().artifact_input_bindings_for_reconstruction(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
        )
        declared_operands = cls.declared_artifact_bindings(
            plan_type=ArtifactInputPlan,
            artifact_type=ImageArtifactType,
        )
        expected_settings = frozenset(
            cls._image_operand_settings_for_records(
                tuple(module.iter_settings()),
                available_image_count=len(
                    step_context.main_flow_artifacts.of_artifact_type(ImageArtifactType)
                ),
            )
        )
        selected_operands = tuple(
            binding
            for binding, setting in zip(
                declared_operands,
                cls.image_operand_settings,
                strict=True,
            )
            if setting in expected_settings
        )
        return tuple(
            binding
            for binding in dict.fromkeys((*bindings, *selected_operands))
            if binding not in declared_operands or binding in selected_operands
        )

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
        """Preserve the first active operand's source-stack scope."""
        del (
            invocation_key,
            step_context,
            binding,
            name,
        )
        image_inputs = artifact_inputs.for_artifact_type(ImageArtifactType).specs
        if not image_inputs:
            raise ValueError("ImageMath requires at least one active image operand.")
        return (SourceStackLineageSourceRelation(source=image_inputs[0].ref()),)

    @classmethod
    def _active_image_operand_bindings(
        cls,
        module: ModuleBlock,
    ) -> tuple[SettingToKeywordBinding, ...]:
        declared_bindings = cls.declared_artifact_bindings(
            plan_type=ArtifactInputPlan, artifact_type=ImageArtifactType
        )
        operation_value = optional_setting_value(module, cls.operation_setting)
        if operation_value is not None:
            operation = ImageMathOperation.from_cellprofiler_literal(operation_value)
            return operation.select_active_image_operand_bindings(
                module,
                declared_bindings=declared_bindings,
                operand_settings=cls.image_operand_settings,
            )
        return ImageMathOperation.select_multi_image_operand_bindings(
            module,
            declared_bindings=declared_bindings,
            operand_settings=cls.image_operand_settings,
        )

    @classmethod
    def _image_operand_settings_for_records(
        cls,
        existing_records,
        *,
        available_image_count: int,
    ) -> tuple[SettingNameFamily, ...]:
        operation = cls._operation_from_records(existing_records)
        if operation is not None:
            count = operation.operand_setting_count(
                cls, existing_records, available_image_count=available_image_count
            )
        else:
            count = ImageMathOperation.multi_operand_setting_count(
                cls, existing_records, available_image_count=available_image_count
            )
        if count > len(cls.image_operand_settings):
            raise ValueError(
                "ImageMath supports at most "
                f"{len(cls.image_operand_settings)} image operands, got {count}."
            )
        return cls.image_operand_settings[:count]

    @classmethod
    def _operation_from_records(cls, existing_records) -> ImageMathOperation | None:
        values = cls._setting_record_values(
            existing_records, cls.operation_binding.setting_name
        )
        if len(values) > 1:
            raise ValueError(f"ImageMath declares multiple operation rows: {values!r}.")
        if not values:
            return None
        return ImageMathOperation.from_cellprofiler_literal(values[0])

    @staticmethod
    def _setting_record_values(records, setting) -> tuple[str, ...]:

        return tuple(
            str(record.value)
            for record in records
            if setting_name_matches(record.name, setting)
        )

    @classmethod
    def _image_names_for_setting_records(cls, records, setting) -> tuple[str, ...]:
        return tuple(
            image_name
            for value in cls._setting_record_values(records, setting)
            for image_name in split_symbol_names(value)
        )

    @classmethod
    def postprocess_bound_settings(
        cls, module: ModuleBlock, bound: BoundModuleSettings
    ) -> BoundModuleSettings:
        operand_choices = tuple(
            normalize_cellprofiler_setting_name(value)
            for value in setting_values(module, cls.operand_choice_setting)
        )
        unsupported_choices = tuple(
            choice for choice in operand_choices if choice not in {"", "image"}
        )
        if unsupported_choices:
            raise NotImplementedError(
                "ImageMath measurement operands are not supported by the "
                f"absorbed callable: {unsupported_choices!r}."
            )

        factors = tuple(
            (
                parse_cellprofiler_float(value)
                for setting_name in cls.operand_factor_settings
                if (value := optional_setting_value(module, setting_name)) is not None
            )
        )
        private_setting_names = (
            *cls.operand_factor_settings,
            cls.operand_choice_setting,
            cls.measurement_operand_setting,
        )
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for setting in private_setting_names:
            for setting_name in setting_names(setting):
                unmapped_kwargs.pop(
                    normalize_cellprofiler_setting_name(setting_name),
                    None,
                )
        kwargs = dict(bound.kwargs)
        if factors:
            kwargs["factors"] = factors
        return BoundModuleSettings(
            kwargs,
            unmapped_kwargs,
            bound.setting_coverage,
        )


ImageMathOperandPixels = tuple[np.ndarray, ...]


@dataclass(frozen=True, slots=True)
class ImageMathPreparedOperands:
    """Aligned ImageMath operands with masks and normalized factors."""

    source_image: RuntimeArrayData
    source_payloads: tuple[RuntimeArrayData, ...]
    operand_pixels: ImageMathOperandPixels
    operand_masks: tuple[ImageMathMask, ...]
    factors: tuple[float, ...]

    @classmethod
    def from_inputs(
        cls,
        *,
        image: RuntimeArrayData,
        operation: ImageMathOperation,
        factors: tuple[float, ...],
    ) -> ImageMathPreparedOperands:
        source_payloads = cls._source_payloads(image)
        operation.validate_source_payload_count(len(source_payloads))
        operand_pixels = tuple(
            np.asarray(payload.data) for payload in source_payloads
        )
        return cls(
            source_image=image,
            source_payloads=source_payloads,
            operand_pixels=operand_pixels,
            operand_masks=operand_image_math_masks(source_payloads),
            factors=cls._factors_for_operands(factors, len(operand_pixels)),
        )

    @staticmethod
    def _source_payloads(
        image: RuntimeArrayData,
    ) -> tuple[RuntimeArrayData, ...]:
        metadata = image.metadata
        if metadata.plane_axis.matches_leading_plane_axis(SourceBindingPlaneAxis):
            axis_size = metadata.source_provenance.source_plane_count
            if axis_size <= 0:
                raise ValueError(
                    "ImageMath SOURCE_BINDING operand payload has no declared "
                    "source plane provenance."
                )
            projection = RuntimePlaneAxisValueProjection.preserve(
                axis=SourceBindingPlaneAxis,
                axis_size=axis_size,
                source_aliases=metadata.source_image_names,
            )
            projection.validate_shape(
                array_geometry(image).shape,
                value_name="ImageMath operand payload",
            )
            return tuple(
                RuntimeSliceProjection.value_for_slice(
                    image,
                    projection.selected_plane(index),
                )
                for index in range(axis_size)
            )
        return (image,)

    def operand_pixel(self, index: int) -> np.ndarray:
        """Return one logical operand without forcing stacked copies."""
        return self.operand_pixels[index]

    def initial_output_pixels(self) -> np.ndarray:
        """Return the data passed to the operation's output initializer."""
        return self.operand_pixels[0]

    @staticmethod
    def _factors_for_operands(
        factors: tuple[float, ...], image_count: int
    ) -> tuple[float, ...]:
        if len(factors) >= image_count:
            return factors
        return tuple(factors) + (1.0,) * (image_count - len(factors))

    @property
    def image_count(self) -> int:
        """Return the number of operand planes presented to ImageMath."""
        return len(self.operand_pixels)

    def output_metadata(self) -> ImagePayloadMetadata:
        metadata = self.source_image.metadata.without_unit_interval_intensity_scale()
        if metadata.plane_axis.matches_leading_plane_axis(SourceBindingPlaneAxis):
            return metadata.collapse_leading_plane_axis()
        return metadata

    def output_value(
        self, output: np.ndarray, output_mask: ImageMathMask
    ) -> RuntimeArrayData:
        """Return a runtime image payload preserving the source stack identity."""
        value_payload = self.output_metadata().payload_with(output, output_mask)
        return value_payload


@numpy_decorator(contract=FlexibleContract)
def image_math(
    image: ImagePayload,
    operation: ImageMathOperation = ImageMathOperation.ADD,
    factors: tuple[float, ...] = (1.0, 1.0),
    exponent: float = 1.0,
    after_factor: float = 1.0,
    addend: float = 0.0,
    truncate_low: bool = True,
    truncate_high: bool = True,
    replace_nan: bool = True,
    ignore_masks: bool = False,
) -> np.ndarray:
    """Perform CellProfiler ImageMath through registered operation strategies.

    Args:
        factors: Multipliers for the ordered input images; omitted trailing
            factors default to 1 and binary-output operations ignore them.
    """
    prepared_operands = ImageMathPreparedOperands.from_inputs(
        image=image,
        operation=operation,
        factors=factors,
    )
    pixel_data = []
    operand_count = operation.active_operand_count(prepared_operands)
    for index in range(operand_count):
        pixel = prepared_operands.operand_pixel(index).astype(np.float64)
        factor = prepared_operands.factors[index]
        pixel = operation.scale_operand(factor, pixel)
        pixel_data.append(pixel)
    output_pixel_data = operation.apply(
        operation.prepare_initial_output(
            prepared_operands.initial_output_pixels(),
            pixel_data,
            prepared_operands.factors,
        ),
        pixel_data,
        prepared_operands.factors,
    )
    output_pixel_data = operation.apply_post_operation_adjustments(
        exponent,
        output_pixel_data,
        after_factor,
        addend,
        truncate_low,
        truncate_high,
        replace_nan,
    )
    output_mask = output_image_math_mask(
        prepared_operands.operand_masks,
        ignore_masks=ignore_masks,
    )
    output_metadata = prepared_operands.output_metadata()
    output_pixel_data = apply_image_math_output_mask(
        output_pixel_data,
        output_mask,
        metadata=output_metadata,
    )
    output = output_pixel_data.astype(np.float32)
    return prepared_operands.output_value(
        output,
        None if ignore_masks else output_mask,
    )
