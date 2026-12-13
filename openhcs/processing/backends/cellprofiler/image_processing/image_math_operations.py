from __future__ import annotations

from typing import ClassVar

import numpy as np

from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import SettingToKeywordBinding
from openhcs.processing.backends.cellprofiler.image_processing.image_math import (
    ImageMathBinaryOperator,
    ImageMathModule,
    ImageMathOperationStrategy,
    ImageMathPreparedOperands,
    MathOperation,
)


class SingleImageMathOperationMixin:
    """Unary ImageMath operations that consume exactly one declared image operand."""

    def select_active_image_operand_bindings(
        self,
        module: ModuleBlock,
        *,
        declared_bindings: tuple[SettingToKeywordBinding, ...],
        operand_settings: tuple[str, ...],
    ) -> tuple[SettingToKeywordBinding, ...]:
        del module, operand_settings
        return declared_bindings[:1]

    def operand_setting_count(
        self,
        module_cls: type[ImageMathModule],
        existing_records,
        *,
        available_image_count: int,
    ) -> int:
        del module_cls, existing_records, available_image_count
        return 1

    def validate_source_payload_count(self, payload_count: int) -> None:
        if payload_count != 1:
            raise ValueError(
                f"ImageMath {self.operation.value!r} requires exactly "
                f"one declared image operand, got {payload_count}."
            )

    def active_operand_count(self, prepared_operands: ImageMathPreparedOperands) -> int:
        del prepared_operands
        return 1

    def prepare_initial_output(
        self,
        image: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del pixel_data
        output = image.astype(np.float64, copy=True)
        return self.scale_initial_output(factors, output)


class PairwiseNumpyImageMathOperationStrategy(ImageMathOperationStrategy):
    """Template for ImageMath operations that reduce operands with one NumPy op."""

    pairwise_operator: ClassVar[ImageMathBinaryOperator]

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        for pd in pixel_data[1:]:
            type(self).pairwise_operator(
                output_pixel_data,
                pd,
                out=output_pixel_data,
            )
        return output_pixel_data


class AddImageMathOperationStrategy(PairwiseNumpyImageMathOperationStrategy):
    operation = MathOperation.ADD
    pairwise_operator = np.add


class DivideImageMathOperationStrategy(PairwiseNumpyImageMathOperationStrategy):
    operation = MathOperation.DIVIDE
    pairwise_operator = np.divide


class MinimumImageMathOperationStrategy(PairwiseNumpyImageMathOperationStrategy):
    operation = MathOperation.MINIMUM
    pairwise_operator = np.minimum


class MaximumImageMathOperationStrategy(PairwiseNumpyImageMathOperationStrategy):
    operation = MathOperation.MAXIMUM
    pairwise_operator = np.maximum


class SubtractImageMathOperationStrategy(ImageMathOperationStrategy):
    operation = MathOperation.SUBTRACT

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        if self.operands_are_logical(pixel_data):
            for pd in pixel_data[1:]:
                output_pixel_data[pd.astype(bool)] = False
            return output_pixel_data
        for pd in pixel_data[1:]:
            np.subtract(output_pixel_data, pd, out=output_pixel_data)
        return output_pixel_data


class DifferenceImageMathOperationStrategy(ImageMathOperationStrategy):
    operation = MathOperation.DIFFERENCE

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        if self.operands_are_logical(pixel_data):
            for pd in pixel_data[1:]:
                np.logical_xor(output_pixel_data, pd, out=output_pixel_data)
            return output_pixel_data
        for pd in pixel_data[1:]:
            np.subtract(output_pixel_data, pd, out=output_pixel_data)
            np.abs(output_pixel_data, out=output_pixel_data)
        return output_pixel_data


class MultiplyImageMathOperationStrategy(ImageMathOperationStrategy):
    operation = MathOperation.MULTIPLY

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        if self.operands_are_logical(pixel_data):
            for pd in pixel_data[1:]:
                np.logical_and(output_pixel_data, pd, out=output_pixel_data)
            return output_pixel_data
        for pd in pixel_data[1:]:
            np.multiply(output_pixel_data, pd, out=output_pixel_data)
        return output_pixel_data


class AverageImageMathOperationStrategy(ImageMathOperationStrategy):
    operation = MathOperation.AVERAGE

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        for pd in pixel_data[1:]:
            np.add(output_pixel_data, pd, out=output_pixel_data)
        if not self.operands_are_logical(pixel_data):
            np.divide(
                output_pixel_data,
                sum(factors[: len(pixel_data)]),
                out=output_pixel_data,
            )
        return output_pixel_data


class StandardDeviationImageMathOperationStrategy(ImageMathOperationStrategy):
    operation = MathOperation.STDEV

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del output_pixel_data, factors
        return np.std(np.array(pixel_data), axis=0)


class InvertingImageMathOperationStrategy(
    SingleImageMathOperationMixin,
    ImageMathOperationStrategy,
):
    """Template for CP ImageMath operations backed by skimage inversion."""

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del pixel_data, factors
        import skimage.util

        return skimage.util.invert(output_pixel_data)


class InvertImageMathOperationStrategy(InvertingImageMathOperationStrategy):
    operation = MathOperation.INVERT


class ComplementImageMathOperationStrategy(InvertingImageMathOperationStrategy):
    operation = MathOperation.COMPLEMENT


class LogTransformImageMathOperationStrategy(
    SingleImageMathOperationMixin,
    ImageMathOperationStrategy,
):
    operation = MathOperation.LOG_TRANSFORM

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del pixel_data, factors
        return np.log2(output_pixel_data + 1)


class NoOpImageMathOperationStrategy(
    SingleImageMathOperationMixin,
    ImageMathOperationStrategy,
):
    operation = MathOperation.NONE

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del pixel_data, factors
        return output_pixel_data


class BinaryOutputImageMathMixin:
    """Shared binary_output, scale_operand, apply_post_operation_adjustments declarations."""

    binary_output = True

    def scale_operand(self, factor, pixel):
        return pixel

    def apply_post_operation_adjustments(self, exponent: float, output_pixel_data, after_factor: float, addend: float, truncate_low: bool, truncate_high: bool, replace_nan: bool):
        return output_pixel_data

    def scale_initial_output(self, factors: tuple[float, ...], output):
        return output


class LogicalReductionImageMathOperationStrategy(
    BinaryOutputImageMathMixin,
    ImageMathOperationStrategy,
):
    """Template for binary ImageMath operations that reduce logical operands."""

    logical_operator: ClassVar[ImageMathBinaryOperator]

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del factors
        for pd in pixel_data[1:]:
            output_pixel_data = type(self).logical_operator(output_pixel_data, pd)
        return output_pixel_data.astype(np.float64)


class OrImageMathOperationStrategy(LogicalReductionImageMathOperationStrategy):
    operation = MathOperation.OR
    logical_operator = np.logical_or


class AndImageMathOperationStrategy(LogicalReductionImageMathOperationStrategy):
    operation = MathOperation.AND
    logical_operator = np.logical_and


class NotImageMathOperationStrategy(
    SingleImageMathOperationMixin,
    BinaryOutputImageMathMixin,
    ImageMathOperationStrategy,
):
    operation = MathOperation.NOT

    def apply(
        self,
        output_pixel_data: np.ndarray,
        pixel_data: list[np.ndarray],
        factors: tuple[float, ...],
    ) -> np.ndarray:
        del pixel_data, factors
        return np.logical_not(output_pixel_data).astype(np.float64)


class EqualsImageMathOperationStrategy(
    BinaryOutputImageMathMixin,
    ImageMathOperationStrategy,
):
    operation = MathOperation.EQUALS

    def apply(
        self,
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
