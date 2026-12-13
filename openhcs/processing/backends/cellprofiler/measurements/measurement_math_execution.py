from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, replace
from enum import Enum
from types import MappingProxyType
from typing import Any, ClassVar

import numpy as np
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
)
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValueSet
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from metaclass_registry import AutoRegisterMeta
from metaclass_registry.strategies import (
    EnumKeyedStrategyMixin,
    enum_member_with_payload,
)

from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin
from openhcs.interop.cellprofiler.settings_binder import coerce_cellprofiler_enum
from openhcs.processing.backends.cellprofiler.image_processing.image_math import (
    ImageMathOperation as MathOperation,
    RegistryKeyEnumMemberAttrMixin,
)

# What the runtime binds to an operand: one image-level number, one vector of
# per-object values, or either of those carried once per slice.
MathOperandSliceValue = float | np.ndarray


MathOperandValue = MathOperandSliceValue | RuntimeSliceAlignedValueSet[MathOperandSliceValue]


class CalculateMathRoundingMethod(CellProfilerLiteralEnumMixin, Enum):
    """CalculateMath rounding modes and their CellProfiler UI literals."""

    def __new__(
        cls, absorbed_value: str, *cellprofiler_literals: str
    ) -> CalculateMathRoundingMethod:
        return enum_member_with_payload(
            cls,
            absorbed_value,
            payload_attribute="cellprofiler_literals",
            payload=(absorbed_value, *cellprofiler_literals),
        )

    NOT_ROUNDED = ("not_rounded", "Not rounded")
    DECIMAL_PLACES = (
        "decimal_places",
        "Rounded to a specified number of decimal places",
    )
    FLOOR = ("floor", "Rounded down to the next-lowest integer")
    CEILING = ("ceiling", "Rounded up to the next-highest integer")

    @classmethod
    def from_cellprofiler_literal(
        cls, value: CalculateMathRoundingMethod | str
    ) -> CalculateMathRoundingMethod:
        """Return the rounding mode named by a CellProfiler setting literal."""
        return coerce_cellprofiler_enum(cls, value)


RoundingMethod = CalculateMathRoundingMethod


@dataclass(frozen=True, slots=True)
class MathResultColumnarRows(ColumnarRows):
    """Columnar CalculateMath result rows."""

    columns: MappingProxyType[str, Any]

    fields: ClassVar[tuple[FieldSpec, ...]] = (
        FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
        FieldSpec(
            MeasurementRowAxisField.OBJECT_NAME.value,
            str,
            required=False,
        ),
        FieldSpec(
            MeasurementRowAxisField.OBJECT_LABEL.value,
            int,
            required=False,
        ),
        FieldSpec("output_name", str),
        FieldSpec(MeasurementRowAxisField.FEATURE_NAME.value, str),
        FieldSpec(MeasurementRowValueField.RESULT_VALUE.value, float),
    )

    def __post_init__(self) -> None:
        self.validate_fields()

    def __len__(self) -> int:
        return len(next(iter(self.columns.values()))) if self.columns else 0

    def __iter__(self):
        yield from self.row_mappings()


@dataclass(frozen=True)
class MathPowerTransform(ABC):
    """Shared multiplicative/exponential transform."""

    multiplicand: float
    exponent: float

    def transform(self, value: Any) -> Any:
        """Apply this multiplicative/exponential transform."""
        return np.power(
            np.asarray(value, dtype=float) * self.multiplicand, self.exponent
        )


@dataclass(frozen=True)
class MathOperand(MathPowerTransform):
    """One CellProfiler CalculateMath operand and its pre-transform."""

    value: MathOperandValue

    @classmethod
    def of(
        cls,
        value: Any,
        multiplicand: float,
        exponent: float,
    ) -> MathOperand:
        return cls(
            value=value,
            multiplicand=multiplicand,
            exponent=exponent,
        )

    @property
    def transformed(self) -> Any:
        return self.transform(self.value)


@dataclass(frozen=True)
class MathFinalTransform(MathPowerTransform):
    """Post-operation transform for non-identity math operations."""

    addend: float

    def apply(self, value: Any, *, apply_power: bool) -> Any:
        """Apply the CellProfiler final transform to an operation result."""
        transformed = self.transform(value) if apply_power else value
        return transformed + self.addend


@dataclass(frozen=True)
class MathBounds:
    """Optional scalar bounds for CalculateMath output."""

    constrain_lower: bool
    lower: float
    constrain_upper: bool
    upper: float

    def apply(self, value: Any) -> Any:
        """Apply enabled lower and upper bounds while preserving NaN values."""
        if self.constrain_lower:
            value = np.where(np.isnan(value), value, np.maximum(value, self.lower))
        if self.constrain_upper:
            value = np.where(np.isnan(value), value, np.minimum(value, self.upper))
        return value


@dataclass(frozen=True)
class MathCalculationRequest:
    """Typed request for CellProfiler CalculateMath execution."""

    operand1: MathOperand
    operand2: MathOperand
    operation: MathOperation
    take_log10: bool
    final: MathFinalTransform
    rounding: RoundingMethod
    rounding_digits: int
    bounds: MathBounds
    output_name: str
    object_names: tuple[str, ...]

    def for_operand_values(
        self, *, operand1_value: MathOperandSliceValue, operand2_value: MathOperandSliceValue
    ) -> MathCalculationRequest:
        """Return this request with replacement operand values."""
        return replace(
            self,
            operand1=replace(self.operand1, value=operand1_value),
            operand2=replace(self.operand2, value=operand2_value),
        )


class MathOperationStrategy(
    RegistryKeyEnumMemberAttrMixin,
    EnumKeyedStrategyMixin[MathOperation],
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal strategy for the closed CalculateMath operation family."""

    @classmethod
    def for_operation(cls, operation: MathOperation) -> MathOperationStrategy:
        return cls.for_enum_member(operation)

    @abstractmethod
    def apply(self, request: MathCalculationRequest) -> Any:
        """Return the raw operation result before post-processing."""


class NoneOperationStrategy(MathOperationStrategy):
    operation = MathOperation.NONE

    def apply(self, request: MathCalculationRequest) -> Any:
        return request.operand1.transformed


class AddOperationStrategy(MathOperationStrategy):
    operation = MathOperation.ADD

    def apply(self, request: MathCalculationRequest) -> Any:
        return request.operand1.transformed + request.operand2.transformed


class SubtractOperationStrategy(MathOperationStrategy):
    operation = MathOperation.SUBTRACT

    def apply(self, request: MathCalculationRequest) -> Any:
        return request.operand1.transformed - request.operand2.transformed


class MultiplyOperationStrategy(MathOperationStrategy):
    operation = MathOperation.MULTIPLY

    def apply(self, request: MathCalculationRequest) -> Any:
        return request.operand1.transformed * request.operand2.transformed


class DivideOperationStrategy(MathOperationStrategy):
    operation = MathOperation.DIVIDE

    def apply(self, request: MathCalculationRequest) -> Any:
        denominator = request.operand2.transformed
        with np.errstate(divide="ignore", invalid="ignore"):
            result = request.operand1.transformed / denominator
        if np.isscalar(result) or np.asarray(result).ndim == 0:
            return np.nan if float(denominator) == 0.0 else result
        return np.where(denominator == 0, np.nan, result)


class RoundingStrategy(
    EnumKeyedStrategyMixin[RoundingMethod], ABC, metaclass=AutoRegisterMeta
):
    """Nominal strategy for the closed CalculateMath rounding family."""

    __registry_key__ = "rounding_label"
    __enum_member_attr__ = "rounding"
    rounding: ClassVar[RoundingMethod | None] = None
    rounding_label: ClassVar[str | None] = None

    @classmethod
    def for_rounding(cls, rounding: RoundingMethod) -> RoundingStrategy:
        return cls.for_enum_member(rounding)

    @abstractmethod
    def apply(self, value: Any, request: MathCalculationRequest) -> Any:
        """Return rounded value."""


class NotRoundedStrategy(RoundingStrategy):
    rounding = RoundingMethod.NOT_ROUNDED

    def apply(self, value: Any, request: MathCalculationRequest) -> Any:
        del request
        return value


class DecimalPlacesRoundingStrategy(RoundingStrategy):
    rounding = RoundingMethod.DECIMAL_PLACES

    def apply(self, value: Any, request: MathCalculationRequest) -> Any:
        return np.around(value, request.rounding_digits)


class FloorRoundingStrategy(RoundingStrategy):
    rounding = RoundingMethod.FLOOR

    def apply(self, value: Any, request: MathCalculationRequest) -> Any:
        del request
        return np.floor(value)


class CeilingRoundingStrategy(RoundingStrategy):
    rounding = RoundingMethod.CEILING

    def apply(self, value: Any, request: MathCalculationRequest) -> Any:
        del request
        return np.ceil(value)


@dataclass(frozen=True)
class MathOperandSliceAlignment:
    """Slice alignment policy for CalculateMath runtime operands."""

    request: MathCalculationRequest

    @property
    def aligned_operands(
        self,
    ) -> tuple[tuple[int, MathOperandSliceValue, MathOperandSliceValue], ...] | None:
        operand1 = self.request.operand1.value
        operand2 = self.request.operand2.value
        aligned_values = tuple(
            (
                value
                for value in (operand1, operand2)
                if isinstance(value, RuntimeSliceAlignedValueSet)
            )
        )
        if not aligned_values:
            return None
        slice_count = aligned_values[0].slice_count
        if any(value.slice_count != slice_count for value in aligned_values[1:]):
            counts = tuple(value.slice_count for value in aligned_values)
            raise ValueError(
                "CalculateMath aligned operand cardinalities must match exactly; "
                f"got {counts!r}."
            )
        return tuple(
            (
                slice_index,
                RuntimeSliceProjection.value_for_slice(operand1, projection),
                RuntimeSliceProjection.value_for_slice(operand2, projection),
            )
            for slice_index in range(slice_count)
            for projection in (
                RuntimePlaneAxisValueProjection.from_selected_plane(
                    axis=RuntimeSlicePlaneAxis,
                    plane_index=slice_index,
                    axis_size=slice_count,
                ),
            )
        )


@dataclass(frozen=True)
class MathResultRows:
    """Project CalculateMath scalar/vector outputs into exact measurement rows."""

    result: Any
    request: MathCalculationRequest
    slice_index: int = 0

    @property
    def rows(self) -> MathResultColumnarRows:
        result_values = np.asarray(self.result, dtype=float)
        feature_name = f"Math_{self.request.output_name}"
        flat_results = result_values.reshape(-1)
        object_names = self.request.object_names if result_values.ndim > 0 else (None,)
        object_count = len(flat_results)
        row_count = object_count * len(object_names)
        object_labels = (
            np.tile(np.arange(1, object_count + 1), len(object_names))
            if result_values.ndim > 0
            else (None,)
        )
        return MathResultColumnarRows(
            MappingProxyType(
                {
                    "slice_index": np.full(
                        row_count,
                        self.slice_index,
                        dtype=np.int64,
                    ),
                    "object_name": tuple(
                        (
                            object_name
                            for object_name in object_names
                            for _index in range(object_count)
                        )
                    ),
                    MeasurementRowAxisField.OBJECT_LABEL.value: object_labels,
                    "output_name": (self.request.output_name,) * row_count,
                    MeasurementRowAxisField.FEATURE_NAME.value: (feature_name,)
                    * row_count,
                    MeasurementRowValueField.RESULT_VALUE.value: np.tile(
                        flat_results,
                        len(object_names),
                    ),
                }
            )
        )


@dataclass(frozen=True)
class CalculateMathExecution:
    """Execute CellProfiler CalculateMath semantics for one runtime request."""

    request: MathCalculationRequest

    @property
    def result_rows(self) -> ColumnarRows:
        aligned_operands = MathOperandSliceAlignment(self.request).aligned_operands
        if aligned_operands is None:
            return MathResultRows(self.scalar_result(self.request), self.request).rows
        row_batches: list[ColumnarRows] = []
        for slice_index, operand1_value, operand2_value in aligned_operands:
            slice_request = self.request.for_operand_values(
                operand1_value=operand1_value, operand2_value=operand2_value
            )
            row_batches.append(
                MathResultRows(
                    self.scalar_result(slice_request),
                    slice_request,
                    slice_index,
                ).rows
            )
        return ConcatenatedColumnarRows(tuple(row_batches))

    @staticmethod
    def scalar_result(request: MathCalculationRequest) -> Any:
        result = MathOperationStrategy.for_operation(request.operation).apply(request)
        if request.take_log10:
            result = np.where(result > 0, np.log10(result), np.nan)
        result = request.final.apply(
            result,
            apply_power=request.operation is not MathOperation.NONE,
        )
        result = RoundingStrategy.for_rounding(request.rounding).apply(result, request)
        return request.bounds.apply(result)
