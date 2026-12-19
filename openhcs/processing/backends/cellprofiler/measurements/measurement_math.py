"""CalculateMath measurement semantics for CellProfiler-compatible processing."""

from __future__ import annotations
from openhcs.core.boundary_coercion import coerce_numeric_float, require_instance
from collections.abc import Iterable, Sequence

import time
from collections.abc import Callable
import numpy as np
from arraypipe.array_artifacts.payload_kinds import (
    MeasurementsArtifactType,
    ObjectLabelsArtifactType,
)
from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.relations import ArtifactSpecRelation
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.array_callable.callable_contract import CallableContract
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.array_callable.callable_decorators import runtime_image_execution_mode
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.callable.function_contracts import runtime_bound_parameters
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument
from python_introspect import public_names_from_objects

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.measurement_lookup import count_feature_object_name
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import PriorMeasurementArtifactInputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from collections.abc import Mapping
from arraypipe.measurements.measurement_row_materialization import measurement_rows
from arraypipe.measurements.measurement_row_values import measurement_row_has_object_identity
from arraypipe.measurements.runtime_measurements import (
    MeasurementTable,
)
from arraypipe.payload.runtime_tabular_values import measurement_row_mapping
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.object_input_policies import CellProfilerObjectInputPolicyMixin
from openhcs.interop.cellprofiler.runtime.object_measurement_vectors import (
    CellProfilerMeasurementVector,
    resolve_object_measurement_vector_batch,
    CellProfilerObjectMeasurementVectorBinding,
)
from openhcs.interop.cellprofiler.runtime.output_record_request import CellProfilerOutputRecordRequest
from openhcs.interop.cellprofiler.runtime.runtime_profile import log_module_profile
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
    optional_setting_value,
    setting_names,
    setting_values,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_math import ImageMathOperation as MathOperation

from abc import ABC
from dataclasses import dataclass, replace
from enum import Enum
from types import MappingProxyType
from typing import ClassVar, TypeAlias
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowValueField,
)
from arraypipe.util.field_spec import FieldSpec
from arraypipe.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValueSet
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin

MathOperandSliceValue: TypeAlias = float | np.ndarray

MathOperandValue: TypeAlias = MathOperandSliceValue | RuntimeSliceAlignedValueSet[MathOperandSliceValue]

class CalculateMathRoundingMethod(CellProfilerLiteralEnumMixin, Enum):
    """CalculateMath rounding modes and their CellProfiler UI literals."""

    _apply_fn: Callable[[np.ndarray, MathCalculationRequest], np.ndarray]

    def __new__(
        cls,
        absorbed_value: str,
        apply_fn: Callable[[np.ndarray, MathCalculationRequest], np.ndarray],
        *cellprofiler_literals: str,
    ) -> CalculateMathRoundingMethod:
        member = object.__new__(cls)
        member._value_ = absorbed_value
        member.cellprofiler_literals = (absorbed_value, *cellprofiler_literals)
        member._apply_fn = apply_fn
        return member

    NOT_ROUNDED = ("not_rounded", lambda value, _req: value, "Not rounded")
    DECIMAL_PLACES = (
        "decimal_places",
        lambda value, req: np.around(value, req.rounding_digits),
        "Rounded to a specified number of decimal places",
    )
    FLOOR = (
        "floor",
        lambda value, _req: np.floor(value),
        "Rounded down to the next-lowest integer",
    )
    CEILING = (
        "ceiling",
        lambda value, _req: np.ceil(value),
        "Rounded up to the next-highest integer",
    )

    def apply(self, value: np.ndarray, request: MathCalculationRequest) -> np.ndarray:
        return self._apply_fn(value, request)

@dataclass(frozen=True, slots=True)
class MathResultColumnarRows(ColumnarRows):
    """Columnar CalculateMath result rows."""

    columns: MappingProxyType[str, np.ndarray | Sequence[object]]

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

    def transform(self, value: MathOperandValue) -> np.ndarray:
        """Apply this multiplicative/exponential transform."""
        return np.power(
            np.asarray(value, dtype=float) * self.multiplicand, self.exponent
        )

@dataclass(frozen=True)
class MathOperand(MathPowerTransform):
    """One CellProfiler CalculateMath operand and its pre-transform."""

    value: MathOperandValue

    @property
    def transformed(self) -> np.ndarray:
        return self.transform(self.value)

@dataclass(frozen=True)
class MathFinalTransform(MathPowerTransform):
    """Post-operation transform for non-identity math operations."""

    addend: float

    def apply(self, value: np.ndarray, *, apply_power: bool) -> np.ndarray:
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

    def apply(self, value: np.ndarray) -> np.ndarray:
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
    rounding: CalculateMathRoundingMethod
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

    def apply_operation(self) -> np.ndarray:
        op = self.operation
        if op is MathOperation.NONE:
            return self.operand1.transformed
        if op is MathOperation.ADD:
            return self.operand1.transformed + self.operand2.transformed
        if op is MathOperation.SUBTRACT:
            return self.operand1.transformed - self.operand2.transformed
        if op is MathOperation.MULTIPLY:
            return self.operand1.transformed * self.operand2.transformed
        if op is MathOperation.DIVIDE:
            denominator = self.operand2.transformed
            with np.errstate(divide="ignore", invalid="ignore"):
                result = self.operand1.transformed / denominator
            if np.isscalar(result) or np.asarray(result).ndim == 0:
                return np.asarray(np.nan) if float(denominator) == 0.0 else np.asarray(result)
            return np.where(denominator == 0, np.nan, result)
        raise ValueError(f"Unsupported CalculateMath operation: {op!r}")

    def aligned_operands(
        self,
    ) -> tuple[tuple[int, MathOperandSliceValue, MathOperandSliceValue], ...] | None:
        """Slice alignment policy for CalculateMath runtime operands."""
        operand1 = self.operand1.value
        operand2 = self.operand2.value
        aligned_values = tuple(
            value
            for value in (operand1, operand2)
            if isinstance(value, RuntimeSliceAlignedValueSet)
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

    def result_rows(
        self,
        result: np.ndarray,
        slice_index: int = 0,
    ) -> MathResultColumnarRows:
        """Project CalculateMath scalar/vector outputs into exact measurement rows."""
        result_values = np.asarray(result, dtype=float)
        feature_name = f"Math_{self.output_name}"
        flat_results = result_values.reshape(-1)
        object_names = self.object_names if result_values.ndim > 0 else (None,)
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
                    "slice_index": np.full(row_count, slice_index, dtype=np.int64),
                    "object_name": tuple(
                        object_name
                        for object_name in object_names
                        for _index in range(object_count)
                    ),
                    MeasurementRowAxisField.OBJECT_LABEL.value: object_labels,
                    "output_name": (self.output_name,) * row_count,
                    MeasurementRowAxisField.FEATURE_NAME.value: (feature_name,) * row_count,
                    MeasurementRowValueField.RESULT_VALUE.value: np.tile(
                        flat_results,
                        len(object_names),
                    ),
                }
            )
        )

    def calculate_scalar_result(self) -> np.ndarray:
        result = self.apply_operation()
        if self.take_log10:
            result = np.where(result > 0, np.log10(result), np.nan)
        result = self.final.apply(
            result,
            apply_power=self.operation is not MathOperation.NONE,
        )
        result = self.rounding.apply(result, self)
        return self.bounds.apply(result)

    def execute_rows(self) -> ColumnarRows:
        """Execute CellProfiler CalculateMath semantics for one runtime request."""
        aligned_operands = self.aligned_operands()
        if aligned_operands is None:
            return self.result_rows(self.calculate_scalar_result())
        row_batches = [
            slice_request.result_rows(
                slice_request.calculate_scalar_result(),
                slice_index,
            )
            for slice_index, operand1_value, operand2_value in aligned_operands
            for slice_request in (
                self.for_operand_values(
                    operand1_value=operand1_value, operand2_value=operand2_value
                ),
            )
        ]
        return ConcatenatedColumnarRows(tuple(row_batches))



def _row_field_text(
    row_mapping: Mapping[str, object],
    field_name: str,
    missing_label: str,
) -> str:
    value = row_mapping.get(field_name)
    return str(value) if value else missing_label

def _operand_row_source_text(
    table_name: str,
    row_mapping: Mapping[str, object],
) -> str:
    row_axis = MeasurementRowAxisField.SLICE_INDEX
    return (
        f"{table_name}:"
        f"{_row_field_text(row_mapping, MeasurementRowAxisField.SOURCE_IMAGE_NAME.value, '<none>')}:"
        f"{_row_field_text(row_mapping, MeasurementRowAxisField.FEATURE_NAME.value, '<wide>')}:"
        f"{row_axis.value}="
        f"{_row_field_text(row_mapping, row_axis.value, '<none>')}"
    )

def _measurement_image_operand_axis_field(
    measurement_tables: tuple[MeasurementTable, ...],
) -> MeasurementRowAxisField | None:
    """Resolve the row-axis field for image-level CalculateMath operands."""
    if not measurement_tables:
        return None
    axis = MeasurementRowAxisField.SLICE_INDEX
    declarations = tuple(
        axis.value in {field.name for field in table.rows.fields}
        for table in measurement_tables
    )
    if all(declarations):
        return axis
    if not any(declarations):
        return None
    raise ValueError(
        f"Image-level measurement table schemas disagree about the "
        f"{axis.value!r} axis."
    )

def resolve_measurement_image_operand_tables(
    adapter: CellProfilerRuntimeAdapter,
    feature_name: str,
    *,
    group_key: str | None = None,
) -> tuple[MeasurementTable, ...]:
    """Return declared image-measurement inputs that carry the feature."""
    query = MeasurementFeatureQuery(
        feature_name,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    )
    source_records = adapter.declared_measurement_input_records(
        group_key=group_key,
        match_group=False,
    )
    if not source_records:
        raise ValueError(
            f"Image feature {query.feature_name!r} requires a declared "
            "MeasurementsArtifactType runtime input."
        )
    return tuple(
        table
        for record in source_records
        for table in (require_instance(record.data, MeasurementTable),)
        if (
            query.table_may_carry_feature(table)
            or query.optional_value_index((table,)) is not None
        )
    )

def resolve_measurement_image_operand_vectors(
    measurement_tables: tuple[MeasurementTable, ...],
    feature_name: str,
) -> tuple[np.ndarray, ...] | None:
    """Resolve image-level CalculateMath operands into slice-aligned values."""
    matched: list[tuple[Mapping[str, object], float, str]] = []
    query = MeasurementFeatureQuery(
        feature_name,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    )
    axis_name = MeasurementRowAxisField.SLICE_INDEX.value
    for table in measurement_tables:
        declared_fields = {field.name for field in table.rows.fields}
        declares_slice_axis = axis_name in declared_fields
        for row in measurement_rows((table,)):
            row_mapping = measurement_row_mapping(row)
            if measurement_row_has_object_identity(row_mapping):
                continue
            value = query.row_value(row)
            if value is None:
                continue
            row_has_slice_axis = axis_name in row_mapping
            if declared_fields and row_has_slice_axis is not declares_slice_axis:
                raise ValueError(
                    f"Measurement table {table.name!r} rows disagree with its "
                    "declared slice_index schema."
                )
            matched.append(
                (
                    row_mapping,
                    coerce_numeric_float(value, feature_name),
                    _operand_row_source_text(table.name, row_mapping),
                )
            )
    if not matched:
        raise ValueError(
            f"Measurement feature {feature_name!r} has no declared rows."
        )
    if _measurement_image_operand_axis_field(measurement_tables) is None:
        return None

    rows_by_slice: dict[int, list[tuple[float, str]]] = {}
    for row_mapping, value, source in matched:
        raw_slice = row_mapping.get(axis_name)
        if raw_slice in (None, ""):
            raise ValueError(f"Measurement row does not declare axis {axis_name!r}.")
        rows_by_slice.setdefault(int(coerce_numeric_float(raw_slice, axis_name)), []).append((value, source))

    expected_indices = set(range(len(rows_by_slice)))
    if set(rows_by_slice) != expected_indices:
        raise ValueError(
            f"Measurement feature {feature_name!r} has non-contiguous "
            f"slice_index projection values {sorted(rows_by_slice)}; "
            f"expected {sorted(expected_indices)}."
        )

    slice_values: list[np.ndarray] = []
    for slice_index in range(len(expected_indices)):
        rows = rows_by_slice[slice_index]
        if len(rows) != 1:
            raise ValueError(
                f"Measurement feature {feature_name!r} resolved to "
                f"{len(rows)} values on slice {slice_index}; expected exactly "
                f"one scalar value. Sources: {[source for _, source in rows]!r}."
            )
        slice_values.append(np.asarray(rows[0][0], dtype=float))
    return tuple(slice_values)



class _CalculateMathNumeratorObjectRelation(ArtifactSpecRelation):
    """Bind the numerator operand to one exact object-label input."""

    relation_key = "calculate_math_numerator_object"


class _CalculateMathDenominatorObjectRelation(ArtifactSpecRelation):
    """Bind the denominator operand to one exact object-label input."""

    relation_key = "calculate_math_denominator_object"


class _CalculateMathObjectNamesRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound object identities represented by CalculateMath rows."""

    parameter_name = "object_names"
    annotation_type = tuple[str, ...]
    parameter_default = ()


class _CalculateMathOperandValueRuntimeParameter(KeywordRuntimeParameter):
    """Shared math operand annotation and default for CalculateMath runtime inputs."""

    annotation_type = MathOperandValue
    parameter_default = 0.0


class _CalculateMathOperand1ValueRuntimeParameter(
    _CalculateMathOperandValueRuntimeParameter
):
    """Runtime-bound numerator resolved from compiled measurement inputs."""

    parameter_name = "operand1_value"


class _CalculateMathOperand2ValueRuntimeParameter(
    _CalculateMathOperandValueRuntimeParameter
):
    """Runtime-bound denominator resolved from compiled measurement inputs."""

    parameter_name = "operand2_value"


class CalculateMathModule(
    CellProfilerObjectInputPolicyMixin,
    PriorMeasurementArtifactInputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
):
    module_name = "CalculateMath"
    function_name = "calculate_math"
    measurement_category_prefixes = (("math",),)
    calculated_measurement_feature_prefixes = (("math",),)
    binds_without_declared_inputs = True

    @classmethod
    def invocation_domain_inputs(
        cls,
        contract: CallableContract,
        declared_inputs: tuple[ArtifactSpec, ...],
    ) -> tuple[ArtifactSpec, ...]:
        """Use the first required object operand as the correlated row domain."""
        object_inputs = tuple(
            spec
            for spec in ArtifactSpecCollection(declared_inputs).of_artifact_type(
                ObjectLabelsArtifactType
            )
            if spec.required
        )
        if object_inputs:
            return object_inputs[:1]
        return super().invocation_domain_inputs(contract, declared_inputs)

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        started_at = time.perf_counter()
        bound = super().bind_runtime_inputs(request)
        operand_object_specs = cls.operand_object_specs(request)
        operand_bindings = cls.object_operand_bindings(
            request,
            operand_object_specs=operand_object_specs,
        )
        if operand_bindings is not None:
            vectors = resolve_object_measurement_vector_batch(operand_bindings)
            log_module_profile(
                "calculate_math_bind_total", time.perf_counter() - started_at
            )
            return {
                **bound,
                **cls.bound_operand_kwargs(
                    operand_object_specs,
                    operand1_value=vectors[0].runtime_value,
                    operand2_value=vectors[1].runtime_value,
                ),
            }
        bound_operands: list[RuntimeCallableArgument] = []
        for operand_label, feature_kwarg, object_spec in (
            ("1", "operand1_feature", operand_object_specs[0]),
            ("2", "operand2_feature", operand_object_specs[1]),
        ):
            operand_started_at = time.perf_counter()
            feature_name = request.require_string_kwarg(feature_kwarg)
            count_object_name = count_feature_object_name(feature_name)
            if count_object_name is not None:
                operand_value = cls._count_operand_value(request, count_object_name)
            elif object_spec is not None:
                operand_value = (
                    CellProfilerObjectMeasurementVectorBinding.for_object(
                        request, object_ref=object_spec, feature_name=feature_name
                    )
                    .vector()
                    .runtime_value
                )
            else:
                operand_value = cls.image_operand_value(request, feature_name)
            bound_operands.append(operand_value)
            log_module_profile(
                "calculate_math_operand_bind",
                time.perf_counter() - operand_started_at,
                operand=operand_label,
            )
        log_module_profile(
            "calculate_math_bind_total", time.perf_counter() - started_at
        )
        return {
            **bound,
            **cls.bound_operand_kwargs(
                operand_object_specs,
                operand1_value=bound_operands[0],
                operand2_value=bound_operands[1],
            ),
        }

    @classmethod
    def bound_operand_kwargs(
        cls,
        operand_object_specs: tuple[ArtifactSpec | None, ArtifactSpec | None],
        *,
        operand1_value: RuntimeCallableArgument,
        operand2_value: RuntimeCallableArgument,
    ) -> dict[str, RuntimeCallableArgument]:
        """Return values and exact object identities supplied by the executor."""
        return {
            _CalculateMathOperand1ValueRuntimeParameter.require_parameter_name(): operand1_value,
            _CalculateMathOperand2ValueRuntimeParameter.require_parameter_name(): operand2_value,
            _CalculateMathObjectNamesRuntimeParameter.require_parameter_name(): tuple(
                dict.fromkeys(
                    spec.name for spec in operand_object_specs if spec is not None
                )
            ),
        }

    @classmethod
    def operand_object_specs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> tuple[ArtifactSpec | None, ArtifactSpec | None]:
        """Resolve operand object identities from exact output-contract relations."""
        return (
            cls._operand_object_spec(request, _CalculateMathNumeratorObjectRelation),
            cls._operand_object_spec(request, _CalculateMathDenominatorObjectRelation),
        )

    @staticmethod
    def _operand_object_spec(
        request: RuntimeInputBindingRequest,
        relation_type: type[ArtifactSpecRelation],
    ) -> ArtifactSpec | None:
        relations = tuple(
            relation
            for output in request.adapter.request.require_callable_contract().artifact_outputs
            if output.artifact_type is MeasurementsArtifactType
            for relation in output.relations
            if isinstance(relation, relation_type)
        )
        if not relations:
            return None
        if len(relations) != 1:
            raise ValueError(
                f"CalculateMath requires at most one {relation_type.__name__}; "
                f"got {len(relations)}."
            )
        object_spec = ArtifactSpecCollection(
            ArtifactSpecCollection(request.object_inputs).unique(
                conflict_context="CalculateMath object input"
            )
        ).by_ref(relations[0].source)
        if object_spec is None:
            raise ValueError(
                "CalculateMath operand relation references an object input absent "
                f"from the active runtime contract: {relations[0].source!r}."
            )
        return object_spec

    @classmethod
    def object_operand_bindings(
        cls,
        request: RuntimeInputBindingRequest,
        *,
        operand_object_specs: tuple[ArtifactSpec | None, ArtifactSpec | None],
    ) -> tuple[CellProfilerObjectMeasurementVectorBinding, ...] | None:
        del cls
        bindings: list[CellProfilerObjectMeasurementVectorBinding] = []
        for feature_kwarg, object_spec in zip(
            ("operand1_feature", "operand2_feature"),
            operand_object_specs,
            strict=True,
        ):
            feature_name = request.require_string_kwarg(feature_kwarg)
            if (
                object_spec is None
                or count_feature_object_name(feature_name) is not None
            ):
                return None
            bindings.append(
                CellProfilerObjectMeasurementVectorBinding.for_object(
                    request, object_ref=object_spec, feature_name=feature_name
                )
            )
        return tuple(bindings)

    @staticmethod
    def _count_operand_value(
        request: RuntimeInputBindingRequest,
        count_object_name: str,
    ) -> RuntimeCallableArgument:
        labels = request.adapter.get_objects(count_object_name)
        domain = labels.object_label_domain()
        object_id_domains = domain.scope(labels).plane_domains(domain=domain)
        counts = tuple(float(len(object_ids)) for object_ids in object_id_domains)
        if labels.declared_plane_projection() is None:
            return counts[0]
        return RuntimeSliceAlignedValues(counts)

    @classmethod
    def image_operand_value(
        cls,
        request: RuntimeInputBindingRequest,
        feature_name: str,
    ) -> RuntimeCallableArgument:
        del cls
        declared_measurement_tables = request.declared_measurement_tables()
        if declared_measurement_tables:
            declared_slice_values = resolve_measurement_image_operand_vectors(
                declared_measurement_tables,
                feature_name,
            )
            if declared_slice_values is not None:
                return CellProfilerMeasurementVector(
                    declared_slice_values
                ).slice_aligned_value
            return MeasurementFeatureQuery(
                feature_name, dialect=CELLPROFILER_MEASUREMENT_DIALECT
            ).scalar_value(declared_measurement_tables)
        tables_started_at = time.perf_counter()
        measurement_tables = resolve_measurement_image_operand_tables(
            request.adapter, feature_name
        )
        log_module_profile(
            "calculate_math_measurement_tables",
            time.perf_counter() - tables_started_at,
            feature=feature_name,
            count=len(measurement_tables),
        )
        slice_started_at = time.perf_counter()
        slice_values = resolve_measurement_image_operand_vectors(
            measurement_tables, feature_name
        )
        log_module_profile(
            "calculate_math_image_operand_slices",
            time.perf_counter() - slice_started_at,
            feature=feature_name,
            sliced=slice_values is not None,
        )
        if slice_values is None:
            scalar_started_at = time.perf_counter()
            scalar_value = MeasurementFeatureQuery(
                feature_name, dialect=CELLPROFILER_MEASUREMENT_DIALECT
            ).scalar_value(measurement_tables)
            log_module_profile(
                "calculate_math_image_operand_scalar",
                time.perf_counter() - scalar_started_at,
                feature=feature_name,
            )
            return scalar_value
        return CellProfilerMeasurementVector(slice_values).slice_aligned_value

    @classmethod
    def measurement_record_object_name(
        cls,
        request: CellProfilerOutputRecordRequest,
        rows: ColumnarRows,
    ) -> str | None:
        """Use row ownership when all rows declare the same object set."""
        object_name = cls.homogeneous_row_object_name(rows)
        if object_name is not None:
            return object_name
        return super().measurement_record_object_name(request, rows)

    @classmethod
    def homogeneous_row_object_name(cls, rows: ColumnarRows) -> str | None:
        object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
        if object_name_field not in rows.columns:
            return None
        return cls._single_nonempty_object_name(rows.column_values(object_name_field))

    @staticmethod
    def _single_nonempty_object_name(values: Iterable[object]) -> str | None:
        candidate = None
        for value in values:
            if value in (None, ""):
                continue
            name = str(value)
            if candidate is None:
                candidate = name
                continue
            if name != candidate:
                return None
        return candidate

    output_measurement_setting = SettingNameFamily("Name the output measurement")
    operation_setting = SettingNameFamily("Operation")
    numerator_objects_setting = SettingNameFamily("Select the numerator objects")
    numerator_measurement_setting = SettingNameFamily(
        "Select the numerator measurement"
    )
    denominator_objects_setting = SettingNameFamily("Select the denominator objects")
    denominator_measurement_setting = SettingNameFamily(
        "Select the denominator measurement"
    )
    numerator_measurement_type_setting = SettingNameFamily(
        "Select the numerator measurement type"
    )
    denominator_measurement_type_setting = SettingNameFamily(
        "Select the denominator measurement type"
    )
    operand_multiplicand_setting = SettingNameFamily("Multiply the above operand by")
    operand_exponent_setting = SettingNameFamily("Raise the power of above operand by")
    operand1_multiplicand_binding = SettingToKeywordBinding(
        operand_multiplicand_setting,
        "operand1_multiplicand",
    )
    operand1_exponent_binding = SettingToKeywordBinding(
        operand_exponent_setting,
        "operand1_exponent",
    )
    operand2_multiplicand_binding = SettingToKeywordBinding(
        operand_multiplicand_setting,
        "operand2_multiplicand",
    )
    operand2_exponent_binding = SettingToKeywordBinding(
        operand_exponent_setting,
        "operand2_exponent",
    )
    indexed_operand_setting_bindings = (
        (operand1_multiplicand_binding, 0),
        (operand1_exponent_binding, 0),
        (operand2_multiplicand_binding, 1),
        (operand2_exponent_binding, 1),
    )
    take_log10_setting = SettingNameFamily("Take log10 of result?")
    final_multiplicand_setting = SettingNameFamily("Multiply the result by")
    final_exponent_setting = SettingNameFamily("Raise the power of result by")
    final_addend_setting = SettingNameFamily("Add to the result")
    rounding_setting = SettingNameFamily("How should the output value be rounded?")
    rounding_digits_setting = SettingNameFamily(
        "Enter how many decimal places the value should be rounded to"
    )
    constrain_lower_bound_setting = SettingNameFamily(
        "Constrain the result to a lower bound?"
    )
    lower_bound_setting = SettingNameFamily("Enter the lower bound")
    constrain_upper_bound_setting = SettingNameFamily(
        "Constrain the result to an upper bound?"
    )
    upper_bound_setting = SettingNameFamily("Enter the upper bound")
    numerator_objects_binding = SettingToKeywordBinding.input(
        numerator_objects_setting,
        ObjectLabelsArtifactType,
        parse=normalized_symbol_name,
    )
    denominator_objects_binding = SettingToKeywordBinding.input(
        denominator_objects_setting,
        ObjectLabelsArtifactType,
        parse=normalized_symbol_name,
    )

    @classmethod
    def active_artifact_bindings(cls, module=None, *, invocation_key=None):
        """Return only operand rows that select an object measurement domain."""

        bindings = super().active_artifact_bindings(
            module,
            invocation_key=invocation_key,
        )
        if module is None:
            return bindings
        object_bindings = frozenset(
            cls.declared_artifact_bindings(
                plan_type=ArtifactInputPlan,
                artifact_type=ObjectLabelsArtifactType,
            )
        )
        return tuple(
            binding
            for binding in bindings
            if binding not in object_bindings
            or normalized_symbol_name(
                optional_setting_value(module, binding.setting_name) or ""
            )
            is not None
        )

    numerator_measurement_binding = MeasurementFeatureSettingBinding(
        numerator_measurement_setting,
        "operand1_feature",
        str,
    )
    denominator_measurement_binding = MeasurementFeatureSettingBinding(
        denominator_measurement_setting,
        "operand2_feature",
        str,
    )
    setting_bindings = (
        numerator_objects_binding,
        denominator_objects_binding,
        SettingToKeywordBinding(output_measurement_setting, "output_name", str),
        SettingToKeywordBinding(operation_setting, "operation"),
        numerator_measurement_binding,
        denominator_measurement_binding,
        SettingToKeywordBinding(take_log10_setting, "take_log10"),
        SettingToKeywordBinding(
            final_multiplicand_setting,
            "final_multiplicand",
        ),
        SettingToKeywordBinding(final_exponent_setting, "final_exponent"),
        SettingToKeywordBinding(final_addend_setting, "final_addend"),
        SettingToKeywordBinding(
            rounding_setting,
            "rounding",
            CalculateMathRoundingMethod.from_literal,
        ),
        SettingToKeywordBinding(rounding_digits_setting, "rounding_digits"),
        SettingToKeywordBinding(
            constrain_lower_bound_setting,
            "constrain_lower_bound",
        ),
        SettingToKeywordBinding(lower_bound_setting, "lower_bound"),
        SettingToKeywordBinding(
            constrain_upper_bound_setting,
            "constrain_upper_bound",
        ),
        SettingToKeywordBinding(upper_bound_setting, "upper_bound"),
    )
    ignored_settings = (
        numerator_measurement_type_setting,
        denominator_measurement_type_setting,
    )

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind public settings and privately parse the two repeated operand rows."""

        bound = cls._bind_declared_settings(module, binder=binder)
        kwargs = dict(bound.kwargs)
        for binding, index in cls.indexed_operand_setting_bindings:
            values = setting_values(module, binding.setting_name)
            raw_value = values[index] if index < len(values) else "1.0"
            kwargs[binding.require_parameter_name()] = binder.parse_value(
                setting_names(binding.setting_name)[0],
                raw_value,
            )
        unmapped_kwargs = dict(bound.unmapped_kwargs)
        for setting_name in (
            cls.operand_multiplicand_setting,
            cls.operand_exponent_setting,
        ):
            for concrete_name in setting_name.names:
                unmapped_kwargs.pop(cls.normalize_setting_name(concrete_name), None)
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(kwargs, unmapped_kwargs),
        )

    @classmethod
    def operand_object_names(
        cls,
        module: ModuleBlock,
    ) -> tuple[str | None, str | None]:
        """Return object identities selected by the two operand rows."""

        return tuple(
            normalized_symbol_name(optional_setting_value(module, object_setting) or "")
            or count_feature_object_name(
                optional_setting_value(module, feature_setting) or ""
            )
            for object_setting, feature_setting in zip(
                (
                    cls.numerator_objects_setting,
                    cls.denominator_objects_setting,
                ),
                (
                    cls.numerator_measurement_setting,
                    cls.denominator_measurement_setting,
                ),
                strict=True,
            )
        )

    @classmethod
    def artifact_contract_inputs(
        cls,
        module,
        *,
        invocation_key,
        step_context,
    ):
        inputs = ArtifactSpecCollection(
            super().artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
            )
        ).unique(conflict_context="CalculateMath artifact input")
        declared_object_names = (
            ArtifactSpecCollection(inputs)
            .for_artifact_type(ObjectLabelsArtifactType)
            .name_set()
        )
        operand_object_bindings = (
            cls.numerator_objects_binding,
            cls.denominator_objects_binding,
        )
        operand_object_names = cls.operand_object_names(module)
        operand_object_bindings_by_name = tuple(
            (name, binding)
            for index, (name, binding) in enumerate(
                zip(
                    operand_object_names,
                    operand_object_bindings,
                    strict=True,
                )
            )
            if name is not None and name not in operand_object_names[:index]
        )
        return (
            *inputs,
            *(
                cls.require_available_artifact_input(
                    module,
                    binding=binding,
                    name=name,
                    invocation_key=invocation_key,
                    step_context=step_context,
                )
                for name, binding in operand_object_bindings_by_name
                if name not in declared_object_names
            ),
        )

    @classmethod
    def measurement_output_relations(
        cls,
        module,
        *,
        invocation_key,
        step_context,
        artifact_inputs: ArtifactSpecCollection,
    ):
        provenance_relations = super().measurement_output_relations(
            module,
            invocation_key=invocation_key,
            step_context=step_context,
            artifact_inputs=artifact_inputs,
        )
        operand_names = cls.operand_object_names(module)
        operand_relations = tuple(
            relation_type(
                source=artifact_inputs.require_by_name_and_artifact_type(
                    name,
                    ObjectLabelsArtifactType,
                ).ref()
            )
            for relation_type, name in zip(
                (
                    _CalculateMathNumeratorObjectRelation,
                    _CalculateMathDenominatorObjectRelation,
                ),
                operand_names,
                strict=True,
            )
            if name is not None
        )
        return (*provenance_relations, *operand_relations)


@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=Pure2DContract)
@runtime_bound_parameters(
    _CalculateMathOperand1ValueRuntimeParameter,
    _CalculateMathOperand2ValueRuntimeParameter,
    _CalculateMathObjectNamesRuntimeParameter,
)
def calculate_math(
    image: np.ndarray,
    operand1_value: MathOperandValue = 0.0,
    operand2_value: MathOperandValue = 0.0,
    operand1_feature: str | None = None,
    operand2_feature: str | None = None,
    operation: MathOperation = MathOperation.NONE,
    operand1_multiplicand: float = 1.0,
    operand1_exponent: float = 1.0,
    operand2_multiplicand: float = 1.0,
    operand2_exponent: float = 1.0,
    take_log10: bool = False,
    final_multiplicand: float = 1.0,
    final_exponent: float = 1.0,
    final_addend: float = 0.0,
    rounding: CalculateMathRoundingMethod = CalculateMathRoundingMethod.NOT_ROUNDED,
    rounding_digits: int = 0,
    constrain_lower_bound: bool = False,
    lower_bound: float = 0.0,
    constrain_upper_bound: bool = False,
    upper_bound: float = 1.0,
    output_name: str = "Measurement",
    *,
    object_names: tuple[str, ...] = (),
) -> tuple[np.ndarray, ColumnarRows]:
    """Perform CellProfiler CalculateMath measurement-row execution.

    Args:
        operand1_multiplicand: Factor applied to the first operand before its
            exponent.
        operand1_exponent: Power applied after scaling the first operand.
        operand2_multiplicand: Factor applied to the second operand before its
            exponent.
        operand2_exponent: Power applied after scaling the second operand.
    """
    del operand1_feature, operand2_feature
    request = MathCalculationRequest(
        operand1=MathOperand(
            value=operand1_value,
            multiplicand=operand1_multiplicand,
            exponent=operand1_exponent,
        ),
        operand2=MathOperand(
            value=operand2_value,
            multiplicand=operand2_multiplicand,
            exponent=operand2_exponent,
        ),
        operation=operation,
        take_log10=take_log10,
        final=MathFinalTransform(
            multiplicand=final_multiplicand,
            exponent=final_exponent,
            addend=final_addend,
        ),
        rounding=rounding,
        rounding_digits=rounding_digits,
        bounds=MathBounds(
            constrain_lower=constrain_lower_bound,
            lower=lower_bound,
            constrain_upper=constrain_upper_bound,
            upper=upper_bound,
        ),
        output_name=output_name,
        object_names=tuple(dict.fromkeys(object_names)),
    )
    return (image, request.execute_rows())


__all__ = public_names_from_objects(
    calculate_math,
)
