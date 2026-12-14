"""CalculateMath measurement semantics for CellProfiler-compatible processing."""

from __future__ import annotations

from arraypipe.artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.artifacts.plans import ArtifactInputPlan
from arraypipe.artifacts.specs import ArtifactSpecCollection
from arraypipe.callable.callable_decorators import runtime_image_execution_mode
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.runtime_measurements import MeasurementRowAxisField
from arraypipe.memory.decorators import numpy
from arraypipe.payload.aligned_image_execution_modes import FullStackExecution
from arraypipe.payload.runtime_tabular_values import ColumnarRows


from typing import Any

import numpy as np

from arraypipe.pipeline.function_contracts import runtime_bound_parameters

from python_introspect import public_names_from_objects
from openhcs.interop.cellprofiler.measurement_lookup import (
    count_feature_object_name,
)
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import PriorMeasurementArtifactInputModule
from openhcs.interop.cellprofiler.module_setting_coverage import BoundModuleSettings
from openhcs.interop.cellprofiler.parser_models import ModuleBlock
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
)
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
)
from openhcs.interop.cellprofiler.setting_names import (
    normalized_symbol_name,
    optional_setting_value,
    setting_names,
    setting_values,
)
from openhcs.processing.backends.cellprofiler.image_processing.image_math import ImageMathOperation as MathOperation

from openhcs.interop.cellprofiler.runtime.output_record_request import (
CellProfilerOutputRecordRequest,
)
from openhcs.processing.backends.cellprofiler.measurements.measurement_math_execution import (
    CalculateMathExecution,
    CalculateMathRoundingMethod,
    MathBounds,
    MathCalculationRequest,
    MathFinalTransform,
    MathOperand,
    MathOperandValue,
    RoundingMethod,
)
from openhcs.processing.backends.cellprofiler.measurements.measurement_math_input_policy import (
    CalculateMathInputPolicy,
    _CalculateMathDenominatorObjectRelation,
    _CalculateMathNumeratorObjectRelation,
    _CalculateMathObjectNamesRuntimeParameter,
    _CalculateMathOperand1ValueRuntimeParameter,
    _CalculateMathOperand2ValueRuntimeParameter,
)


class HomogeneousObjectNameMeasurementRecordMixin:
    """Preserve table-level object ownership for homogeneous object rows."""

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

    @staticmethod
    def homogeneous_row_object_name(rows: ColumnarRows) -> str | None:
        object_name_field = MeasurementRowAxisField.OBJECT_NAME.value
        if object_name_field not in rows.columns:
            return None
        return HomogeneousObjectNameMeasurementRecordMixin._single_nonempty_object_name(
            rows.column_values(object_name_field)
        )

    @staticmethod
    def _single_nonempty_object_name(values: Any) -> str | None:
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


class CalculateMathModule(
    HomogeneousObjectNameMeasurementRecordMixin,
    CalculateMathInputPolicy,
    PriorMeasurementArtifactInputModule,
    MeasurementArtifactOutputModule,
    ObjectArtifactInputModule,
):
    module_name = "CalculateMath"
    function_name = "calculate_math"
    measurement_category_prefixes = (("math",),)
    calculated_measurement_feature_prefixes = (("math",),)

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
    rounding: RoundingMethod = RoundingMethod.NOT_ROUNDED,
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
    return (image, CalculateMathExecution(request).result_rows)


__all__ = public_names_from_objects(
    calculate_math,
)
