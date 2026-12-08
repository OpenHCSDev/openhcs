from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Self


from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
)
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.runtime.artifact_binding import RuntimeInputBindingRequest
from openhcs.interop.cellprofiler.runtime.object_input_policies import CellProfilerObjectInputPolicyMixin
from openhcs.interop.cellprofiler.setting_names import setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.processing.backends.cellprofiler.io_and_display.flagging_criteria import (
    FlagCriterion,
    FlagDefinition,
    _flag_boolean,
)


@dataclass
class FlagResult:
    """Result of flag evaluation for an image."""

    slice_index: int
    flag_name: str
    flag_value: int
    measurement_name: str
    measurement_value: float
    min_threshold: float
    max_threshold: float
    pass_fail: str


class _FlagImageMeasurementTablesRuntimeParameter(KeywordRuntimeParameter):
    """Measurement artifacts selected from repeated FlagImage criteria."""

    parameter_name = "measurement_tables"
    annotation_type = tuple[MeasurementTable, ...]
    parameter_default = ()


class FlagImageInputPolicy(CellProfilerObjectInputPolicyMixin):
    """Bind declaration-selected prior measurements to FlagImage."""

    binds_without_declared_inputs = True

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        bound = super().bind_runtime_inputs(request)
        tables = request.declared_measurement_tables()
        if not tables:
            raise ValueError("FlagImage requires declared prior measurement artifacts.")
        bound[_FlagImageMeasurementTablesRuntimeParameter.require_parameter_name()] = (
            tables
        )
        return bound


@dataclass(frozen=True, slots=True)
class FlagImagePlan:
    """Typed repeated FlagImage topology shared by parsing and execution."""

    ignore_flag_on_last_binding = SettingToKeywordBinding(
        "Ignore flag skips on last cycle?",
        "ignore_flag_on_last",
        parse_cellprofiler_bool,
    )
    flags: tuple[FlagDefinition, ...]
    ignore_flag_on_last: bool = False

    def __post_init__(self) -> None:
        if not self.flags:
            raise ValueError("FlagImage requires at least one flag definition.")
        duplicates = tuple(
            name
            for name in dict.fromkeys(flag.feature_name for flag in self.flags)
            if sum(flag.feature_name == name for flag in self.flags) > 1
        )
        if duplicates:
            raise ValueError(
                f"FlagImage declares duplicate flag features {duplicates!r}."
            )
        if any(flag.wants_skip for flag in self.flags):
            raise NotImplementedError(
                "FlagImage skip disposition is unsupported because OpenHCS has no "
                "generic runtime pipeline-disposition authority."
            )

    @classmethod
    def setting_bindings(cls) -> tuple[SettingToKeywordBinding, ...]:
        return (
            *FlagDefinition.setting_bindings(),
            *FlagCriterion.setting_bindings(),
            cls.ignore_flag_on_last_binding,
        )

    @classmethod
    def from_public_kwargs(cls, kwargs: Mapping[str, object]) -> Self:
        return cls._assemble(
            FlagDefinition.from_public_kwargs(kwargs),
            FlagCriterion.from_public_kwargs(kwargs),
            _flag_boolean(
                kwargs[cls.ignore_flag_on_last_binding.require_parameter_name()]
            ),
        )

    @classmethod
    def from_module(cls, module) -> Self:
        ignore_values = setting_values(
            module,
            cls.ignore_flag_on_last_binding.setting_name,
        )
        if len(ignore_values) != 1:
            raise ValueError(
                "FlagImage requires exactly one ignore-last-cycle setting row."
            )
        return cls._assemble(
            FlagDefinition.from_module(module),
            FlagCriterion.from_module(module),
            _flag_boolean(ignore_values[0]),
        )

    @classmethod
    def _assemble(
        cls,
        flags: tuple[FlagDefinition, ...],
        criteria: tuple[FlagCriterion, ...],
        ignore_flag_on_last: bool,
    ) -> Self:
        expected_criteria = sum(flag.measurement_count for flag in flags)
        if len(criteria) != expected_criteria:
            raise ValueError(
                "FlagImage repeated criterion columns do not match measurement counts: "
                f"expected {expected_criteria}, got {len(criteria)}."
            )
        offset = 0
        completed_flags: list[FlagDefinition] = []
        for flag in flags:
            next_offset = offset + flag.measurement_count
            completed_flags.append(flag.with_criteria(criteria[offset:next_offset]))
            offset = next_offset
        return cls(tuple(completed_flags), ignore_flag_on_last)

    def public_kwargs(self) -> dict[str, object]:
        criteria = tuple(
            criterion for flag in self.flags for criterion in flag.criteria
        )
        return {
            **FlagDefinition.flatten(self.flags),
            **FlagCriterion.flatten(criteria),
            self.ignore_flag_on_last_binding.require_parameter_name(): self.ignore_flag_on_last,
        }

    def rows(self, measurement_tables: tuple[MeasurementTable, ...]) -> ColumnarRows:
        columns: dict[str, tuple[int]] = {
            MeasurementRowAxisField.SLICE_INDEX.value: (0,)
        }
        for flag in self.flags:
            columns[flag.feature_name] = (flag.value(measurement_tables),)
        result_fields = (
            FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int),
            *(FieldSpec(flag.feature_name, int, required=False) for flag in self.flags),
        )
        return MeasurementProjectedColumnarRows(
            MappingProxyType(columns),
            fields=result_fields,
        )
