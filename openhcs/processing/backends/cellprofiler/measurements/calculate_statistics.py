"""Experiment-level CalculateStatistics measurement semantics."""

from __future__ import annotations

from collections.abc import Sequence
from types import MappingProxyType
from typing import ClassVar

import numpy as np

from openhcs.core.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.core.callable.callable_decorators import runtime_image_execution_mode
from openhcs.core.measurements.measurement_sparse_columnar_rows import MeasurementSparseColumnarRows
from openhcs.core.payload.aligned_image_execution_modes import FullStackExecution
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactOutputPlan
from openhcs.core.artifacts.specs import ArtifactSpecCollection
from openhcs.core.artifacts.kinds import MeasurementsArtifactType
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.memory.decorators import numpy
from openhcs.core.measurements.measurement_row_materialization import MeasurementProjectedColumnarRows
from openhcs.core.pipeline.function_contracts import (
    runtime_bound_parameters,
)
from openhcs.core.measurements.runtime_measurements import MeasurementTable
from openhcs.core.measurements.runtime_measurements import (
    MeasurementScope,
    MeasurementSubject,
)
from openhcs.core.payload.runtime_tabular_values import ColumnarRows
from openhcs.interop.cellprofiler.module_settings import (
    BoundModuleSettings,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import (
    MeasurementArtifactOutputModule,
)
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    CellProfilerObjectInputPolicyMixin,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument
from openhcs.interop.cellprofiler.setting_names import setting_values
from openhcs.interop.cellprofiler.settings_binder import (
    SettingToKeywordBinding,
    parse_cellprofiler_bool,
)
from openhcs.core.callable.processing_contracts import (
    Pure2DContract,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.processing.backends.cellprofiler.measurements.calculate_statistics_math import (
    _calculate_ec50,
    _require_image_series,
    _statistics_feature_series,
    _v_factors,
    _z_factors,
)


class _CalculateStatisticsMeasurementTablesRuntimeParameter(KeywordRuntimeParameter):
    """Measurement artifacts selected by the compiled module contract."""

    parameter_name = "measurement_tables"
    annotation_type = tuple[MeasurementTable, ...]
    parameter_default = ()


class CalculateStatisticsInputPolicy(CellProfilerObjectInputPolicyMixin):
    """Bind only declaration-selected measurement artifacts at runtime."""

    binds_without_declared_inputs = True

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        bound = super().bind_runtime_inputs(request)
        tables = request.declared_measurement_tables()
        if not tables:
            raise ValueError(
                "CalculateStatistics requires declared prior measurement artifacts."
            )
        bound[
            _CalculateStatisticsMeasurementTablesRuntimeParameter.require_parameter_name()
        ] = tables
        return bound


def _statistics_rows(
    measurement_tables: Sequence[MeasurementTable],
    *,
    grouping_feature: str,
    dose_features: tuple[str, ...],
    log_transform_doses: tuple[bool, ...],
) -> ColumnarRows:
    if not measurement_tables:
        raise ValueError(
            "CalculateStatistics requires declared prior measurement artifacts."
        )
    if not dose_features:
        raise ValueError("CalculateStatistics requires at least one dose feature.")
    if len(dose_features) != len(log_transform_doses):
        raise ValueError(
            "CalculateStatistics dose features and log-transform flags must have "
            "equal cardinality."
        )

    all_series = _statistics_feature_series(measurement_tables)
    grouping = _require_image_series(all_series, grouping_feature)
    doses = tuple(
        _require_image_series(all_series, dose_feature)
        for dose_feature in dose_features
    )
    slice_indices = tuple(sorted(grouping.values_by_slice))
    if not slice_indices:
        raise ValueError("CalculateStatistics grouping feature has no image values.")
    grouping_values = grouping.aligned_values(slice_indices)
    dose_values = tuple(dose.aligned_values(slice_indices) for dose in doses)
    if any(
        not np.all(np.isfinite(values)) for values in (grouping_values, *dose_values)
    ):
        raise ValueError(
            "CalculateStatistics grouping and dose features require finite values "
            "for every image slice."
        )

    control_features = frozenset((grouping_feature, *dose_features))
    eligible = tuple(
        item
        for item in all_series
        if not (item.object_name == "Image" and item.feature_name in control_features)
    )
    if not eligible:
        return MeasurementSparseColumnarRows.from_rows((), fields=())
    data = np.column_stack(
        tuple(item.aligned_values(slice_indices) for item in eligible)
    )
    z_factors, one_tailed_z_factors, _, _ = _z_factors(grouping_values, data)
    v_factors = _v_factors(dose_values[0], data)
    ec50_values = tuple(
        _calculate_ec50(dose, data, log_transform)[:, 2]
        for dose, log_transform in zip(
            dose_values,
            log_transform_doses,
            strict=True,
        )
    )

    columns: dict[str, tuple[float]] = {}
    for feature_index, item in enumerate(eligible):
        suffix = f"{item.object_name}_{item.feature_name}"
        columns[f"Zfactor_{suffix}"] = (float(z_factors[feature_index]),)
        columns[f"Vfactor_{suffix}"] = (float(v_factors[feature_index]),)
        columns[f"OneTailedZfactor_{suffix}"] = (
            float(one_tailed_z_factors[feature_index]),
        )
        for dose_index, (dose_feature, values) in enumerate(
            zip(dose_features, ec50_values, strict=True)
        ):
            ec50_name = "EC50" if len(dose_features) == 1 else f"EC50_{dose_feature}"
            columns[f"{ec50_name}_{suffix}"] = (float(values[feature_index]),)
    fields = tuple(FieldSpec(name, float, required=False) for name in columns)
    return MeasurementProjectedColumnarRows(
        MappingProxyType(columns),
        fields=fields,
    )


@runtime_image_execution_mode(FullStackExecution)
@numpy(contract=Pure2DContract)
@runtime_bound_parameters(_CalculateStatisticsMeasurementTablesRuntimeParameter)
def calculate_statistics(
    image: np.ndarray,
    grouping_feature: str = "Metadata_Control",
    dose_features: tuple[str, ...] = ("Metadata_Dose",),
    log_transform_doses: tuple[bool, ...] = (False,),
    *,
    measurement_tables: tuple[MeasurementTable, ...] = (),
) -> tuple[np.ndarray, ColumnarRows]:
    """Calculate experiment statistics from contract-selected measurements."""
    return image, _statistics_rows(
        measurement_tables,
        grouping_feature=grouping_feature,
        dose_features=tuple(dose_features),
        log_transform_doses=tuple(bool(value) for value in log_transform_doses),
    )


class CalculateStatisticsModule(
    CalculateStatisticsInputPolicy,
    MeasurementArtifactOutputModule,
):
    module_name = "CalculateStatistics"
    function_name = "calculate_statistics"
    measurement_category_prefixes = (
        ("zfactor",),
        ("vfactor",),
        ("one", "tailed", "zfactor"),
        ("ec50",),
    )
    grouping_setting: ClassVar[str] = (
        "Select the image measurement describing the positive and negative control status"
    )
    dose_setting: ClassVar[str] = (
        "Select the image measurement describing the treatment dose"
    )
    log_transform_setting: ClassVar[str] = "Log-transform the dose values?"
    wants_figure_setting: ClassVar[str] = "Create dose-response plots?"
    figure_name_setting: ClassVar[str] = "Figure prefix"
    output_path_setting: ClassVar[str] = "Output file location"
    setting_bindings = (
        SettingToKeywordBinding(grouping_setting, "grouping_feature", str),
        SettingToKeywordBinding(
            dose_setting,
            "dose_features",
            str,
            repeated=True,
        ),
        SettingToKeywordBinding(
            log_transform_setting,
            "log_transform_doses",
            parse_cellprofiler_bool,
            repeated=True,
        ),
    )
    ignored_settings = (
        wants_figure_setting,
        figure_name_setting,
        output_path_setting,
    )

    @classmethod
    def bind_settings(cls, module, *, binder):
        """Bind repeated dose rows with exact cardinality and booleans."""
        bound = cls._bind_declared_settings(module, binder=binder)
        dose_features = tuple(setting_values(module, cls.dose_setting))
        log_transform_values = tuple(
            parse_cellprofiler_bool(value)
            for value in setting_values(module, cls.log_transform_setting)
        )
        if len(dose_features) != len(log_transform_values):
            raise ValueError(
                "CalculateStatistics parsed dose rows have mismatched feature and "
                "log-transform cardinality."
            )
        kwargs = dict(bound.kwargs)
        kwargs["dose_features"] = dose_features
        kwargs["log_transform_doses"] = log_transform_values
        return cls._finalize_bound_settings(
            module,
            binder=binder,
            bound=BoundModuleSettings(kwargs, bound.unmapped_kwargs),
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
        """Consume every prior declared measurement output exactly once."""
        direct = ArtifactSpecCollection(
            super().finalize_artifact_contract_inputs(
                module,
                invocation_key=invocation_key,
                step_context=step_context,
                artifact_inputs=artifact_inputs,
            )
        )
        prior_measurements = tuple(
            dict.fromkeys(
                producer.spec.for_plan_type(ArtifactInputPlan)
                for producer in step_context.available_artifact_producers
                if producer.spec.plan_type is ArtifactOutputPlan
                and producer.spec.artifact_type is MeasurementsArtifactType
            )
        )
        return ArtifactSpecCollection((*direct.specs, *prior_measurements)).unique(
            conflict_context="CalculateStatistics prior measurement input"
        )

    @classmethod
    def build_measurement_table(
        cls,
        *,
        name: str,
        rows: ColumnarRows,
        subject: MeasurementSubject,
        source_image_name: str | None,
        source_metadata,
    ) -> MeasurementTable:
        """Own the callable's rows as one experiment-scoped measurement table."""
        del subject, source_image_name, source_metadata
        return MeasurementTable(
            name=name,
            rows=rows,
            subject=MeasurementSubject(MeasurementScope.RUN),
            measurement_feature_owner=cls,
        )
