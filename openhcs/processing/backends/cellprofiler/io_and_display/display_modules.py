"""CellProfiler display module declarations and implementations."""

from __future__ import annotations


import numpy as np
from arraypipe.measurements.measurement_feature_queries import MeasurementFeatureQuery
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.module_prior_measurement_declarations import PriorMeasurementArtifactInputModule
from openhcs.interop.cellprofiler.module_declarations import (
    CellProfilerModule,
)
from openhcs.interop.cellprofiler.module_artifact_declarations import MeasurementArtifactOutputModule
from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    CellProfilerObjectInputPolicyMixin,
    MeasurementTablesRuntimeParameter,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)

from openhcs.processing.backends.cellprofiler.io_and_display.display_data_on_image_renderer import ColorMapScale


ColorMapScale.USE_MEASUREMENT_RANGE.cellprofiler_literals = (
    "Use this image's measurement range",
)


def _measurement_vector(
    measurement_tables: tuple[MeasurementTable, ...],
    *,
    feature_name: str,
    object_name: str | None,
) -> np.ndarray:
    """Resolve one exact numeric feature vector from declared measurement tables."""

    if not feature_name.strip():
        raise ValueError("Display modules require a selected measurement feature.")
    if not measurement_tables:
        raise ValueError(
            "Display modules require declared prior measurement artifacts."
        )
    values_by_label, positional_values = MeasurementFeatureQuery(
        feature_name,
        object_name=object_name,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    ).value_index(measurement_tables)
    values = (
        tuple(values_by_label[label] for label in sorted(values_by_label))
        if values_by_label
        else tuple(positional_values)
    )
    return np.asarray(values, dtype=float)


class DisplayModule(CellProfilerModule):
    """Parent for CellProfiler display/export debug sections."""


class DisplayMeasurementInputPolicy(
    CellProfilerObjectInputPolicyMixin,
    PriorMeasurementArtifactInputModule,
    MeasurementArtifactOutputModule,
    DisplayModule,
):
    """Bind only declaration-selected prior measurements to display callables."""

    binds_without_declared_inputs = True

    @classmethod
    def prior_measurement_artifact_inputs(
        cls,
        module,
        *,
        step_context,
        direct_inputs,
    ):
        inputs = super().prior_measurement_artifact_inputs(
            module,
            step_context=step_context,
            direct_inputs=direct_inputs,
        )
        if not inputs:
            raise ValueError(
                f"{cls.module_name} requires at least one selected prior "
                "measurement feature."
            )
        return inputs

    @classmethod
    def bind_runtime_inputs(
        cls,
        request: RuntimeInputBindingRequest,
    ) -> dict[str, RuntimeCallableArgument]:
        bound = super().bind_runtime_inputs(request)
        tables = request.declared_measurement_tables()
        if not tables:
            raise ValueError(
                f"{request.adapter.request.require_callable_contract().module_name} requires declared prior "
                "measurement artifacts."
            )
        bound[MeasurementTablesRuntimeParameter.require_parameter_name()] = (
            tables
        )
        return bound
