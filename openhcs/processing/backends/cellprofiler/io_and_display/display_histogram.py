from __future__ import annotations

from collections.abc import Mapping
from enum import Enum

import numpy as np
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.memory.decorators import numpy
from arraypipe.callable.function_contracts import runtime_bound_parameters

from openhcs.interop.cellprofiler.parser_models import ModuleSetting
from openhcs.interop.cellprofiler.runtime.object_input_policies import MeasurementTablesRuntimeParameter
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
    setting_names,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
    parse_cellprofiler_bool,
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_modules import (
    DisplayMeasurementInputPolicy,
    _measurement_vector,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_renderers import HistogramResult


def _parse_float_range(value: str) -> tuple[float, float]:
    parts = tuple(part.strip() for part in value.split(","))
    if len(parts) != 2 or not all(parts):
        raise ValueError(
            "CellProfiler float ranges require exactly two comma-separated values, "
            f"got {value!r}."
        )
    return float(parts[0]), float(parts[1])


class CellProfilerFloatRangeSettingBinding(SettingToKeywordBinding):
    """One CellProfiler FloatRange setting serialized as one exact CSV row."""

    def records_from_kwargs(
        self,
        kwargs: Mapping[str, object],
    ) -> tuple[ModuleSetting, ...]:
        parameter_name = self.require_parameter_name()
        if parameter_name not in kwargs:
            return ()
        value = kwargs[parameter_name]
        if not isinstance(value, (tuple, list)) or len(value) != 2:
            raise ValueError(
                f"{parameter_name} requires exactly two float values, got {value!r}."
            )
        return (
            ModuleSetting(
                setting_names(self.setting_name)[0],
                f"{float(value[0])},{float(value[1])}",
            ),
        )


class AxisScale(Enum):
    LINEAR = "linear"
    LOG = "log"


@numpy(contract=Pure2DContract)
@runtime_bound_parameters(MeasurementTablesRuntimeParameter)
def display_histogram(
    image: np.ndarray,
    object_name: str | None = None,
    measurement_feature: str = "",
    num_bins: int = 100,
    x_scale: AxisScale = AxisScale.LINEAR,
    y_scale: AxisScale = AxisScale.LINEAR,
    title: str = "",
    use_x_bounds: bool = False,
    x_bounds: tuple[float, float] = (0.0, 1.0),
    *,
    measurement_tables: tuple[MeasurementTable, ...] = (),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """
    Compute histogram statistics from object measurements.

    This function extracts measurements from labeled objects and computes
    histogram statistics. The actual histogram visualization is handled
    by the pipeline's visualization layer.

    Args:
        image: Input intensity image, shape (H, W)
        object_name: Object subject selected by the CellProfiler module
        measurement_feature: Prior object measurement selected for plotting
        num_bins: Number of histogram bins (1-1000)
        x_scale: Scale for X-axis (linear or log)
        y_scale: Scale for Y-axis (linear or log)
        use_x_bounds: Whether to apply min/max bounds to X-axis
        x_bounds: Minimum and maximum X-axis values

    Returns:
        Tuple of (original image, histogram results)"""
    del title
    values = _measurement_vector(
        measurement_tables,
        feature_name=measurement_feature,
        object_name=object_name,
    )

    # Apply log transform if needed for x-axis
    if x_scale == AxisScale.LOG:
        # Avoid log(0) by filtering out zeros and negatives
        values = values[values > 0]
        if len(values) > 0:
            values = np.log(values)

    # Apply X bounds if specified
    if use_x_bounds and len(values) > 0:
        x_min, x_max = x_bounds
        values = values[values >= x_min]
        values = values[values <= x_max]

    # Handle empty values after filtering
    if len(values) == 0:
        result = HistogramResult(
            slice_index=0,
            bin_count=num_bins,
            data_min=0.0,
            data_max=0.0,
            data_mean=0.0,
            data_std=0.0,
            data_median=0.0,
            total_count=0,
            bin_edges="",
            bin_counts="",
        )
        return image, DataclassMeasurementColumnarRows(
            (result,), row_type=HistogramResult
        )

    # Compute histogram
    counts, bin_edges = np.histogram(values, bins=num_bins)

    # Apply log transform to counts if y-scale is log
    if y_scale == AxisScale.LOG:
        counts = np.log1p(counts)  # log(1 + x) to handle zeros

    # Compute statistics
    data_min = float(np.min(values))
    data_max = float(np.max(values))
    data_mean = float(np.mean(values))
    data_std = float(np.std(values))
    data_median = float(np.median(values))

    # Convert arrays to comma-separated strings for CSV storage
    bin_edges_str = ",".join([f"{x:.6f}" for x in bin_edges])
    bin_counts_str = ",".join([f"{x:.6f}" for x in counts])

    result = HistogramResult(
        slice_index=0,
        bin_count=num_bins,
        data_min=data_min,
        data_max=data_max,
        data_mean=data_mean,
        data_std=data_std,
        data_median=data_median,
        total_count=len(values),
        bin_edges=bin_edges_str,
        bin_counts=bin_counts_str,
    )

    return image, DataclassMeasurementColumnarRows((result,), row_type=HistogramResult)


class DisplayHistogramModule(DisplayMeasurementInputPolicy):
    module_name = "DisplayHistogram"
    function_name = "display_histogram"
    object_setting = SettingNameFamily(
        "Select the object whose measurements will be displayed"
    )
    measurement_setting = SettingNameFamily("Select the object measurement to plot")
    measurement_binding = MeasurementFeatureSettingBinding(
        measurement_setting,
        "measurement_feature",
    )
    setting_bindings = (
        SettingToKeywordBinding(
            object_setting,
            "object_name",
            normalized_symbol_name,
        ),
        measurement_binding,
        SettingToKeywordBinding("Number of bins", "num_bins", parse_cellprofiler_int),
        SettingToKeywordBinding(
            "How should the X-axis be scaled?",
            "x_scale",
            cellprofiler_enum_setting_parser(AxisScale),
        ),
        SettingToKeywordBinding(
            "How should the Y-axis be scaled?",
            "y_scale",
            cellprofiler_enum_setting_parser(AxisScale),
        ),
        SettingToKeywordBinding(
            "Enter a title for the plot, if desired",
            "title",
        ),
        SettingToKeywordBinding(
            "Specify min/max bounds for the X-axis?",
            "use_x_bounds",
            parse_cellprofiler_bool,
        ),
        CellProfilerFloatRangeSettingBinding(
            "Minimum/maximum values for the X-axis",
            "x_bounds",
            _parse_float_range,
        ),
    )
