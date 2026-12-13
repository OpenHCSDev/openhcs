from __future__ import annotations

from enum import Enum

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.memory.decorators import numpy
from arraypipe.pipeline.function_contracts import runtime_bound_parameters

from openhcs.interop.cellprofiler.runtime.object_input_policies import MeasurementTablesRuntimeParameter
from openhcs.interop.cellprofiler.setting_names import (
    SettingNameFamily,
    normalized_symbol_name,
)
from openhcs.interop.cellprofiler.settings_binder import (
    MeasurementFeatureSettingBinding,
    SettingToKeywordBinding,
    cellprofiler_enum_setting_parser,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_modules import (
    DisplayMeasurementInputPolicy,
    _measurement_vector,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_renderers import ScatterPlotData


class MeasurementSource(Enum):
    IMAGE = "Image"
    OBJECT = "Object"


class ScatterPlotScaleType(Enum):
    LINEAR = "linear"
    LOG = "log"


@numpy(contract=Pure2DContract)
@runtime_bound_parameters(MeasurementTablesRuntimeParameter)
def display_scatter_plot(
    image: np.ndarray,
    x_source: MeasurementSource = MeasurementSource.IMAGE,
    x_object_name: str | None = None,
    x_measurement_feature: str = "",
    y_source: MeasurementSource = MeasurementSource.IMAGE,
    y_object_name: str | None = None,
    y_measurement_feature: str = "",
    x_scale: ScatterPlotScaleType = ScatterPlotScaleType.LINEAR,
    y_scale: ScatterPlotScaleType = ScatterPlotScaleType.LINEAR,
    title: str = "",
    *,
    measurement_tables: tuple[MeasurementTable, ...] = (),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """
    Extract scatter plot data from two measurement arrays.

    This function prepares data for scatter plot visualization by pairing
    corresponding measurements from two arrays. The actual visualization
    is handled by the OpenHCS frontend.

    Args:
        image: Input image array (H, W), passed through unchanged
        x_source: Source type for x measurements (Image or Object)
        y_source: Source type for y measurements (Image or Object)
        x_scale: Scale type for x-axis (linear or log)
        y_scale: Scale type for y-axis (linear or log)
        title: Plot title (empty string for auto-generated title)

    Returns:
        Tuple of (original image, scatter plot data)"""
    import json

    x_vals = _measurement_vector(
        measurement_tables,
        feature_name=x_measurement_feature,
        object_name=(x_object_name if x_source is MeasurementSource.OBJECT else None),
    )
    y_vals = _measurement_vector(
        measurement_tables,
        feature_name=y_measurement_feature,
        object_name=(y_object_name if y_source is MeasurementSource.OBJECT else None),
    )

    # Handle mismatched lengths - take minimum length
    min_len = min(len(x_vals), len(y_vals))
    x_vals = x_vals[:min_len]
    y_vals = y_vals[:min_len]

    # Filter out NaN and None values
    valid_mask = np.isfinite(x_vals) & np.isfinite(y_vals)
    x_vals = x_vals[valid_mask]
    y_vals = y_vals[valid_mask]

    # Apply log transform if needed (filter out non-positive values)
    if x_scale == ScatterPlotScaleType.LOG:
        positive_x = x_vals > 0
        x_vals = x_vals[positive_x]
        y_vals = y_vals[positive_x]

    if y_scale == ScatterPlotScaleType.LOG:
        positive_y = y_vals > 0
        x_vals = x_vals[positive_y]
        y_vals = y_vals[positive_y]

    # Generate title if not provided
    plot_title = (
        title if title else f"{x_measurement_feature} vs {y_measurement_feature}"
    )

    # Create scatter plot data
    scatter_data = ScatterPlotData(
        slice_index=0,
        x_values=json.dumps(x_vals.tolist()),
        y_values=json.dumps(y_vals.tolist()),
        x_label=x_measurement_feature,
        y_label=y_measurement_feature,
        x_scale=x_scale.value,
        y_scale=y_scale.value,
        title=plot_title,
        point_count=len(x_vals),
    )

    return image, DataclassMeasurementColumnarRows(
        (scatter_data,),
        row_type=ScatterPlotData,
    )


class DisplayScatterPlotModule(DisplayMeasurementInputPolicy):
    module_name = "DisplayScatterPlot"
    function_name = "display_scatter_plot"
    x_measurement_setting = SettingNameFamily(
        "Select the measurement to plot on the X-axis"
    )
    y_measurement_setting = SettingNameFamily(
        "Select the measurement to plot on the Y-axis"
    )
    x_measurement_binding = MeasurementFeatureSettingBinding(
        x_measurement_setting,
        "x_measurement_feature",
    )
    y_measurement_binding = MeasurementFeatureSettingBinding(
        y_measurement_setting,
        "y_measurement_feature",
    )
    setting_bindings = (
        SettingToKeywordBinding(
            "Type of measurement to plot on X-axis",
            "x_source",
            cellprofiler_enum_setting_parser(MeasurementSource),
        ),
        SettingToKeywordBinding(
            "Select the object to plot on the X-axis",
            "x_object_name",
            normalized_symbol_name,
        ),
        x_measurement_binding,
        SettingToKeywordBinding(
            "Type of measurement to plot on Y-axis",
            "y_source",
            cellprofiler_enum_setting_parser(MeasurementSource),
        ),
        SettingToKeywordBinding(
            "Select the object to plot on the Y-axis",
            "y_object_name",
            normalized_symbol_name,
        ),
        y_measurement_binding,
        SettingToKeywordBinding(
            "How should the X-axis be scaled?",
            "x_scale",
            cellprofiler_enum_setting_parser(ScatterPlotScaleType),
        ),
        SettingToKeywordBinding(
            "How should the Y-axis be scaled?",
            "y_scale",
            cellprofiler_enum_setting_parser(ScatterPlotScaleType),
        ),
        SettingToKeywordBinding(
            "Enter a title for the plot, if desired",
            "title",
        ),
    )
