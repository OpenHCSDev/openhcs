from __future__ import annotations

from enum import Enum

import numpy as np
from arraypipe.callable.processing_contracts import FlexibleContract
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
    parse_cellprofiler_int,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_modules import (
    DisplayMeasurementInputPolicy,
    _measurement_vector,
)
from openhcs.processing.backends.cellprofiler.io_and_display.display_renderers import DensityPlotData


class DensityPlotScaleType(Enum):
    LINEAR = "linear"
    LOG = "log"


@numpy(contract=FlexibleContract)
@runtime_bound_parameters(MeasurementTablesRuntimeParameter)
def display_density_plot(
    image: np.ndarray,
    x_object_name: str | None = None,
    x_measurement_feature: str = "",
    y_object_name: str | None = None,
    y_measurement_feature: str = "",
    gridsize: int = 100,
    x_scale: DensityPlotScaleType = DensityPlotScaleType.LINEAR,
    y_scale: DensityPlotScaleType = DensityPlotScaleType.LINEAR,
    colorbar_scale: DensityPlotScaleType = DensityPlotScaleType.LINEAR,
    colormap: str = "jet",
    title: str = "",
    *,
    measurement_tables: tuple[MeasurementTable, ...] = (),
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows]:
    """
    Compute 2D density histogram from two measurement arrays.

    This function takes two measurement arrays stacked along dimension 0
    and computes a 2D histogram (density plot) representation.

    Args:
        image: Shape (2, N) where image[0] contains X measurements and
               image[1] contains Y measurements. N is the number of objects.
        gridsize: Number of grid regions on each axis (1-1000). Higher values
                  increase resolution.
        x_scale: Scale for X-axis - linear or log (base 10).
        y_scale: Scale for Y-axis - linear or log (base 10).
        colorbar_scale: Scale for colorbar - linear or log (base 10).
        colormap: Colormap for the density plot visualization.
        title: Optional title for the plot.

    Returns:
        Tuple of:
        - 2D histogram array of shape (gridsize, gridsize) representing density
        - DensityPlotData with metadata about the plot"""
    x_data = _measurement_vector(
        measurement_tables,
        feature_name=x_measurement_feature,
        object_name=x_object_name,
    )
    y_data = _measurement_vector(
        measurement_tables,
        feature_name=y_measurement_feature,
        object_name=y_object_name,
    )
    pair_count = min(len(x_data), len(y_data))
    x_data = x_data[:pair_count]
    y_data = y_data[:pair_count]

    # Remove NaN and infinite values
    valid_mask = np.isfinite(x_data) & np.isfinite(y_data)
    x_data = x_data[valid_mask]
    y_data = y_data[valid_mask]

    if len(x_data) == 0:
        result = DensityPlotData.empty(
            x_scale=x_scale.value,
            y_scale=y_scale.value,
            gridsize=gridsize,
            colorbar_scale=colorbar_scale.value,
            colormap=colormap,
            title=title,
        )
        return image, DataclassMeasurementColumnarRows(
            (result,), row_type=DensityPlotData
        )

    # Apply log transform if requested
    if x_scale == DensityPlotScaleType.LOG:
        # Filter out non-positive values for log scale
        pos_mask = x_data > 0
        x_data = x_data[pos_mask]
        y_data = y_data[pos_mask]
        if len(x_data) > 0:
            x_data = np.log10(x_data)

    if y_scale == DensityPlotScaleType.LOG:
        # Filter out non-positive values for log scale
        pos_mask = y_data > 0
        x_data = x_data[pos_mask]
        y_data = y_data[pos_mask]
        if len(y_data) > 0:
            y_data = np.log10(y_data)

    if len(x_data) == 0:
        result = DensityPlotData.empty(
            x_scale=x_scale.value,
            y_scale=y_scale.value,
            gridsize=gridsize,
            colorbar_scale=colorbar_scale.value,
            colormap=colormap,
            title=title,
        )
        return image, DataclassMeasurementColumnarRows(
            (result,), row_type=DensityPlotData
        )

    # Compute data ranges
    x_min, x_max = float(np.min(x_data)), float(np.max(x_data))
    y_min, y_max = float(np.min(y_data)), float(np.max(y_data))

    # Handle edge case where min == max
    if x_min == x_max:
        x_min -= 0.5
        x_max += 0.5
    if y_min == y_max:
        y_min -= 0.5
        y_max += 0.5

    # Compute 2D histogram
    histogram, _x_edges, _y_edges = np.histogram2d(
        x_data, y_data, bins=gridsize, range=[[x_min, x_max], [y_min, y_max]]
    )

    # Apply log transform to histogram counts if requested
    if colorbar_scale == DensityPlotScaleType.LOG:
        # Add 1 to avoid log(0), then take log
        histogram = np.log10(histogram + 1)

    # Normalize to 0-1 range for visualization
    if histogram.max() > 0:
        histogram = histogram / histogram.max()

    histogram = histogram.astype(np.float32)

    result = DensityPlotData.from_histogram(
        histogram,
        x_min=x_min,
        x_max=x_max,
        y_min=y_min,
        y_max=y_max,
        x_scale=x_scale.value,
        y_scale=y_scale.value,
        gridsize=gridsize,
        num_points=len(x_data),
        colorbar_scale=colorbar_scale.value,
        colormap=colormap,
        title=title,
    )
    return image, DataclassMeasurementColumnarRows((result,), row_type=DensityPlotData)


class DisplayDensityPlotModule(DisplayMeasurementInputPolicy):
    module_name = "DisplayDensityPlot"
    function_name = "display_density_plot"
    x_object_setting = SettingNameFamily("Select the object to display on the X-axis")
    x_measurement_setting = SettingNameFamily(
        "Select the object measurement to plot on the X-axis"
    )
    y_object_setting = SettingNameFamily("Select the object to display on the Y-axis")
    y_measurement_setting = SettingNameFamily(
        "Select the object measurement to plot on the Y-axis"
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
            x_object_setting,
            "x_object_name",
            normalized_symbol_name,
        ),
        x_measurement_binding,
        SettingToKeywordBinding(
            y_object_setting,
            "y_object_name",
            normalized_symbol_name,
        ),
        y_measurement_binding,
        SettingToKeywordBinding(
            "Select the grid size", "gridsize", parse_cellprofiler_int
        ),
        SettingToKeywordBinding(
            "How should the X-axis be scaled?",
            "x_scale",
            cellprofiler_enum_setting_parser(DensityPlotScaleType),
        ),
        SettingToKeywordBinding(
            "How should the Y-axis be scaled?",
            "y_scale",
            cellprofiler_enum_setting_parser(DensityPlotScaleType),
        ),
        SettingToKeywordBinding(
            "How should the colorbar be scaled?",
            "colorbar_scale",
            cellprofiler_enum_setting_parser(DensityPlotScaleType),
        ),
        SettingToKeywordBinding("Select the color map", "colormap"),
        SettingToKeywordBinding(
            "Enter a title for the plot, if desired",
            "title",
        ),
    )
