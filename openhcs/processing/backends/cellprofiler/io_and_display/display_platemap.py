from __future__ import annotations

from typing import Dict, List

import numpy as np
from arraypipe.array_callable.processing_contracts import Pure2DContract
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.memory.decorators import numpy
from arraypipe.payload.runtime_tabular_values import ColumnarRows
from arraypipe.callable.function_contracts import runtime_bound_parameters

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
from openhcs.processing.backends.cellprofiler.io_and_display.display_modules import DisplayMeasurementInputPolicy
from openhcs.processing.backends.cellprofiler.io_and_display.display_renderers import (
    AggregationMethod,
    ObjectOrImage,
    PlatemapData,
    PlatemapSummary,
    PlateType,
    WellFormat,
    _aggregate_values,
    _measurement_values_by_slice,
    _parse_well_name,
    _single_slice_value,
)


@numpy(contract=Pure2DContract)
@runtime_bound_parameters(MeasurementTablesRuntimeParameter)
def display_platemap(
    image: np.ndarray,
    objects_or_image: ObjectOrImage = ObjectOrImage.OBJECTS,
    object_name: str | None = None,
    measurement_feature: str | None = None,
    plate_metadata_feature: str = "Metadata_Plate",
    plate_type: PlateType = PlateType.PLATE_96,
    well_format: WellFormat = WellFormat.NAME,
    well_metadata_feature: str = "Metadata_Well",
    well_row_metadata_feature: str = "Metadata_WellRow",
    well_column_metadata_feature: str = "Metadata_WellCol",
    agg_method: AggregationMethod = AggregationMethod.AVG,
    title: str = "",
    *,
    measurement_tables: tuple[MeasurementTable, ...] = (),
) -> tuple[np.ndarray, ColumnarRows]:
    """
    Aggregate measurements by well for plate map visualization.

    This function aggregates per-image or per-object measurements into
    per-well values suitable for plate map display. The actual visualization
    is handled by the OpenHCS frontend.

    Args:
        image: Input image array (D, H, W) - passed through unchanged
        objects_or_image: Whether measurements are from objects or images
        object_name: Name of object type being measured
        measurement_feature: Name of the measurement being displayed
        plate_type: Format of multiwell plate (96 or 384)
        well_format: How well location is specified (name or row/column)
        agg_method: How to aggregate multiple values per well
        title: Optional title for the plot

    Returns:
        Tuple of (image, one nominal platemap measurement table)"""
    del title
    measurement_values_by_slice = _measurement_values_by_slice(
        measurement_tables,
        feature_name=measurement_feature,
        object_name=(
            object_name if objects_or_image is ObjectOrImage.OBJECTS else None
        ),
    )
    plate_metadata_by_slice = _measurement_values_by_slice(
        measurement_tables,
        feature_name=plate_metadata_feature,
        object_name=None,
    )
    platemap_entries: list[PlatemapData] = []
    platemap_summaries: list[PlatemapSummary] = []

    # Construct well identifiers
    if well_format is WellFormat.NAME:
        well_metadata_by_slice = _measurement_values_by_slice(
            measurement_tables,
            feature_name=well_metadata_feature,
            object_name=None,
        )
    else:
        well_rows_by_slice = _measurement_values_by_slice(
            measurement_tables,
            feature_name=well_row_metadata_feature,
            object_name=None,
        )
        well_columns_by_slice = _measurement_values_by_slice(
            measurement_tables,
            feature_name=well_column_metadata_feature,
            object_name=None,
        )
        if well_rows_by_slice.keys() != well_columns_by_slice.keys():
            raise ValueError(
                "DisplayPlatemap well-row and well-column metadata must declare "
                "the same slice domain."
            )
        well_metadata_by_slice = {
            slice_index: (
                f"{_single_slice_value(well_rows_by_slice, slice_index, well_row_metadata_feature)}"
                f"{_single_slice_value(well_columns_by_slice, slice_index, well_column_metadata_feature)}",
            )
            for slice_index in well_rows_by_slice
        }

    slice_domain = measurement_values_by_slice.keys()
    if (
        slice_domain != plate_metadata_by_slice.keys()
        or slice_domain != well_metadata_by_slice.keys()
    ):
        raise ValueError(
            "DisplayPlatemap measurement, plate, and well features must declare "
            "the same slice domain."
        )

    # Build dictionary mapping plate -> well -> list of values
    pm_dict: Dict[str, Dict[str, List[float]]] = {}

    for slice_index in sorted(slice_domain):
        plate = str(
            _single_slice_value(
                plate_metadata_by_slice,
                slice_index,
                plate_metadata_feature,
            )
        )
        well = str(
            _single_slice_value(
                well_metadata_by_slice,
                slice_index,
                well_metadata_feature,
            )
        )
        values = tuple(
            float(value) for value in measurement_values_by_slice[slice_index]
        )

        if plate not in pm_dict:
            pm_dict[plate] = {}

        if well not in pm_dict[plate]:
            pm_dict[plate][well] = []

        pm_dict[plate][well].extend(values)

    # Aggregate values and create output entries
    for plate, well_dict in pm_dict.items():
        all_aggregated = []

        for well, values in well_dict.items():
            values_arr = np.array(values)
            aggregated = _aggregate_values(values_arr, agg_method)
            all_aggregated.append(aggregated)

            row, col = _parse_well_name(well)

            platemap_entries.append(
                PlatemapData(
                    plate=plate,
                    well_name=well,
                    row=row,
                    column=col,
                    value=aggregated,
                    measurement_name=measurement_feature,
                    aggregation_method=agg_method.value,
                    object_name=(
                        object_name
                        if objects_or_image == ObjectOrImage.OBJECTS
                        else "Image"
                    ),
                )
            )

        # Create summary for this plate
        if all_aggregated:
            valid_values = [v for v in all_aggregated if not np.isnan(v)]
            if valid_values:
                platemap_summaries.append(
                    PlatemapSummary(
                        plate=plate,
                        measurement_name=measurement_feature,
                        aggregation_method=agg_method.value,
                        min_value=float(np.min(valid_values)),
                        max_value=float(np.max(valid_values)),
                        mean_value=float(np.mean(valid_values)),
                        well_count=len(valid_values),
                    )
                )

    return image, ConcatenatedColumnarRows(
        (
            DataclassMeasurementColumnarRows(
                tuple(platemap_entries),
                row_type=PlatemapData,
            ),
            DataclassMeasurementColumnarRows(
                tuple(platemap_summaries),
                row_type=PlatemapSummary,
            ),
        )
    )


class DisplayPlatemapModule(DisplayMeasurementInputPolicy):
    module_name = "DisplayPlatemap"
    function_name = "display_platemap"
    measurement_setting = SettingNameFamily("Select the measurement to plot")
    plate_metadata_setting = SettingNameFamily("Select your plate metadata")
    well_metadata_setting = SettingNameFamily("Select your well metadata")
    well_row_metadata_setting = SettingNameFamily("Select your well row metadata")
    well_column_metadata_setting = SettingNameFamily("Select your well column metadata")
    measurement_binding = MeasurementFeatureSettingBinding(
        measurement_setting,
        "measurement_feature",
    )
    plate_metadata_binding = MeasurementFeatureSettingBinding(
        plate_metadata_setting,
        "plate_metadata_feature",
    )
    well_metadata_binding = MeasurementFeatureSettingBinding(
        well_metadata_setting,
        "well_metadata_feature",
    )
    well_row_metadata_binding = MeasurementFeatureSettingBinding(
        well_row_metadata_setting,
        "well_row_metadata_feature",
    )
    well_column_metadata_binding = MeasurementFeatureSettingBinding(
        well_column_metadata_setting,
        "well_column_metadata_feature",
    )
    setting_bindings = (
        SettingToKeywordBinding(
            "Display object or image measurements?",
            "objects_or_image",
            cellprofiler_enum_setting_parser(ObjectOrImage),
        ),
        SettingToKeywordBinding(
            "Select the object whose measurements will be displayed",
            "object_name",
            normalized_symbol_name,
        ),
        measurement_binding,
        plate_metadata_binding,
        SettingToKeywordBinding(
            "Multiwell plate format",
            "plate_type",
            cellprofiler_enum_setting_parser(PlateType),
        ),
        well_metadata_binding,
        well_row_metadata_binding,
        well_column_metadata_binding,
        SettingToKeywordBinding(
            "How should the values be aggregated?",
            "agg_method",
            cellprofiler_enum_setting_parser(AggregationMethod),
        ),
        SettingToKeywordBinding(
            "Enter a title for the plot, if desired",
            "title",
        ),
        SettingToKeywordBinding(
            "Well metadata format",
            "well_format",
            cellprofiler_enum_setting_parser(WellFormat),
        ),
    )
