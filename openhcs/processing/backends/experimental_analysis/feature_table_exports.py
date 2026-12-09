from __future__ import annotations

import pandas as pd

from openhcs.processing.backends.experimental_analysis.plate_averaging import create_table_for_feature
from openhcs.processing.backends.experimental_analysis.result_formats import PLATE_96_ROW_LABELS

_LITERAL_ROSTER_0CCC21: tuple[str, ...] = ('[', ']', ':', '*', '?', '/', '\\')


def create_table_for_feature_per_well(feature, experiment_dict_values):
    """Create feature table with individual wells as columns."""
    conditions = list(experiment_dict_values.keys())
    replicates = list(list(experiment_dict_values.values())[0].keys())

    col_names = []
    values = []

    for condition in conditions:
        for replicate in replicates:
            # Get the value from any available dose for this condition-replicate
            for dose in experiment_dict_values[condition][replicate].keys():
                feature_data = experiment_dict_values[condition][replicate][dose][
                    feature
                ]
                if isinstance(feature_data, dict):  # Per-well mode
                    for well_id, value in feature_data.items():
                        col_names.append(f"{condition}_{replicate}_{well_id}")
                        values.append(value)
                else:  # Regular averaged mode (fallback)
                    col_names.append(f"{condition}_{replicate}")
                    values.append(feature_data)
                break  # Use first available dose

    return pd.DataFrame([values], columns=col_names)


def create_table_for_feature_per_well_mode(feature, experiment_dict_values):
    """
    Create feature table for per-well mode with:
    - Rows: Doses
    - Columns: Hierarchical (Condition > Replicate/Well)
    """
    conditions = sorted(experiment_dict_values.keys())

    # Collect all doses across all conditions and replicates
    all_doses = set()
    for condition in conditions:
        for replicate in experiment_dict_values[condition].keys():
            all_doses.update(experiment_dict_values[condition][replicate].keys())
    doses = sorted(all_doses)

    # Build hierarchical column structure: (condition, replicate_well)
    col_tuples = []
    data_matrix = []

    for dose in doses:
        row_data = []
        for condition in conditions:
            for replicate in sorted(experiment_dict_values[condition].keys()):
                if dose in experiment_dict_values[condition][replicate]:
                    feature_data = experiment_dict_values[condition][replicate][dose][
                        feature
                    ]
                    if isinstance(feature_data, dict):
                        # Per-well mode: add each well as a separate column
                        for well_id in sorted(feature_data.keys()):
                            if dose == doses[0]:  # Only add column headers once
                                col_tuples.append((condition, f"{replicate}_{well_id}"))
                            row_data.append(feature_data[well_id])
                    else:
                        # Averaged mode fallback
                        if dose == doses[0]:
                            col_tuples.append((condition, replicate))
                        row_data.append(feature_data)
                else:
                    # Dose not available for this condition/replicate
                    if dose == doses[0]:
                        col_tuples.append((condition, replicate))
                    row_data.append(None)
        data_matrix.append(row_data)

    # Create DataFrame with hierarchical columns
    if col_tuples:
        multi_index = pd.MultiIndex.from_tuples(col_tuples)
        df = pd.DataFrame(data_matrix, columns=multi_index, index=doses)
    else:
        df = pd.DataFrame()

    return df


def create_all_feature_tables(
    experiment_dict_values, features, per_well_datapoints=False
):
    """Create feature tables. Both modes now use the same function since data is in dict format."""
    feature_tables = {feature: None for feature in features}
    for feature in features:
        if per_well_datapoints:
            feature_tables[feature] = create_table_for_feature_per_well_mode(
                feature, experiment_dict_values
            )
        else:
            feature_tables[feature] = create_table_for_feature(
                feature, experiment_dict_values
            )
    return feature_tables


def filter_feature_tables_by_plot_config(feature_tables, config_file):
    """
    Filter feature tables to only include metrics listed in plot_config sheet.

    Args:
        feature_tables: Dict of feature name -> DataFrame
        config_file: Path to config.xlsx with plot_config sheet

    Returns:
        Filtered dict with only metrics from plot_config
    """
    try:
        # Read plot_config sheet
        plot_config_df = pd.read_excel(
            config_file, sheet_name="plot_config", header=None
        )

        # Get metric names from first column (skip header if present)
        metrics_to_plot = set()
        for value in plot_config_df[0].dropna():
            # Skip header row if it says "Metric" or similar
            if isinstance(value, str) and value.lower() not in [
                "metric",
                "metrics",
                "name",
            ]:
                metrics_to_plot.add(value)

        if not metrics_to_plot:
            # No plot_config or empty, return all features
            return feature_tables

        # Filter feature tables
        filtered_tables = {
            k: v for k, v in feature_tables.items() if k in metrics_to_plot
        }

        print(
            f"Filtered to {len(filtered_tables)} metrics from plot_config (out of {len(feature_tables)} total)"
        )
        return filtered_tables

    except (OSError, LookupError, RuntimeError, TypeError, ValueError) as e:
        # If plot_config doesn't exist or error reading it, return all features
        print(f"Could not read plot_config sheet: {e}")
        print("Including all metrics in compiled results")
        return feature_tables


def feature_tables_to_excel(feature_tables, outpath):
    def remove_inval_chars(name):
        inval_chars = list(_LITERAL_ROSTER_0CCC21)
        for char in inval_chars:
            name = name.replace(char, "")
        # Modern Excel supports up to 255 characters for sheet names
        return name[:255]

    with pd.ExcelWriter(outpath, engine="openpyxl") as writer:
        for feature in feature_tables.keys():
            table = feature_tables[feature]
            if table is not None:
                # Write with merge_cells=False to avoid Excel merge conflicts
                table.to_excel(
                    writer, sheet_name=remove_inval_chars(feature), merge_cells=False
                )


def write_values_heat_map(plates_dict, features, outpath):
    """Write one conditionally formatted 8x12 plate grid per feature and plate."""
    with pd.ExcelWriter(outpath, engine="xlsxwriter") as writer:
        workbook = writer.book
        for feature in features:
            sheet_name = remove_inval_chars(str(feature)[:31])
            worksheet = workbook.add_worksheet(sheet_name)
            writer.sheets[sheet_name] = worksheet
            start_row = 0
            for plate, wells in plates_dict.items():
                worksheet.write(start_row, 0, str(plate))
                plate_values = []
                for row_name in PLATE_96_ROW_LABELS:
                    row_values = []
                    for column in range(1, 13):
                        value = wells.get(f"{row_name}{column:02d}", {}).get(feature)
                        try:
                            value = float(value) if value is not None else None
                        except (TypeError, ValueError):
                            pass
                        row_values.append(value)
                    plate_values.append(row_values)
                pd.DataFrame(plate_values).to_excel(
                    writer,
                    sheet_name=sheet_name,
                    startrow=start_row + 1,
                    header=False,
                    index=False,
                )
                worksheet.conditional_format(
                    start_row + 1,
                    0,
                    start_row + 8,
                    11,
                    {"type": "3_color_scale"},
                )
                start_row += 10


def remove_inval_chars(name):
    inval_chars = list(_LITERAL_ROSTER_0CCC21)
    for char in inval_chars:
        name = name.replace(char, "")
    return name
