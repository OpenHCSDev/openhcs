from __future__ import annotations

import string

import pandas as pd

from openhcs.processing.backends.experimental_analysis.result_formats import ExperimentalResultFormatStrategy


def result_format_strategy(scope: object) -> type[ExperimentalResultFormatStrategy]:
    """Resolve one declared workbook scope through the nominal strategy root."""
    return ExperimentalResultFormatStrategy.for_scope(scope)


def get_features(raw_df, scope=None):
    """Return features through the strategy owned by the workbook scope."""
    return result_format_strategy(scope)(raw_df).features()


def plate_well_ids(row_indices=range(8), columns=range(1, 13)) -> list[str]:
    return [
        f"{string.ascii_uppercase[row_index]}{column:02d}"
        for row_index in row_indices
        for column in columns
    ]


def create_well_dict(raw_df, wells=None, scope=None):
    if wells is None:
        wells = plate_well_ids()
    features = get_features(raw_df, scope=scope)
    return {well: {feature: None for feature in features} for well in wells}


def add_well_to_well_dict(wells, well_dict, raw_df):
    features = get_features(raw_df).columns
    for well in wells:
        well_dict[well] = {feature: None for feature in features}
    return well_dict


def average_plates_all_replicates(plate_groups, plates_dict, raw_df):
    averaged_plates_dict = {replicate: None for replicate in plate_groups.keys()}
    for replicate in plate_groups.keys():
        one_replicate = average_plates_one_replicate(
            plate_groups[replicate], plates_dict, raw_df
        )
        averaged_plates_dict[replicate] = one_replicate
    return averaged_plates_dict


def average_plates_duplicate_rows(
    plate_groups, plates_dict, raw_df, wells_to_average=None, scope=None
):
    features = get_features(raw_df, scope=scope)
    averaged_plates_dict = {}
    for plate_name, plate in plates_dict.items():
        average_plate = create_well_dict(raw_df, scope=scope, wells=wells_to_average)
        for well in wells_to_average:
            average_plate = average_rows(plate, average_plate, well, features)
        averaged_plates_dict[plate_name] = average_plate
    return plates_dict


def average_rows(plate_dict, average_plate, well, features, num_rows_average=2):
    original_well = well
    wells_to_average = []
    wells_to_average.append(well)
    for i in range(num_rows_average - 1):
        well_next_row = get_well_next_row(well)
        wells_to_average.append(well_next_row)
        well_next_row = well
    for feature in features:
        average_value = 0
        for well in wells_to_average:
            average_value += plate_dict[well][feature]
        average_value = average_value / num_rows_average
        average_plate[original_well][feature] = average_value
    return average_plate


def get_well_next_row(well):
    return chr(ord(well[0]) + 1) + well[1:]


def average_plates(plates, raw_df, scope=None):
    average_plate = create_well_dict(raw_df, scope=scope)
    features = get_features(raw_df)
    for well in average_plate.keys():
        for feature in features:
            average_value = 0
            for plate in plates:
                average_value += plate[well][feature]
            average_value = average_value / len(plates)
            average_plate[well][feature] = average_value
    return average_plate


def average_plates_one_replicate(averaged_plates_names_dict, plates_dict, raw_df):
    averaged_plates_dict = {
        plate_average_name: None
        for plate_average_name in averaged_plates_names_dict.keys()
    }
    for plate_average_name in averaged_plates_dict.keys():
        plates_to_average = averaged_plates_names_dict[plate_average_name]
        plates_to_average = [
            plates_dict[plate_name] for plate_name in plates_to_average
        ]
        averaged_plates_dict[plate_average_name] = average_plates(
            plates_to_average, raw_df
        )
    return averaged_plates_dict


def create_table_for_feature(feature, experiment_dict_values):
    conditions = list(experiment_dict_values.keys())

    # Create hierarchical column structure: (condition, replicate)
    col_tuples = []
    values = []

    for condition in conditions:
        # Get replicates for this specific condition (they may differ in per-well mode)
        condition_replicates = list(experiment_dict_values[condition].keys())

        for replicate in condition_replicates:
            # Get the value from any available dose for this condition-replicate
            for dose in experiment_dict_values[condition][replicate].keys():
                try:
                    feature_data = experiment_dict_values[condition][replicate][dose][
                        feature
                    ]
                    if isinstance(feature_data, dict):
                        # Handle both averaged and per-well dictionary formats
                        if "averaged" in feature_data:
                            # Averaged mode - single value
                            col_tuples.append((condition, replicate))
                            values.append(feature_data["averaged"])
                        else:
                            # Per-well mode - multiple values (each well becomes a separate column)
                            for well_id, value in feature_data.items():
                                col_tuples.append((condition, replicate))
                                values.append(value)
                    else:
                        # Fallback for old format (shouldn't happen now)
                        col_tuples.append((condition, replicate))
                        values.append(feature_data)
                    break  # Use the first available dose
                except (KeyError, TypeError):
                    continue

    # Create DataFrame in GraphPad Prism format: N as y-axis (rows), conditions as x-axis (columns)
    # Group values by condition
    condition_data = {}
    for i, (condition, replicate) in enumerate(col_tuples):
        if condition not in condition_data:
            condition_data[condition] = []
        condition_data[condition].append(values[i])

    # Create DataFrame with conditions as columns and N as rows
    # Handle case where all conditions are empty (no data available)
    if not condition_data or all(len(vals) == 0 for vals in condition_data.values()):
        # Return empty DataFrame with condition columns
        return pd.DataFrame(
            columns=sorted(condition_data.keys()) if condition_data else []
        )

    max_n = max(len(vals) for vals in condition_data.values())
    data_matrix = []
    for n in range(max_n):
        row = []
        for condition in sorted(condition_data.keys()):
            if n < len(condition_data[condition]):
                row.append(condition_data[condition][n])
            else:
                row.append(None)  # Fill missing values with None
        data_matrix.append(row)

    feature_table = pd.DataFrame(
        data_matrix,
        columns=sorted(condition_data.keys()),
        index=[f"N{i + 1}" for i in range(max_n)],
    )

    return feature_table


def average_wells(locations, replicate, feature, plates, plate_groups):
    """Return dict with averaged value to match per-well format.

    Gracefully handles missing wells - only averages wells that exist in the data.
    Returns None if no valid wells are found.
    """
    values = location_values(locations, replicate, feature, plates, plate_groups)
    if not values:
        return {"averaged": None}  # No valid wells found

    averaged_value = sum(values) / float(len(values))
    # Return as dictionary to match per-well format
    return {"averaged": averaged_value}


def location_values(locations, replicate, feature, plates, plate_groups):
    values = []
    for location in locations:
        value = location_to_value(location, replicate, feature, plates, plate_groups)
        if value is not None:
            values.append(value)
    return values


def location_to_value(location, replicate, feature, plates, plate_groups):
    well, plate_group = location
    plate_name = str(
        plate_groups[replicate][str(plate_group)]
    )  # Ensure string conversion

    # Check if plate exists
    if plate_name not in plates or plate_name == "nan":
        return None  # Plate doesn't exist

    # Check if well exists in plate
    if well not in plates[plate_name]:
        return None  # Well doesn't exist in this plate

    value = plates[plate_name][well][feature]
    # Convert to float for numerical operations
    try:
        return float(value)
    except (ValueError, TypeError):
        return None  # Non-numeric or missing values
