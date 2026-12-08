"""
Experimental analysis for CX5 and MetaXpress microscopy data.

This module provides comprehensive analysis capabilities for high-content screening data
from ThermoFisher CX5 and MetaXpress systems. It handles experimental design configuration,
data parsing, replicate averaging, normalization, and result export.

Supports:
- CX5 format (ThermoFisher)
- MetaXpress format (Molecular Devices)
- Complex experimental designs with multiple conditions, doses, and replicates
- Control-based normalization
- Excel-based configuration and output
"""

from __future__ import annotations

import copy
import string
from statistics import fmean, pstdev
import numpy as np
import pandas as pd
from dataclasses import dataclass
from typing import Optional

from openhcs.domains.microscopy.config import NormalizationMethod
from openhcs.processing.backends.experimental_analysis.layout_rows import (
    ExperimentalLayoutRowRole,
)
from openhcs.processing.backends.experimental_analysis.plate_averaging import (
    add_well_to_well_dict,
    average_wells,
    create_table_for_feature,
    create_well_dict,
    get_features,
    location_to_value,
    location_values,
    plate_well_ids,
    result_format_strategy,
)
from openhcs.processing.backends.experimental_analysis.plate_layout_parser import PlateLayoutBuilder

_LITERAL_ROSTER_0CCC21: tuple[str, ...] = ('[', ']', ':', '*', '?', '/', '\\')


def read_results(results_path: str, scope: Optional[str] = None) -> pd.DataFrame:
    """Read results through the strategy owned by the workbook scope."""
    return result_format_strategy(scope).read_results(results_path)


def is_well_specific_replicate_row(row_name):
    return ExperimentalLayoutRowRole(row_name).is_well_specific_replicate


def read_plate_layout(config_path, sheet_name: str = "drug_curve_map"):
    xls = pd.ExcelFile(config_path)
    df = pd.read_excel(xls, sheet_name, index_col=0, header=None)
    return PlateLayoutBuilder().parse(df.dropna(how="all"))


def create_plates_dict(raw_df, scope=None):
    return result_format_strategy(scope).create_plates_dict(raw_df)


def fill_plates_dict(raw_df, plates_dict, scope=None):
    features = get_features(raw_df, scope=scope)
    return result_format_strategy(scope).fill_plates_dict(
        raw_df,
        plates_dict,
        list(features),
    )


def load_plate_groups(config_path, sheet_name: str = "plate_groups"):
    xls = pd.ExcelFile(config_path)
    df = pd.read_excel(xls, sheet_name, index_col=0, header=None)
    replicates = df.index.tolist()[1:]
    groups = [str(group) for group in df.columns.tolist()]
    plate_groups = {
        replicate: {group: None for group in groups} for replicate in replicates
    }
    for group in groups:
        for replicate in replicates:
            # well_replicates = df.filter(like=group).loc[replicate].tolist()[0]
            plate_groups[replicate][group] = df.loc[replicate][int(group)]
    return plate_groups


def normalize_plate(plate, reference_wells, raw_df, ctrl_avg_name):
    features = get_features(raw_df)
    normalized_plate = create_well_dict(raw_df)
    normalized_plate = add_well_to_well_dict([ctrl_avg_name], normalized_plate, raw_df)
    for feature in features:
        control_values = [plate[well][feature] for well in reference_wells]
        control_avg = np.mean(np.array(control_values))
        normalized_plate[ctrl_avg_name][feature] = control_avg
        for well in normalized_plate.keys():
            if well not in ctrl_avg_name:
                try:
                    normalized_plate[well][feature] = plate[well][feature] / control_avg
                except (KeyError, TypeError, ZeroDivisionError):
                    normalized_plate[well][feature] = plate[well][feature]
    return normalized_plate


def normalize_all_plates(plates_dict, reference_wells, raw_df, ctrl_avg_name):
    normalized_plates = {replicate: {} for replicate in plates_dict.keys()}
    for replicate, condition_plates in plates_dict.items():
        for condition, plate in condition_plates.items():
            normalized_plates[replicate][condition] = normalize_plate(
                plate, reference_wells, raw_df, ctrl_avg_name
            )
    return normalized_plates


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


def create_duplicate_wells():
    return plate_well_ids(row_indices=range(0, 8, 2))


def make_experiment_dict_locations(plate_groups, plate_layout, conditions):
    experiment_dict = {condition: {} for condition in conditions}
    # experiment_dict={replicate:{} for replicate in plate_layout.keys()}
    for replicate, conditions in plate_layout.items():
        for condition, doses in conditions.items():
            experiment_dict[condition][replicate] = {
                dose: locations for dose, locations in doses.items()
            }
    return experiment_dict


def make_experiment_dict_values(
    plates, experiment_dict_locations, features, plate_groups, per_well_datapoints=False
):
    if per_well_datapoints:
        # In per-well mode, restructure data so each well becomes a separate "replicate"
        experiment_dict_values = {}

        for condition, replicates in experiment_dict_locations.items():
            experiment_dict_values[condition] = {}
            well_counter = 1  # Counter for creating unique replicate names

            for replicate, doses in replicates.items():
                for dose, locations in doses.items():
                    # Each well becomes a separate "replicate"
                    for location in locations:
                        well, plate_group = location
                        plate_name = str(plate_groups[replicate][str(plate_group)])

                        # Create unique replicate name for this well
                        well_replicate_name = f"N{well_counter}"
                        well_counter += 1

                        # Get individual well values
                        feature_value_dict = {}
                        for feature in features:
                            value = plates[plate_name][well][feature]
                            try:
                                well_value = float(value) if value is not None else 0.0
                            except (ValueError, TypeError):
                                well_value = 0.0
                            # Store as single-well dictionary to maintain format consistency
                            well_id = f"{well}_P{plate_group}"
                            feature_value_dict[feature] = {well_id: well_value}

                        # Store this well as its own replicate
                        experiment_dict_values[condition][well_replicate_name] = {
                            dose: feature_value_dict
                        }
    else:
        # Original averaging mode
        experiment_dict_values = copy.deepcopy(experiment_dict_locations)
        for condition, replicates in experiment_dict_locations.items():
            for replicate, doses in replicates.items():
                for dose, locations in doses.items():
                    feature_value_dict = {
                        feature: average_wells(
                            locations,
                            replicate,
                            feature,
                            plates,
                            plate_groups,
                        )
                        for feature in features
                    }
                    experiment_dict_values[condition][replicate][
                        dose
                    ] = feature_value_dict

    return experiment_dict_values


def individual_wells(locations, replicate, feature, plates, plate_groups):
    """Return dict of individual well values instead of averaging.

    Gracefully handles missing wells - only includes wells that exist in the data.
    """
    well_values = {}
    for location in locations:
        value = location_to_value(location, replicate, feature, plates, plate_groups)
        if value is not None:  # Skip missing wells
            well, plate_group = location
            # Create unique well identifier including plate group
            well_id = f"{well}_P{plate_group}"
            well_values[well_id] = value
    return well_values


@dataclass(frozen=True, slots=True)
class ControlNormalizationReference:
    """Replicate-local control distribution for one measurement feature."""

    mean: float
    std: float

    @classmethod
    def from_values(cls, values) -> ControlNormalizationReference | None:
        numeric_values = tuple(float(value) for value in values if value is not None)
        if not numeric_values:
            return None
        return cls(mean=fmean(numeric_values), std=pstdev(numeric_values))

    def normalize(self, value, method: NormalizationMethod):
        if value is None:
            return None
        return method.normalize(
            float(value),
            control_mean=self.mean,
            control_std=self.std,
        )


def _normalize_feature_value(value, reference, method: NormalizationMethod):
    if reference is None:
        return None if not isinstance(value, dict) else {key: None for key in value}
    if isinstance(value, dict):
        return {key: reference.normalize(item, method) for key, item in value.items()}
    return reference.normalize(value, method)


def normalize_experiment(
    experiment_dict_values,
    ctrl_positions,
    features,
    plates,
    plate_groups,
    method: NormalizationMethod = NormalizationMethod.FOLD_CHANGE,
):
    """Normalize every feature to its replicate-local declared control wells."""
    normalized = copy.deepcopy(experiment_dict_values)
    references = {
        feature: {
            replicate: ControlNormalizationReference.from_values(
                location_values(
                    control_wells,
                    replicate,
                    feature,
                    plates,
                    plate_groups,
                )
            )
            for replicate, control_wells in ctrl_positions.items()
        }
        for feature in features
    }

    for condition, replicates in experiment_dict_values.items():
        for replicate, doses in replicates.items():
            for dose, feature_values in doses.items():
                for feature in features:
                    normalized[condition][replicate][dose][feature] = (
                        _normalize_feature_value(
                            feature_values[feature],
                            references.get(feature, {}).get(replicate),
                            method,
                        )
                    )
    return normalized


def project_plates_without_excluded_positions(
    plates_dict,
    excluded_positions,
    plate_groups,
):
    """Return a plate projection with replicate-scoped exclusions removed."""
    projected_plates = copy.deepcopy(plates_dict)
    if not excluded_positions:
        return projected_plates

    for replicate, excluded_locations in excluded_positions.items():
        replicate_plate_groups = plate_groups.get(replicate, {})
        for well, plate_group in excluded_locations:
            plate_identifier = replicate_plate_groups.get(str(plate_group))
            if plate_identifier is None or pd.isna(plate_identifier):
                continue
            if isinstance(plate_identifier, (int, float)):
                plate_identifier = str(int(plate_identifier))
            else:
                plate_identifier = str(plate_identifier)
            projected_plates.get(plate_identifier, {}).pop(well, None)
    return projected_plates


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
                for row_name in string.ascii_uppercase[:8]:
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


def create_reference_wells():
    rows = [string.ascii_uppercase[i] for i in range(8)]
    cols = [i + 1 for i in range(6, 12)]
    wells = []
    for row in rows:
        for col in cols:
            wells.append((str(row) + str(col).zfill(2), 2))
    return wells


def remove_inval_chars(name):
    inval_chars = list(_LITERAL_ROSTER_0CCC21)
    for char in inval_chars:
        name = name.replace(char, "")
    return name
