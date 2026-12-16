"""Declaration-configured standalone experimental analysis."""
from __future__ import annotations

from pathlib import Path
from typing import Dict, List, Any, Optional, Tuple

from openhcs.domains.microscopy.config import ExperimentalAnalysisConfig
import pandas as pd
from openhcs.processing.backends.experimental_analysis.result_formats import PLATE_96_ROW_LABELS
from openhcs.processing.backends.experimental_analysis.result_formats import (
    ExperimentalResultFormatStrategy,
)

import copy
from statistics import fmean, pstdev
from openhcs.domains.microscopy.config import NormalizationMethod


from dataclasses import dataclass
from arraypipe.util.process_environment import BOOL_TRUE_STRINGS

_REPLICATE_COUNT_LABELS = frozenset({"n", "ns", "replicate", "replicates"})

_WELL_ALL_REPLICATES_LABELS = frozenset({"well", "wells"})

def _normalize_layout_row_label(row_name: object) -> str:
    return str(row_name).lower().replace("_", "").replace(" ", "")

def _specific_replicate_index(normalized: str) -> int | None:
    for prefix in ("wells", "well"):
        if not normalized.startswith(prefix):
            continue
        suffix = normalized[len(prefix) :]
        if suffix.isdigit():
            return int(suffix)
    return None

_PER_WELL_TRUE_STRINGS = BOOL_TRUE_STRINGS | {"enabled"}

_PER_WELL_DATAPOINT_LABELS = (
    "per well datapoints",
    "per well datapoint",
    "individual wells",
    "individual well",
)

def _excluded_wells_for_replicate(excluded_positions, replicate) -> frozenset[str]:
    if not excluded_positions or replicate not in excluded_positions:
        return frozenset()
    return frozenset(
        str(well).upper() for well, _plate_group in excluded_positions[replicate]
    )

def _row_marker_matches(row_content: str, row_name: str, *labels: str) -> bool:
    return any(
        sanitize_compare(row_content, label) or sanitize_compare(row_name, label)
        for label in labels
    )

def is_well_key(key) -> bool:
    return (
        isinstance(key, str)
        and len(key) == 3
        and key[0].isalpha()
        and key[1:].isdigit()
    )

def is_well_tuple(item) -> bool:
    return isinstance(item, tuple) and len(item) >= 1

def sanitize_compare(string1, string2):
    string1 = str(string1).lower()
    string2 = str(string2).lower()
    string1 = string1.replace("_", "")
    string1 = string1.replace(" ", "")
    string2 = string2.replace("_", "")
    string2 = string2.replace(" ", "")
    if len(string1) > 0 and not string1[-1] == "s":
        string1 += "s"
    if len(string2) > 0 and not string2[-1] == "s":
        string2 += "s"
    return string1 == string2

@dataclass(slots=True)
class PlateLayoutRoleState:
    wells: object = None
    wells_aligned: object = None
    groups: object = None
    positions_replicates: object = None
    positions: object = None

    @property
    def has_wells(self) -> bool:
        """Whether this role currently has accumulated well rows."""
        return self.wells is not None

    @property
    def has_aligned_exclusion_columns(self) -> bool:
        """Whether wells, groups, and replicates are all populated for exclusion."""
        return (
            self.wells_aligned is not None
            and self.groups is not None
            and self.positions_replicates is not None
        )

    def append_wells(self, values) -> None:
        if self.wells is None:
            self.wells = []
        self.wells += values

    def append_groups(self, values) -> None:
        if self.groups is None:
            self.groups = []
        self.groups += values

    def align_current_wells(self, values) -> None:
        if self.positions_replicates is None:
            self.positions_replicates = []
        if self.wells_aligned is None:
            self.wells_aligned = []
        self.positions_replicates += values
        self.wells_aligned += self.wells
        self.wells = None

    def finalize_control_positions(self, replicate_count: int) -> None:
        if self.wells is not None and self.wells_aligned is None:
            self.wells_aligned = self.wells
        self.wells = None
        if self.wells_aligned is None:
            self.positions = None
            return
        self.positions = {f"N{i + 1}": [] for i in range(replicate_count)}
        if self.positions_replicates is not None:
            for index in range(len(self.wells_aligned)):
                replicate = f"N{self.positions_replicates[index]}"
                self.positions[replicate].append(
                    (self.wells_aligned[index], self.groups[index])
                )
            return
        for replicate in self.positions:
            for index in range(len(self.wells_aligned)):
                self.positions[replicate].append(
                    (self.wells_aligned[index], self.groups[index])
                )

    def finalize_excluded_positions(self, replicate_count: int) -> None:
        if not self.has_aligned_exclusion_columns:
            self.positions = None
            return
        self.positions = {f"N{i + 1}": [] for i in range(replicate_count)}
        filtered_wells = [
            well for well in self.wells_aligned if well != "Exclude Wells"
        ]
        filtered_groups = [group for group in self.groups if group != "Plate Group"]
        filtered_replicates = [
            replicate
            for replicate in self.positions_replicates
            if replicate != "Group N" and isinstance(replicate, (int, float))
        ]
        for well, group, replicate in zip(
            filtered_wells, filtered_groups, filtered_replicates
        ):
            replicate_key = f"N{int(replicate)}"
            if replicate_key in self.positions:
                self.positions[replicate_key].append((well, group))
        self.wells = None

    def read_role_row(
        self,
        row_values: list,
        row_content: str,
        row_name: str,
        *,
        well_labels: tuple[str, ...],
        content_match: bool,
        well_name_match_only: bool = False,
    ) -> bool:
        """Consume a plate-group, well, or replicate-alignment row for this role."""
        is_plate_group = (
            _row_marker_matches(row_content, row_name, "plate group")
            if content_match
            else sanitize_compare(row_name, "plate group")
        )
        if is_plate_group and self.has_wells:
            self.append_groups(row_values)
            return True
        is_well_row = (
            any(sanitize_compare(row_name, label) for label in well_labels)
            if well_name_match_only
            else _row_marker_matches(row_content, row_name, *well_labels)
        )
        if is_well_row and row_values:
            self.append_wells(row_values)
            return True
        is_group_row = (
            _row_marker_matches(row_content, row_name, "group n")
            if content_match
            else sanitize_compare(row_name, "group n")
        )
        if is_group_row and self.has_wells:
            self.align_current_wells(row_values)
            return True
        return False

def parse_plate_layout(df):
    """Parse an experimental plate-layout worksheet into scope, layout, and role maps."""
    layout: dict = {}
    condition = None
    doses = None
    wells = None
    replicate_count: int | None = None
    specific_n: int | None = None
    scope = None
    per_well_datapoints = False
    conditions: list = []
    control = PlateLayoutRoleState()
    excluded = PlateLayoutRoleState()

    for _index, pandas_row in df.iterrows():
        row_content = str(pandas_row.iloc[0]) if pd.notna(pandas_row.iloc[0]) else ""
        row_name = str(pandas_row.name) if pd.notna(pandas_row.name) else ""
        row_values = pandas_row.dropna().tolist()
        normalized_name = _normalize_layout_row_label(row_name)
        name_is_replicate_count = normalized_name in _REPLICATE_COUNT_LABELS
        if (
            _normalize_layout_row_label(row_content) in _REPLICATE_COUNT_LABELS
            or name_is_replicate_count
        ):
            replicate_count = int(
                pandas_row.iloc[0] if name_is_replicate_count else pandas_row.iloc[1]
            )
            for replicate_index in range(replicate_count):
                layout[f"N{replicate_index + 1}"] = {}
            continue
        if _row_marker_matches(row_content, row_name, "scope", "microscope"):
            scope = (
                pandas_row.iloc[0]
                if any(sanitize_compare(row_name, label) for label in ("scope", "microscope"))
                else pandas_row.iloc[1]
            )
        if _row_marker_matches(row_content, row_name, *_PER_WELL_DATAPOINT_LABELS):
            value = (
                pandas_row.iloc[0]
                if any(sanitize_compare(row_name, label) for label in _PER_WELL_DATAPOINT_LABELS)
                else pandas_row.iloc[1]
            )
            per_well_datapoints = str(value).lower().strip() in _PER_WELL_TRUE_STRINGS
        if control.read_role_row(
            row_values,
            row_content,
            row_name,
            well_labels=("control", "control well"),
            content_match=False,
            well_name_match_only=True,
        ) or excluded.read_role_row(
            row_values,
            row_content,
            row_name,
            well_labels=("exclude wells", "excluded wells", "exclude"),
            content_match=True,
        ):
            continue
        if _row_marker_matches(row_content, row_name, "condition"):
            control.finalize_control_positions(replicate_count)
            excluded.finalize_excluded_positions(replicate_count)
            condition = pandas_row.iloc[0]
            for replicate_index in range(replicate_count):
                layout[f"N{replicate_index + 1}"].setdefault(condition, {})
            conditions.append(condition)
        if sanitize_compare(row_name, "dose"):
            doses = row_values
        if normalized_name in _WELL_ALL_REPLICATES_LABELS:
            wells = row_values
            specific_n = None
        specific_replicate = _specific_replicate_index(normalized_name)
        if specific_replicate is not None:
            if replicate_count is None or not 1 <= specific_replicate <= replicate_count:
                raise ValueError(
                    f"well row {row_name!r} selects replicate "
                    f"{specific_replicate} outside 1..{replicate_count}"
                )
            specific_n = specific_replicate
            wells = row_values
        if sanitize_compare(row_name, "plate group"):
            plate_groups = row_values
            if specific_n is not None:
                replicates: tuple[int, ...] | range = (specific_n,)
            elif replicate_count is not None:
                replicates = range(1, replicate_count + 1)
            else:
                raise ValueError("plate layout assignments require replicate count N")
            assignment_columns = (doses, wells, plate_groups)
            if any(values is None for values in assignment_columns):
                raise ValueError(
                    "plate layout assignments require dose, well, and plate group rows"
                )
            cardinalities = tuple(len(values) for values in assignment_columns)
            if len(set(cardinalities)) != 1:
                raise ValueError(
                    "plate layout dose, well, and plate group rows require equal "
                    f"column counts; received {cardinalities}"
                )
            for replicate in replicates:
                condition_values = layout[f"N{replicate}"][condition]
                for dose, well, plate_group in zip(*assignment_columns, strict=True):
                    condition_values.setdefault(dose, []).append((well, plate_group))

    return (
        scope,
        layout,
        conditions,
        control.positions,
        excluded.positions,
        per_well_datapoints,
    )

def apply_excluded_positions_to_experiment_locations(
    experiment_dict_locations,
    excluded_positions,
) -> None:
    """Remove replicate-scoped excluded wells from experiment locations in-place."""
    if not excluded_positions:
        return

    for condition_locations in experiment_dict_locations.values():
        for replicate, dose_locations in condition_locations.items():
            excluded = _excluded_wells_for_replicate(excluded_positions, replicate)
            if not excluded:
                continue
            for dose, locations in dose_locations.items():
                dose_locations[dose] = [
                    location
                    for location in locations
                    if str(location[0]).upper() not in excluded
                ]

def apply_excluded_positions_to_control_positions(
    ctrl_positions,
    excluded_positions,
) -> None:
    """Remove replicate-scoped excluded wells from control positions in-place."""
    if not ctrl_positions or not excluded_positions:
        return

    for replicate, ctrl_wells in ctrl_positions.items():
        excluded = _excluded_wells_for_replicate(excluded_positions, replicate)
        if excluded:
            ctrl_positions[replicate] = [
                well_tuple
                for well_tuple in ctrl_wells
                if str(well_tuple[0]).upper() not in excluded
            ]


def result_format_strategy(scope: object) -> type[ExperimentalResultFormatStrategy]:
    """Resolve one declared workbook scope through the nominal strategy root."""
    return ExperimentalResultFormatStrategy.for_scope(scope)

def get_features(raw_df, scope=None):
    """Return features through the strategy owned by the workbook scope."""
    return result_format_strategy(scope)(raw_df).features()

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


def read_results(results_path: str, scope: Optional[str] = None) -> pd.DataFrame:
    """Read results through the strategy owned by the workbook scope."""
    return result_format_strategy(scope).read_results(results_path)

def read_plate_layout(config_path, sheet_name: str = "drug_curve_map"):
    xls = pd.ExcelFile(config_path)
    df = pd.read_excel(xls, sheet_name, index_col=0, header=None)
    return parse_plate_layout(df.dropna(how="all"))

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

def _control_stats(values) -> tuple[float, float] | None:
    numeric_values = tuple(float(value) for value in values if value is not None)
    if not numeric_values:
        return None
    return (fmean(numeric_values), pstdev(numeric_values))

def _normalize_feature_value(
    value, reference: tuple[float, float] | None, method: NormalizationMethod
):
    if reference is None:
        return None if not isinstance(value, dict) else {key: None for key in value}
    mean, std = reference
    if isinstance(value, dict):
        return {
            key: None if item is None else method.normalize(float(item), control_mean=mean, control_std=std)
            for key, item in value.items()
        }
    if value is None:
        return None
    return method.normalize(float(value), control_mean=mean, control_std=std)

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
            replicate: _control_stats(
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



_LITERAL_ROSTER_0CCC21: tuple[str, ...] = ('[', ']', ':', '*', '?', '/', '\\')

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



class DataProcessingError(RuntimeError):
    """Raised when standalone experimental analysis cannot complete."""


class ExperimentalAnalysisEngine:
    """Coordinate analysis through the result scope's nominal strategy."""

    def __init__(self, config: ExperimentalAnalysisConfig = ExperimentalAnalysisConfig()):
        """Initialize the engine with a configuration (default: the declared defaults)."""
        self.config = config

    def run_analysis(
        self,
        results_path: str,
        config_file: str,
        compiled_results_path: str,
        heatmap_path: Optional[str] = None,
        raw_results_path: Optional[str] = None,
    ) -> Dict[str, Any]:
        """
        Run complete experimental analysis for the workbook-declared format.

        Args:
            results_path: Path to microscope results file
            config_file: Path to experimental configuration Excel file
            compiled_results_path: Output path for compiled results
            heatmap_path: Optional output path for heatmap visualization

        Returns:
            Dictionary containing analysis results and metadata

        Raises:
            DataProcessingError: If data processing fails
        """
        try:
            # Parse the workbook declaration that owns result format.
            experiment_config = self._parse_experiment_config(config_file)
            plate_groups = experiment_config["plate_groups"]
            plate_layout = experiment_config["plate_layout"]
            conditions = experiment_config["conditions"]
            ctrl_positions = experiment_config["ctrl_positions"]
            excluded_positions = experiment_config["excluded_positions"]
            per_well_datapoints = experiment_config["per_well_datapoints"]
            result_format = ExperimentalResultFormatStrategy.for_scope(
                experiment_config["scope"]
            )
            processed_data = result_format.from_results(results_path).process()
            format_name = result_format.scope_name

            # Create the experiment data structure.
            experiment_dict_locations = self._make_experiment_dict_locations(
                plate_groups,
                plate_layout,
                conditions,
            )

            # Apply the workbook's replicate-scoped exclusions before values,
            # controls, or visual projections consume those locations.
            self._apply_exclusions(
                experiment_dict_locations,
                ctrl_positions,
                excluded_positions,
            )

            # Map experimental design to measured values.
            experiment_dict_values = self._make_experiment_dict_values(
                processed_data["plates_dict"],
                experiment_dict_locations,
                processed_data["features"],
                plate_groups,
                per_well_datapoints,
            )

            # Apply normalization if controls are defined.
            experiment_dict_values_normalized = (
                self._normalize_experiment(
                    experiment_dict_values,
                    ctrl_positions,
                    processed_data["features"],
                    processed_data["plates_dict"],
                    plate_groups,
                )
                if ctrl_positions is not None
                else experiment_dict_values
            )

            # Generate results tables.
            feature_tables = self._create_all_feature_tables(
                experiment_dict_values_normalized,
                processed_data["features"],
                per_well_datapoints,
            )

            # Export normalized results.
            self._export_results(feature_tables, compiled_results_path)

            # Export raw results if configured.
            if self.config.export_raw_results:
                if raw_results_path is None:
                    compiled_path = Path(compiled_results_path)
                    raw_results_path = str(
                        compiled_path.with_name(
                            f"{compiled_path.stem}_raw{compiled_path.suffix}"
                        )
                    )
                feature_tables_raw = self._create_all_feature_tables(
                    experiment_dict_values,
                    processed_data["features"],
                    per_well_datapoints,
                )
                self._export_results(feature_tables_raw, raw_results_path)

            # Generate heatmaps if configured.
            if self.config.export_heatmaps and heatmap_path:
                self._export_heatmaps(
                    processed_data["plates_dict"],
                    processed_data["features"],
                    excluded_positions,
                    plate_groups,
                    heatmap_path,
                )

            return {
                "format_name": format_name,
                "features": processed_data["features"],
                "conditions": conditions,
                "feature_tables": feature_tables,
                "experiment_values": experiment_dict_values_normalized,
                "experiment_config": experiment_config,
                "processed_data": processed_data,
            }

        except Exception as e:
            raise DataProcessingError(f"Analysis failed: {e}") from e

    def run_directory(self, analysis_directory: str | Path) -> Dict[str, Any]:
        """Run the declaration-configured directory workflow."""
        analysis_path = Path(analysis_directory)
        return self.run_analysis(
            results_path=str(analysis_path / self.config.results_file_name),
            config_file=str(analysis_path / self.config.config_file_name),
            compiled_results_path=str(
                analysis_path / self.config.compiled_results_file_name
            ),
            heatmap_path=(
                str(analysis_path / self.config.heatmap_file_name)
                if self.config.export_heatmaps
                else None
            ),
            raw_results_path=(
                str(analysis_path / self.config.raw_results_file_name)
                if self.config.export_raw_results
                else None
            ),
        )

    def _parse_experiment_config(self, config_file: str) -> Dict[str, Any]:
        """
        Parse experimental configuration from Excel file.

        Args:
            config_file: Path to configuration file

        Returns:
            Parsed configuration dictionary

        Raises:
            FileNotFoundError: If config file doesn't exist
            ValueError: If config parsing fails
        """
        config_path = Path(config_file)
        if not config_path.exists():
            raise FileNotFoundError(f"Configuration file not found: {config_file}")

        try:
            # Parse experimental design
            (
                scope,
                plate_layout,
                conditions,
                ctrl_positions,
                excluded_positions,
                per_well_datapoints,
            ) = self._read_plate_layout(config_file)

            # Parse plate groups
            plate_groups = self._load_plate_groups(config_file)

            return {
                "scope": scope,
                "plate_layout": plate_layout,
                "conditions": conditions,
                "ctrl_positions": ctrl_positions,
                "excluded_positions": excluded_positions,
                "per_well_datapoints": per_well_datapoints,
                "plate_groups": plate_groups,
            }

        except Exception as e:
            raise ValueError(f"Failed to parse configuration file {config_file}: {e}")

    def _read_plate_layout(
        self, config_path: str
    ) -> Tuple[str, Dict, List, Optional[Dict], Optional[Dict], bool]:
        """
        Read plate layout from configuration file.

        Args:
            config_path: Path to configuration file

        Returns:
            Tuple of (scope, plate_layout, conditions, ctrl_positions, excluded_positions, per_well_datapoints)
        """
        return read_plate_layout(
            config_path,
            sheet_name=self.config.design_sheet_name,
        )

    def _load_plate_groups(self, config_path: str) -> Dict:
        """
        Load plate groups from configuration file.

        Args:
            config_path: Path to configuration file

        Returns:
            Plate groups dictionary
        """
        return load_plate_groups(
            config_path,
            sheet_name=self.config.plate_groups_sheet_name,
        )

    def _make_experiment_dict_locations(
        self, plate_groups: Dict, plate_layout: Dict, conditions: List
    ) -> Dict:
        """Create experiment location mapping."""
        return make_experiment_dict_locations(plate_groups, plate_layout, conditions)

    def _make_experiment_dict_values(
        self,
        plates_dict: Dict,
        experiment_dict_locations: Dict,
        features: List,
        plate_groups: Dict,
        per_well_datapoints: bool = False,
    ) -> Dict:
        """Map experimental design to measured values."""
        return make_experiment_dict_values(
            plates_dict,
            experiment_dict_locations,
            features,
            plate_groups,
            per_well_datapoints,
        )

    def _apply_exclusions(
        self,
        experiment_dict_locations: Dict,
        ctrl_positions: Optional[Dict],
        excluded_positions: Optional[Dict],
    ) -> None:
        """Apply the parser-owned exclusion projection to analysis locations."""
        apply_excluded_positions_to_experiment_locations(
            experiment_dict_locations,
            excluded_positions,
        )
        apply_excluded_positions_to_control_positions(
            ctrl_positions,
            excluded_positions,
        )

    def _normalize_experiment(
        self,
        experiment_dict_values: Dict,
        ctrl_positions: Dict,
        features: List,
        plates_dict: Dict,
        plate_groups: Dict,
    ) -> Dict:
        """Apply normalization using control wells."""
        return normalize_experiment(
            experiment_dict_values,
            ctrl_positions,
            features,
            plates_dict,
            plate_groups,
            method=self.config.normalization_method,
        )

    def _create_all_feature_tables(
        self,
        experiment_dict_values: Dict,
        features: List,
        per_well_datapoints: bool = False,
    ) -> Dict:
        """Create feature tables for export."""
        return create_all_feature_tables(
            experiment_dict_values, features, per_well_datapoints
        )

    def _export_results(self, feature_tables: Dict, output_path: str):
        """Export results to Excel file."""
        feature_tables_to_excel(feature_tables, output_path)

    def _export_heatmaps(
        self,
        plates_dict: Dict,
        features: List,
        excluded_positions: Optional[Dict],
        plate_groups: Dict,
        output_path: str,
    ) -> None:
        """Export conditionally formatted plate grids after exclusions."""
        projected_plates = project_plates_without_excluded_positions(
            plates_dict,
            excluded_positions,
            plate_groups,
        )
        write_values_heat_map(projected_plates, features, output_path)
