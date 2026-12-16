"""Declaration-configured standalone experimental analysis."""
from __future__ import annotations

from pathlib import Path
from typing import Dict, List, Any, Optional, Tuple

from openhcs.domains.microscopy.config import ExperimentalAnalysisConfig
import pandas as pd
from openhcs.processing.backends.experimental_analysis.plate_averaging import create_table_for_feature
from openhcs.processing.backends.experimental_analysis.result_formats import PLATE_96_ROW_LABELS
from openhcs.processing.backends.experimental_analysis.plate_layout_parser import (
    apply_excluded_positions_to_control_positions,
    apply_excluded_positions_to_experiment_locations,
)
from openhcs.processing.backends.experimental_analysis.result_formats import (
    ExperimentalResultFormatStrategy,
)

import copy
from statistics import fmean, pstdev
from openhcs.domains.microscopy.config import NormalizationMethod
from openhcs.processing.backends.experimental_analysis.plate_averaging import (
    average_wells,
    get_features,
    location_values,
    result_format_strategy,
)
from openhcs.processing.backends.experimental_analysis.plate_layout_parser import (
    parse_plate_layout,
)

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
