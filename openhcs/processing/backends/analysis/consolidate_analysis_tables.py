"""Analysis summary table aggregation, merging, and multi-plate consolidation."""

from __future__ import annotations

import csv
import logging
from collections.abc import Mapping
from pathlib import Path

import pandas as pd

from openhcs.domains.microscopy.config import AnalysisConsolidationConfig
from openhcs.processing.backends.analysis.consolidate_analysis_sources import (
    AnalysisTableRecord,
    metaxpress_summary_csv,
)


logger = logging.getLogger(__name__)


def save_with_metaxpress_header(
    summary_df: pd.DataFrame,
    output_path: str,
    plate_metadata: Mapping[str, str] | None = None,
) -> None:
    """
    Save DataFrame with MetaXpress-style header structure.
    """
    Path(output_path).write_text(
        metaxpress_summary_csv(summary_df, plate_metadata),
        encoding="utf-8",
    )


def read_consolidated_analysis_summary(path: str | Path) -> pd.DataFrame:
    """Read a plain or MetaXpress-style summary from its declared header."""

    summary_path = Path(path)
    with summary_path.open(newline="", encoding="utf-8") as stream:
        first_row = next(csv.reader(stream), ())
    skip_rows = 6 if first_row and first_row[0] == "Barcode" else 0
    return pd.read_csv(summary_path, skiprows=skip_rows)


def auto_summarize_column(
    series: pd.Series,
    column_name: str,
    analysis_type: str,
) -> dict[str, object]:
    """
    Automatically summarize a pandas series with MetaXpress-style naming.

    Returns a dictionary of summary statistics with clean, descriptive names.
    """
    summary = {}

    # Handle empty series
    if len(series) == 0:
        return {}

    # Remove NaN values for analysis
    clean_series = series.dropna()

    if len(clean_series) == 0:
        return {}

    # Create clean analysis type name for grouping
    clean_analysis = analysis_type.replace("_", " ").title()

    # Create meaningful metric names based on column content
    if pd.api.types.is_numeric_dtype(clean_series):
        # Numeric data - focus on key metrics like MetaXpress
        _lower = column_name.lower()
        _is_summable = (
            "count" in _lower
            or "total" in _lower
            or "area" in _lower
            or "length" in _lower
            or "distance" in _lower
        )
        if _is_summable:
            summary[
                f"Total {column_name.replace('_', ' ').title()} ({clean_analysis})"
            ] = clean_series.sum()
        summary[
            f"Mean {column_name.replace('_', ' ').title()} ({clean_analysis})"
        ] = clean_series.mean()

    elif clean_series.dtype == bool or set(clean_series.unique()).issubset({0, 1}):
        # Boolean data
        true_count = clean_series.sum()
        total_count = len(clean_series)
        summary[f"Count {column_name.replace('_', ' ').title()} ({clean_analysis})"] = (
            true_count
        )
        summary[f"% {column_name.replace('_', ' ').title()} ({clean_analysis})"] = (
            true_count / total_count
        ) * 100

    else:
        # Categorical/string data - only include if meaningful
        unique_values = clean_series.unique()
        if len(unique_values) <= 5:  # Only include if not too many categories
            value_counts = clean_series.value_counts()
            most_common = value_counts.index[0] if len(value_counts) > 0 else None
            summary[
                f"Primary {column_name.replace('_', ' ').title()} ({clean_analysis})"
            ] = most_common

    return summary


def summarize_analysis_table(
    df: pd.DataFrame,
    analysis_type: str,
    *,
    source_name: str,
) -> dict[str, object]:
    """
    Summarize a single analysis table with MetaXpress-style metrics.

    Returns a dictionary of key summary statistics with clean names.
    """
    if df.empty:
        logger.warning("Empty analysis table: %s", source_name)
        return {}

    summary: dict[str, object] = {}
    clean_analysis = analysis_type.replace("_", " ").title()

    summary[f"Number of Objects ({clean_analysis})"] = len(df)

    priority_columns: list[str] = []
    other_columns: list[str] = []

    for column in df.columns:
        if column.lower() in {
            "index",
            "unnamed: 0",
            "slice_index",
            "cell_id",
            "match_id",
            "skeleton_id",
        }:
            continue

        col_lower = column.lower()
        if any(
            key in col_lower
            for key in (
                "area",
                "count",
                "length",
                "distance",
                "intensity",
                "confidence",
                "branch",
            )
        ):
            priority_columns.append(column)
        else:
            other_columns.append(column)

    for column in priority_columns:
        summary.update(auto_summarize_column(df[column], column, analysis_type))

    for column in other_columns[:5]:
        summary.update(auto_summarize_column(df[column], column, analysis_type))

    return summary


def summarize_analysis_file(
    file_path: str,
    analysis_type: str,
) -> dict[str, object]:
    """Summarize one materialized CSV analysis file."""
    return summarize_analysis_table(
        pd.read_csv(file_path),
        analysis_type,
        source_name=file_path,
    )


def consolidate_analysis_table_records(
    records: tuple[AnalysisTableRecord, ...],
    analysis_consolidation_config: AnalysisConsolidationConfig,
) -> pd.DataFrame:
    """Create the per-well summary table from typed analysis records."""
    records_by_well: dict[str, dict[str, AnalysisTableRecord]] = {}
    analysis_types: set[str] = set()
    for record in records:
        analysis_types.add(record.analysis_type)
        records_by_well.setdefault(record.well_id, {})[record.analysis_type] = record

    logger.info(
        "Processing %d wells with analysis types: %s",
        len(records_by_well),
        sorted(analysis_types),
    )

    summary_rows: list[dict[str, object]] = []
    for well_id in sorted(records_by_well):
        well_summary: dict[str, object] = {"Well": well_id}
        for analysis_type in sorted(analysis_types):
            record = records_by_well[well_id].get(analysis_type)
            if record is None:
                continue
            well_summary.update(
                summarize_analysis_table(
                    record.table,
                    record.analysis_type,
                    source_name=record.source_name,
                )
            )
        summary_rows.append(well_summary)

    return order_consolidated_summary_columns(
        pd.DataFrame(summary_rows),
        metaxpress_style=analysis_consolidation_config.metaxpress_style,
    )


def order_consolidated_summary_columns(
    summary_df: pd.DataFrame,
    *,
    metaxpress_style: bool,
) -> pd.DataFrame:
    """Apply stable OpenHCS/MetaXpress column ordering."""
    if summary_df.empty:
        return summary_df
    if metaxpress_style:
        analysis_groups: dict[str, list[str]] = {}
        other_cols: list[str] = []
        for column in summary_df.columns:
            if column == "Well":
                continue
            if "(" in column and ")" in column:
                analysis_name = column.split("(")[-1].replace(")", "")
                analysis_groups.setdefault(analysis_name, []).append(column)
                continue
            other_cols.append(column)

        ordered_cols = ["Well"]
        for analysis_name in sorted(analysis_groups):
            ordered_cols.extend(sorted(analysis_groups[analysis_name]))
        ordered_cols.extend(sorted(other_cols))
        return summary_df[ordered_cols]

    if "Well" not in summary_df.columns:
        return summary_df.reindex(sorted(summary_df.columns), axis=1)
    other_cols = [column for column in summary_df.columns if column != "Well"]
    return summary_df[["Well", *sorted(other_cols)]]


def merge_result_type_summaries(
    summary_paths: list[str],
    output_path: str,
    plate_names: list[str] | None = None,
    plate_folder_name: str | None = None,
    plate_id: str | None = None,
) -> pd.DataFrame:
    """
    Merge multiple MetaXpress-style summaries from different result types within the SAME plate.

    This creates one row per well with all columns combined from different result directories
    (e.g., cellbody_results, images_results, axon_results).

    Args:
        summary_paths: List of paths to MetaXpress summary CSV files from different result types
        output_path: Path where the merged summary should be saved
        plate_names: Optional list of result type names (for logging)
        plate_folder_name: Optional plate folder name for header
        plate_id: Optional plate ID for header

    Returns:
        Merged DataFrame with one row per well
    """
    if not summary_paths:
        logger.warning("No summary paths provided for result type merging")
        return pd.DataFrame()

    logger.info(f"Merging {len(summary_paths)} result type summaries into single table")

    # Read all summaries and merge on Well (one row per well)
    merged_df = None
    for i, summary_path in enumerate(summary_paths):
        if not Path(summary_path).exists():
            logger.warning(f"Summary file not found: {summary_path}, skipping")
            continue

        try:
            df = read_consolidated_analysis_summary(summary_path)
            result_type = (
                plate_names[i] if plate_names and i < len(plate_names) else f"type_{i}"
            )
            logger.info(f"Loaded {len(df)} rows from {result_type}")

            if merged_df is None:
                merged_df = df
            else:
                # Merge on Well - one row per well with all columns combined
                # Use outer join to keep all wells from all result types
                merged_df = merged_df.merge(
                    df, on="Well", how="outer", suffixes=("", "_dup")
                )

                # Drop duplicate columns (keep first occurrence)
                dup_cols = [col for col in merged_df.columns if col.endswith("_dup")]
                if dup_cols:
                    logger.info(
                        f"Dropping {len(dup_cols)} duplicate columns from merge"
                    )
                    merged_df = merged_df.drop(columns=dup_cols)

        except (OSError, pd.errors.ParserError, ValueError, KeyError) as exc:
            logger.error("Failed to read summary from %s: %s", summary_path, exc)
            continue

    if merged_df is None:
        logger.error("No valid summaries could be loaded")
        return pd.DataFrame()

    logger.info(
        f"Merged into {len(merged_df)} unique wells with {len(merged_df.columns)} total columns"
    )

    # Create MetaXpress header for merged summary
    # Use plate folder name and plate ID if provided
    if plate_folder_name and plate_id:
        merged_metadata = {
            "barcode": f"OpenHCS-{plate_folder_name}",
            "plate_name": plate_folder_name,
            "plate_id": plate_id,
            "description": f"Merged analysis from {len(summary_paths)} result types: {', '.join(plate_names[:3]) if plate_names else 'unknown'}",
            "acquisition_user": "OpenHCS",
            "z_step": "1",
        }
    else:
        merged_metadata = {
            "barcode": f"OpenHCS-Merged-{len(summary_paths)}ResultTypes",
            "plate_name": f"Merged Analysis ({len(summary_paths)} result types)",
            "plate_id": str(hash(str(summary_paths)) % 100000),
            "description": f"Merged analysis from {len(summary_paths)} result types: {', '.join(plate_names[:3]) if plate_names else 'unknown'}",
            "acquisition_user": "OpenHCS",
            "z_step": "1",
        }

    # Save with MetaXpress header
    save_with_metaxpress_header(merged_df, output_path, merged_metadata)
    logger.info(f"Saved merged summary to: {output_path}")

    return merged_df


def consolidate_multi_plate_summaries(
    summary_paths: list[str],
    output_path: str,
    plate_names: list[str] | None = None,
) -> pd.DataFrame:
    """
    Consolidate multiple MetaXpress-style summaries from DIFFERENT plates into a single table.

    This function reads individual plate summaries and CONCATENATES them (stacks rows),
    keeping each plate's wells as separate rows. Never merges wells from different plates.

    Args:
        summary_paths: List of paths to individual plate MetaXpress summary CSV files
        output_path: Path where the global consolidated summary should be saved
        plate_names: Optional list of plate names (same length as summary_paths).
                    If None, plate names are extracted from the summary file paths.

    Returns:
        Combined DataFrame with all plates' data (rows stacked)

    Example:
        >>> summary_paths = [
        ...     "/data/plate1/global_metaxpress_summary.csv",
        ...     "/data/plate2/global_metaxpress_summary.csv"
        ... ]
        >>> df = consolidate_multi_plate_summaries(
        ...     summary_paths,
        ...     "/data/all_plates_summary.csv"
        ... )
    """
    if not summary_paths:
        logger.warning("No summary paths provided for multi-plate consolidation")
        return pd.DataFrame()

    # Generate plate names if not provided
    if plate_names is None:
        plate_names = []
        for path in summary_paths:
            # Extract plate name from path
            path_obj = Path(path)
            plate_dir = path_obj.parent.name
            plate_names.append(plate_dir)

    if len(plate_names) != len(summary_paths):
        raise ValueError(
            f"plate_names length ({len(plate_names)}) must match summary_paths length ({len(summary_paths)})"
        )

    logger.info(
        f"Concatenating {len(summary_paths)} plate summaries (different plates)"
    )

    # Read all summaries and CONCAT (stack rows - never merge different plates)
    combined_dfs = []
    for plate_name, summary_path in zip(plate_names, summary_paths):
        if not Path(summary_path).exists():
            logger.warning(f"Summary file not found: {summary_path}, skipping")
            continue

        try:
            df = read_consolidated_analysis_summary(summary_path)
            logger.info(f"Loaded {len(df)} rows from {plate_name}")
            combined_dfs.append(df)

        except (OSError, pd.errors.ParserError, ValueError) as exc:
            logger.error("Failed to read summary from %s: %s", summary_path, exc)
            continue

    if not combined_dfs:
        logger.error("No valid summaries could be loaded")
        return pd.DataFrame()

    # CONCAT all DataFrames (stack rows, keep plates separate)
    result_df = pd.concat(combined_dfs, ignore_index=True)
    logger.info(
        f"Concatenated {len(combined_dfs)} plates into {len(result_df)} total rows"
    )

    # Save as simple CSV
    result_df.to_csv(output_path, index=False)
    logger.info(f"Saved concatenated summary to: {output_path}")

    return result_df


def merge_analysis_summary_tables(
    summary_tables: tuple[pd.DataFrame, ...],
) -> pd.DataFrame:
    """Merge per-result summaries on their declared well identity."""

    if not summary_tables:
        return pd.DataFrame()

    merged = summary_tables[0]
    for summary_table in summary_tables[1:]:
        merged = merged.merge(
            summary_table,
            on="Well",
            how="outer",
            suffixes=("", "_duplicate"),
        )
        duplicate_columns = tuple(
            column for column in merged.columns if column.endswith("_duplicate")
        )
        if duplicate_columns:
            merged = merged.drop(columns=duplicate_columns)
    return merged
