"""Analysis summary table aggregation, merging, and multi-plate consolidation."""

from __future__ import annotations

import logging

import pandas as pd

from openhcs.domains.microscopy.config import AnalysisConsolidationConfig
from openhcs.processing.backends.analysis.consolidate_analysis_sources import AnalysisTableRecord


logger = logging.getLogger(__name__)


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
