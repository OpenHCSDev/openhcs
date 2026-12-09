from __future__ import annotations

import csv
import logging
from collections.abc import Mapping
from pathlib import Path

import pandas as pd

from openhcs.processing.backends.analysis.consolidate_analysis_sources import metaxpress_summary_csv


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
