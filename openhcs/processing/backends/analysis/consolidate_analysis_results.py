"""
Consolidate OpenHCS analysis results into summary tables.

This module provides a standalone function for consolidating any CSV-based analysis results
from OpenHCS pipelines into a single summary table. Creates MetaXpress-style output where
each well is a row and analysis metrics are columns.

Usage:
    # Standalone
    df = consolidate_analysis_results("/path/to/results")

    # In pipeline
    FunctionStep(func=consolidate_analysis_results_pipeline, ...)
"""

from __future__ import annotations

import logging
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
import numpy as np
import pandas as pd
from arraypipe.payload.vfs_protocol import DatasetInputDirectory

from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.materialization.contracts import MaterializationSpec
from openhcs.domains.microscopy.config import (
    AnalysisConsolidationConfig,
    PlateMetadataConfig,
)
from openhcs.core.memory import numpy as numpy_func
from openhcs.core.pipeline.function_contracts import artifact_outputs
from openhcs.core.materialization.options import CsvOptions
from openhcs.processing.backends.analysis.consolidate_analysis_sources import (
    AnalysisSummaryWriter,
    AnalysisTableRecord,
    AnalysisTableSource,
    AnalysisWellResolver,
    FilenameParserWellResolver,
    MaterializedAnalysisTableFile,
    MaterializedCsvAnalysisTableSource,
    RuntimeAnalysisTableOutput,
    RuntimeCsvAnalysisTableSource,
    analysis_file_path_is_included,
    analysis_well_resolver,
    consolidated_analysis_summary_csv,
    extract_analysis_type,
)
from openhcs.processing.backends.analysis.consolidate_analysis_tables import consolidate_analysis_table_records
from openhcs.processing.backends.analysis.consolidate_plate_summaries import merge_analysis_summary_tables

logger = logging.getLogger(__name__)


class FileSystemAnalysisSummaryWriter(AnalysisSummaryWriter):
    """Write summaries to ordinary local filesystem paths."""

    def write(
        self,
        summary_df: pd.DataFrame,
        *,
        output_path: Path,
        results_dir: Path,
        analysis_consolidation_config: AnalysisConsolidationConfig,
        plate_metadata_config: PlateMetadataConfig,
    ) -> None:
        write_consolidated_analysis_summary(
            summary_df,
            str(output_path),
            results_dir,
            analysis_consolidation_config,
            plate_metadata_config,
        )


@dataclass(frozen=True, slots=True)
class CsvAnalysisTableSource(AnalysisTableSource):
    """Analysis table source backed by an explicit materialized-file set."""

    file_paths: tuple[Path, ...]
    well_resolver: AnalysisWellResolver
    analysis_consolidation_config: AnalysisConsolidationConfig

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "file_paths",
            tuple(Path(file_path) for file_path in self.file_paths),
        )

    def records(self) -> tuple[AnalysisTableRecord, ...]:
        return tuple(
            record
            for file_path in self.included_file_paths()
            if (record := self._record_for_file(file_path)) is not None
        )

    def included_file_paths(self) -> tuple[Path, ...]:
        """Return explicit paths admitted by the consolidation configuration."""

        return tuple(
            file_path for file_path in self.file_paths if self._includes(file_path)
        )

    def _includes(self, file_path: Path) -> bool:
        return analysis_file_path_is_included(
            file_path,
            self.analysis_consolidation_config,
        )

    def _record_for_file(
        self,
        file_path: Path,
    ) -> AnalysisTableRecord | None:
        well_id = self.well_resolver.well_id_for(file_path.name)
        if well_id is None:
            logger.warning(
                "Could not resolve well component from filename %s, skipping",
                file_path.name,
            )
            return None
        return AnalysisTableRecord(
            well_id=well_id,
            analysis_type=extract_analysis_type(file_path.name, well_id),
            table=pd.read_csv(file_path),
            source_name=str(file_path),
        )


def discover_analysis_file_paths(
    results_directory: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
) -> tuple[Path, ...]:
    """Discover configured files for an explicitly requested directory."""

    results_directory = Path(results_directory)
    if not results_directory.exists():
        raise FileNotFoundError(
            f"Results directory does not exist: {results_directory}"
        )
    return tuple(
        file_path
        for extension in analysis_consolidation_config.file_extensions
        for file_path in results_directory.glob(f"*{extension}")
    )


def write_consolidated_analysis_summary(
    summary_df: pd.DataFrame,
    output_path: str,
    results_dir: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
) -> None:
    """Persist one consolidated analysis summary."""
    Path(output_path).write_text(
        consolidated_analysis_summary_csv(
            summary_df,
            results_dir,
            analysis_consolidation_config,
            plate_metadata_config,
        ),
        encoding="utf-8",
    )
    logger.info("Saved consolidated summary to: %s", output_path)


def consolidate_analysis_results(
    results_directory: str,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    *,
    well_ids: list[str] | None = None,
    output_path: str | None = None,
    filename_parser: FilenameParser | None = None,
) -> pd.DataFrame:
    """
    Consolidate analysis results into a single summary table using configuration objects.

    Args:
        results_directory: Directory containing analysis CSV files
        analysis_consolidation_config: Configuration for consolidation behavior
        plate_metadata_config: Configuration for plate metadata
        output_path: Optional path to save consolidated CSV

    Returns:
        DataFrame with wells as rows and analysis metrics as columns
    """
    results_dir = Path(results_directory)
    logger.info("Consolidating analysis results from: %s", results_dir)
    logger.debug(
        "analysis_consolidation_config type: %s",
        type(analysis_consolidation_config),
    )
    logger.debug("file_extensions: %r", analysis_consolidation_config.file_extensions)
    logger.debug("exclude_patterns: %r", analysis_consolidation_config.exclude_patterns)

    source = CsvAnalysisTableSource(
        file_paths=discover_analysis_file_paths(
            results_dir,
            analysis_consolidation_config,
        ),
        well_resolver=analysis_well_resolver(
            filename_parser=filename_parser,
            well_ids=tuple(well_ids or ()),
        ),
        analysis_consolidation_config=analysis_consolidation_config,
    )
    return consolidate_analysis_table_source(
        source,
        results_directory=results_dir,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        output_path=output_path,
    )


def consolidate_analysis_table_source(
    source: AnalysisTableSource,
    *,
    results_directory: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    output_path: str | None,
) -> pd.DataFrame:
    """Consolidate a caller-selected typed analysis-table source."""

    results_dir = Path(results_directory)
    records = source.records()
    logger.info(
        "Found %d analysis table records from %s",
        len(records),
        results_dir,
    )
    summary_df = consolidate_analysis_table_records(
        records,
        analysis_consolidation_config,
    )
    logger.info(
        "Created summary table with %d wells and %d metrics",
        len(summary_df),
        len(summary_df.columns),
    )

    resolved_output_path = (
        output_path
        if output_path is not None
        else str(results_dir / analysis_consolidation_config.output_filename)
    )
    write_consolidated_analysis_summary(
        summary_df,
        resolved_output_path,
        results_dir,
        analysis_consolidation_config,
        plate_metadata_config,
    )
    return summary_df


## Greenfield: materialization is writer-driven (no custom materializers).


@numpy_func
@artifact_outputs(
    ("consolidated_results", MaterializationSpec(CsvOptions(filename_suffix=".csv")))
)
def consolidate_analysis_results_pipeline(
    image_stack: np.ndarray,
    results_directory: DatasetInputDirectory,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
) -> tuple[np.ndarray, pd.DataFrame]:
    """
    Pipeline-compatible version of consolidate_analysis_results.

    This function can be used as a FunctionStep in OpenHCS pipelines.

    Args:
        results_directory: Plate-relative directory containing the analysis CSV
            files to combine into one well-level summary.
    """
    # Call the main consolidation function
    summary_df = consolidate_analysis_results(
        results_directory=results_directory,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        output_path=None,  # Will be handled by materialization
    )

    return image_stack, summary_df


def consolidate_results_directories(
    results_dirs: list[Path],
    plate_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    filename_parser: FilenameParser,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Discover configured files for an explicitly requested directory operation."""

    analysis_files_by_directory = {
        results_dir: discover_analysis_file_paths(
            results_dir,
            analysis_consolidation_config,
        )
        for results_dir in results_dirs
    }
    return consolidate_analysis_file_groups(
        analysis_files_by_directory=analysis_files_by_directory,
        plate_path=plate_path,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        filename_parser=filename_parser,
    )


def consolidate_analysis_file_groups(
    analysis_files_by_directory: Mapping[Path, tuple[Path, ...]],
    plate_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    filename_parser: FilenameParser,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Consolidate caller-owned materialized-file groups without discovery."""

    well_resolver = FilenameParserWellResolver(filename_parser)
    return consolidate_analysis_source_groups(
        analysis_sources_by_directory={
            results_dir: CsvAnalysisTableSource(
                file_paths=tuple(file_paths),
                well_resolver=well_resolver,
                analysis_consolidation_config=analysis_consolidation_config,
            )
            for results_dir, file_paths in analysis_files_by_directory.items()
        },
        plate_path=plate_path,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        summary_writer=FileSystemAnalysisSummaryWriter(),
    )


def consolidate_materialized_analysis_table_file_groups(
    analysis_files_by_directory: Mapping[
        Path,
        tuple[MaterializedAnalysisTableFile, ...],
    ],
    plate_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Consolidate runtime-ledger file groups through their typed identities."""

    return consolidate_analysis_source_groups(
        analysis_sources_by_directory={
            results_dir: MaterializedCsvAnalysisTableSource(
                files=files,
                analysis_consolidation_config=analysis_consolidation_config,
            )
            for results_dir, files in analysis_files_by_directory.items()
        },
        plate_path=plate_path,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        summary_writer=FileSystemAnalysisSummaryWriter(),
    )


def consolidate_runtime_analysis_table_output_groups(
    analysis_outputs_by_directory: Mapping[
        Path,
        tuple[RuntimeAnalysisTableOutput, ...],
    ],
    plate_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    summary_writer: AnalysisSummaryWriter,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Consolidate execution-ledger CSV content without backend readback."""

    return consolidate_analysis_source_groups(
        analysis_sources_by_directory={
            results_dir: RuntimeCsvAnalysisTableSource(
                outputs=outputs,
                analysis_consolidation_config=analysis_consolidation_config,
            )
            for results_dir, outputs in analysis_outputs_by_directory.items()
        },
        plate_path=plate_path,
        analysis_consolidation_config=analysis_consolidation_config,
        plate_metadata_config=plate_metadata_config,
        summary_writer=summary_writer,
    )


def consolidate_analysis_source_groups(
    analysis_sources_by_directory: Mapping[Path, AnalysisTableSource],
    plate_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
    summary_writer: AnalysisSummaryWriter,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Consolidate groups through the nominal analysis-table source boundary."""

    successful_dirs = []
    failed_dirs = []
    summary_tables: list[pd.DataFrame] = []

    for results_dir, source in analysis_sources_by_directory.items():
        try:
            records = source.records()
            if not records:
                logger.info("Skipping %s - no CSV outputs found", results_dir)
                continue

            logger.info(
                "Consolidating %d analysis tables in %s using %s",
                len(records),
                results_dir,
                type(source).__name__,
            )
            summary_df = consolidate_analysis_table_records(
                records,
                analysis_consolidation_config=analysis_consolidation_config,
            )
            summary_writer.write(
                summary_df,
                output_path=(
                    results_dir / analysis_consolidation_config.output_filename
                ),
                results_dir=results_dir,
                analysis_consolidation_config=analysis_consolidation_config,
                plate_metadata_config=plate_metadata_config,
            )
            successful_dirs.append(results_dir.name)
            summary_tables.append(summary_df)

        except Exception as exc:
            logger.exception("Failed to consolidate %s", results_dir)
            failed_dirs.append((results_dir.name, str(exc)))

    if len(summary_tables) > 1:
        try:
            logger.info(
                "Creating global summary from %d result type summaries",
                len(summary_tables),
            )
            global_summary = merge_analysis_summary_tables(tuple(summary_tables))
            global_summary_path = (
                plate_path / analysis_consolidation_config.global_summary_filename
            )
            summary_writer.write(
                global_summary,
                output_path=global_summary_path,
                results_dir=plate_path,
                analysis_consolidation_config=analysis_consolidation_config,
                plate_metadata_config=plate_metadata_config,
            )
            logger.info("Global summary created: %s", global_summary_path)

        except Exception as exc:
            logger.exception("Failed to create global summary")
            failed_dirs.append((plate_path.name, str(exc)))

    return successful_dirs, failed_dirs
