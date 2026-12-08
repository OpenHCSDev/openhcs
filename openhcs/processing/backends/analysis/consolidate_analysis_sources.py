from __future__ import annotations

import csv
import re
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from io import StringIO
from pathlib import Path

import pandas as pd

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.domains.microscopy.config import (
    AnalysisConsolidationConfig,
    PlateMetadataConfig,
)


@dataclass(frozen=True, slots=True)
class AnalysisTableRecord:
    """One typed analysis table ready for per-well consolidation."""

    well_id: str
    analysis_type: str
    table: pd.DataFrame
    source_name: str

    def __post_init__(self) -> None:
        if not self.well_id:
            raise ValueError("AnalysisTableRecord.well_id cannot be empty.")
        if not self.analysis_type:
            raise ValueError("AnalysisTableRecord.analysis_type cannot be empty.")
        if not self.source_name:
            raise ValueError("AnalysisTableRecord.source_name cannot be empty.")
        if not isinstance(self.table, pd.DataFrame):
            raise TypeError(
                "AnalysisTableRecord.table must be a pandas DataFrame, got "
                f"{type(self.table).__name__}."
            )


@dataclass(frozen=True)
class PathWellIdMixin:
    """Shared path, well_id, analysis_type declarations."""

    __slots__ = ()

    path: Path
    well_id: str
    analysis_type: str


@dataclass(frozen=True, slots=True)
class MaterializedAnalysisTableFile(PathWellIdMixin):
    """One materialized table with execution-owned biological identity."""

    def __post_init__(self) -> None:
        object.__setattr__(self, "path", Path(self.path))
        if not self.well_id:
            raise ValueError("MaterializedAnalysisTableFile.well_id cannot be empty.")
        if not self.analysis_type:
            raise ValueError(
                "MaterializedAnalysisTableFile.analysis_type cannot be empty."
            )


@dataclass(frozen=True, slots=True)
class RuntimeAnalysisTableOutput(PathWellIdMixin):
    """One runtime-owned CSV output with biological identity and content."""

    csv_content: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "path", Path(self.path))
        if not self.well_id:
            raise ValueError("RuntimeAnalysisTableOutput.well_id cannot be empty.")
        if not self.analysis_type:
            raise ValueError(
                "RuntimeAnalysisTableOutput.analysis_type cannot be empty."
            )


class AnalysisTableSource(ABC):
    """Nominal source of analysis tables independent of storage backend."""

    @abstractmethod
    def records(self) -> tuple[AnalysisTableRecord, ...]:
        """Return typed analysis table records."""


class AnalysisSummaryWriter(ABC):
    """Nominal destination for consolidated analysis summaries."""

    @abstractmethod
    def write(
        self,
        summary_df: pd.DataFrame,
        *,
        output_path: Path,
        results_dir: Path,
        analysis_consolidation_config: AnalysisConsolidationConfig,
        plate_metadata_config: PlateMetadataConfig,
    ) -> None:
        """Persist one summary through the destination's storage semantics."""


class AnalysisWellResolver(ABC):
    """Semantic authority for resolving a well component from an analysis file."""

    @abstractmethod
    def well_id_for(self, filename: str) -> str | None:
        """Return the well component encoded by an analysis filename."""


@dataclass(frozen=True, slots=True)
class FilenameParserWellResolver(AnalysisWellResolver):
    """Resolve wells through an OpenHCS microscope filename parser."""

    filename_parser: FilenameParser

    def well_id_for(self, filename: str) -> str | None:
        parsed = self.filename_parser.parse_filename(filename)
        if parsed is None:
            return None
        value = parsed.value_for(AxisFamily.active().partition_axis())
        if value is None:
            return None
        return str(value)


@dataclass(frozen=True, slots=True)
class AutoDetectFilenameParserWellResolver(AnalysisWellResolver):
    """Resolve wells using the registered OpenHCS filename parser family."""

    parser_types: tuple[type[FilenameParser], ...]

    @classmethod
    def from_registered_parsers(cls) -> AutoDetectFilenameParserWellResolver:

        return cls(tuple(FilenameParser.__registry__.values()))

    def well_id_for(self, filename: str) -> str | None:
        for parser_type in self.parser_types:
            if not parser_type.can_parse(filename):
                continue
            return FilenameParserWellResolver(parser_type()).well_id_for(filename)
        return None


@dataclass(frozen=True, slots=True)
class ConfiguredWellListResolver(AnalysisWellResolver):
    """Resolve wells from an explicit caller-provided legacy well set."""

    well_ids: tuple[str, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "well_ids", tuple(self.well_ids))

    def well_id_for(self, filename: str) -> str | None:
        filename_lower = filename.lower()
        for candidate_well in self.well_ids:
            if candidate_well.lower() in filename_lower:
                return candidate_well
        return None


@dataclass(frozen=True, slots=True)
class MaterializedCsvAnalysisTableSource(AnalysisTableSource):
    """CSV source whose identity comes from the runtime materialization ledger."""

    files: tuple[MaterializedAnalysisTableFile, ...]
    analysis_consolidation_config: AnalysisConsolidationConfig

    def __post_init__(self) -> None:
        object.__setattr__(self, "files", tuple(self.files))

    def records(self) -> tuple[AnalysisTableRecord, ...]:
        return tuple(
            AnalysisTableRecord(
                well_id=materialized_file.well_id,
                analysis_type=materialized_file.analysis_type,
                table=pd.read_csv(materialized_file.path),
                source_name=str(materialized_file.path),
            )
            for materialized_file in self.files
            if analysis_file_path_is_included(
                materialized_file.path,
                self.analysis_consolidation_config,
            )
        )


@dataclass(frozen=True, slots=True)
class RuntimeCsvAnalysisTableSource(AnalysisTableSource):
    """CSV source backed by execution-ledger content instead of path readback."""

    outputs: tuple[RuntimeAnalysisTableOutput, ...]
    analysis_consolidation_config: AnalysisConsolidationConfig

    def __post_init__(self) -> None:
        object.__setattr__(self, "outputs", tuple(self.outputs))

    def records(self) -> tuple[AnalysisTableRecord, ...]:
        return tuple(
            AnalysisTableRecord(
                well_id=output.well_id,
                analysis_type=output.analysis_type,
                table=pd.read_csv(StringIO(output.csv_content)),
                source_name=str(output.path),
            )
            for output in self.outputs
            if analysis_file_path_is_included(
                output.path,
                self.analysis_consolidation_config,
            )
        )


def _exclude_patterns(
    analysis_consolidation_config: AnalysisConsolidationConfig,
) -> tuple[str, ...]:
    """Return typed exclude regex patterns from consolidation config."""
    patterns = analysis_consolidation_config.exclude_patterns
    if patterns is None:
        return ()
    if isinstance(patterns, str):
        raise TypeError(
            "AnalysisConsolidationConfig.exclude_patterns must be a sequence "
            "of regex strings, not a string."
        )
    return tuple(str(pattern) for pattern in patterns)


def analysis_file_path_is_included(
    file_path: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
) -> bool:
    """Return whether one materialized path is a configured analysis table."""

    if file_path.suffix not in analysis_consolidation_config.file_extensions:
        return False
    return not any(
        re.search(pattern, file_path.name)
        for pattern in _exclude_patterns(analysis_consolidation_config)
    )


def extract_analysis_type(filename: str, well_id: str) -> str:
    """Extract analysis type from filename after removing well ID and extension.

    Handles both ImageXpress (A01_cell_counts_step2.csv) and Opera Phenix
    (r02c02f001p001-ch1sk1fk1fl1_match_results_step3.csv) formats.
    """
    # Remove file extension first
    name_without_ext = filename.replace(Path(filename).suffix, "")

    # Find the well ID in the filename (case-insensitive)
    well_lower = well_id.lower()
    name_lower = name_without_ext.lower()

    if well_lower in name_lower:
        # Find position after well ID
        well_end_pos = name_lower.index(well_lower) + len(well_lower)
        # Get everything after the well ID
        after_well = name_without_ext[well_end_pos:]

        # Find first underscore (analysis type starts after this)
        if "_" in after_well:
            # Remove everything up to and including first underscore
            analysis_type = after_well[after_well.index("_") + 1 :]
        else:
            # No underscore found, use everything after well ID
            analysis_type = after_well
    else:
        # Fallback: use entire filename without extension
        analysis_type = name_without_ext

    return analysis_type


def create_metaxpress_header(
    summary_df: pd.DataFrame,
    plate_metadata: Mapping[str, str] | None = None,
) -> list[list[str]]:
    """
    Create MetaXpress-style header rows with metadata.

    Returns list of header rows to prepend to the CSV.
    """
    header_rows = PlateMetadataConfig.metaxpress_header_rows(plate_metadata)

    # Pad header rows to match the number of columns in the data
    num_cols = len(summary_df.columns)
    for row in header_rows:
        while len(row) < num_cols:
            row.append("")

    return header_rows


def metaxpress_summary_csv(
    summary_df: pd.DataFrame,
    plate_metadata: Mapping[str, str] | None = None,
) -> str:
    """Render one MetaXpress-style summary without choosing a destination."""

    # Create header rows
    header_rows = create_metaxpress_header(summary_df, plate_metadata)

    # Convert DataFrame to list of lists
    data_rows = []

    # Add column headers as a row
    data_rows.append(summary_df.columns.tolist())

    # Add data rows
    for _, row in summary_df.iterrows():
        data_rows.append(row.tolist())

    # Combine header + data
    all_rows = header_rows + data_rows

    stream = StringIO(newline="")
    writer = csv.writer(stream)
    writer.writerows(all_rows)
    return stream.getvalue()


def consolidated_plate_metadata(
    results_dir: Path,
    summary_df: pd.DataFrame,
    plate_metadata_config: PlateMetadataConfig,
) -> dict[str, str]:
    """Return MetaXpress-compatible metadata for a consolidated summary."""
    return plate_metadata_config.to_metadata_dict(results_dir.name, len(summary_df))


def consolidated_analysis_summary_csv(
    summary_df: pd.DataFrame,
    results_dir: Path,
    analysis_consolidation_config: AnalysisConsolidationConfig,
    plate_metadata_config: PlateMetadataConfig,
) -> str:
    """Render one configured summary independently of its storage backend."""

    if analysis_consolidation_config.metaxpress_style:
        return metaxpress_summary_csv(
            summary_df,
            consolidated_plate_metadata(
                results_dir,
                summary_df,
                plate_metadata_config,
            ),
        )
    return summary_df.to_csv(index=False)


def analysis_well_resolver(
    *,
    filename_parser: FilenameParser | None = None,
    well_ids: tuple[str, ...] = (),
) -> AnalysisWellResolver:
    """Return the explicit well resolver for an analysis consolidation run."""
    if filename_parser is not None:
        return FilenameParserWellResolver(filename_parser)
    if well_ids:
        return ConfiguredWellListResolver(well_ids)
    return AutoDetectFilenameParserWellResolver.from_registered_parsers()
