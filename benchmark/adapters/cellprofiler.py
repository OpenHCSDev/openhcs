"""Native CellProfiler tool adapter."""

from __future__ import annotations
from benchmark.contracts.values import BenchmarkProvenanceMap, BenchmarkProvenanceValue, coerce_benchmark_float, coerce_benchmark_int, coerce_benchmark_provenance_map, coerce_benchmark_str
from collections.abc import Mapping, Sequence
from benchmark.contracts.metric import MetricCollector
from benchmark.contracts.values import BenchmarkParameterValue, BenchmarkProvenanceMap

import csv
import hashlib
import json
import shutil
import subprocess
from math import isfinite
from abc import ABC, abstractmethod
from contextlib import ExitStack
from dataclasses import dataclass
from enum import StrEnum
from os import environ
from pathlib import Path
from typing import ClassVar, Mapping
from urllib.parse import quote

from arraypipe.config.partition_filter import PartitionFilterProcessor
from arraypipe.config.pipeline_config import (
    GlobalPipelineConfig,
    SourceBindingsConfig,
    source_bindings_defaults_to_base,
)
from arraypipe.config.streaming_config_base import PartitionFilterConfig
from arraypipe.dataset_sources.source_schema import SourceSchemaFilenameParser
from arraypipe.source.imported_metadata_table import ImportedMetadataTable
from arraypipe.source.source_binding_workspace import (
    SourceBindingWorkspaceMaterialization,
    materialize_source_binding_workspace,
)
from metaclass_registry import AutoRegisterMeta
from polystore.base import _create_storage_registry
from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef

from benchmark.adapters.cppipe_source import (
    CPPipeSourceRequest,
    CPPipeSourceResolution,
    resolve_cppipe_source,
)
from benchmark.contracts.metric import MetricCollector
from benchmark.contracts.tool_adapter import (
    BenchmarkResult,
    ToolAdapter,
    ToolExecutionError,
    ToolNotInstalledError,
)
from benchmark.timing import BenchmarkPhase, PhaseTimingTrace
from polystore.constants import Backend
from benchmark.equivalence.runtime import RuntimeOutputSnapshot
from openhcs.interop.cellprofiler.parser import CPPipeParser
from openhcs.interop.cellprofiler.pipeline_import import (
    import_cellprofiler_pipeline,
)
from openhcs.processing.backends.cellprofiler.shared.source_metadata_modules import MetadataModule
from openhcs.domains.microscopy.axes import Microscopy
from benchmark.adapters.cellprofiler_installation import CELLPROFILER_EXECUTABLE_ENV
from benchmark.adapters.cellprofiler_installation import CellProfilerExecutableCandidate
from benchmark.adapters.cellprofiler_installation import CellProfilerExecutableSource
from benchmark.adapters.cellprofiler_installation import OPENHCS_BENCHMARK_TOOL_ROOTS_ENV
import os
import sys

PYTHONHASHSEED_ENV = "PYTHONHASHSEED"
DETERMINISTIC_PYTHONHASHSEED = "0"
NUMPY_DISABLED_CPU_FEATURES_ENV = "NPY_DISABLE_CPU_FEATURES"
DETERMINISTIC_NUMPY_DISABLED_CPU_FEATURES = "AVX512_SKX,X86_V4"
NATIVE_CELLPROFILER_SUCCESS_MARKER = ".cellprofiler_benchmark_reference.json"
NATIVE_CELLPROFILER_REFERENCE_SCHEMA_VERSION = 1
CELLPROFILER_FIRST_IMAGE_SET_PARAM = "cellprofiler_first_image_set"
CELLPROFILER_LAST_IMAGE_SET_PARAM = "cellprofiler_last_image_set"
CELLPROFILER_IMAGE_SET_BOUND_PARAMS = frozenset(
    {
        CELLPROFILER_FIRST_IMAGE_SET_PARAM,
        CELLPROFILER_LAST_IMAGE_SET_PARAM,
    }
)


class NativeCellProfilerInputDomainStrategyKey(StrEnum):
    """Registered native CellProfiler input-domain identities."""

    SELECTED_WELLS = "selected_wells"
    EMBEDDED_IMAGE_PLANES = "embedded_image_planes"
    DATASET_FOLDER = "dataset_folder"


class NativeCellProfilerSelectedSourceMode(StrEnum):
    """Native CP source delivery mode for selected source-schema inputs."""

    EMBEDDED_IMAGE_PLANES = "embedded_image_planes"
    FILE_LIST = "file_list"


class HeadlessCellProfilerPipelinePatch(StrEnum):
    """Headless native CellProfiler pipeline patches with explicit semantics."""

    ALLOW_SAVE_OVERWRITE = "allow_save_overwrite"
    DISABLE_PAUSES = "disable_pauses"
    TRUST_SELECTED_SOURCE_UNIVERSE = "trust_selected_source_universe"

    def apply(self, source_text: str) -> str:
        """Apply this headless-execution patch to pipeline source text."""
        if self is HeadlessCellProfilerPipelinePatch.ALLOW_SAVE_OVERWRITE:
            return source_text.replace(
                "Overwrite existing files without warning?:No",
                "Overwrite existing files without warning?:Yes",
            )
        if self is HeadlessCellProfilerPipelinePatch.DISABLE_PAUSES:
            return source_text.replace("wants_pause:True", "wants_pause:False")
        if self is HeadlessCellProfilerPipelinePatch.TRUST_SELECTED_SOURCE_UNIVERSE:
            return source_text.replace(
                "Filter images?:Images only",
                "Filter images?:No filtering",
            )
        raise AssertionError(f"Unhandled headless CellProfiler patch: {self!r}")


class NativeCellProfilerProvenanceField(StrEnum):
    """Native CellProfiler provenance fields with cross-run semantics."""

    INPUT_DOMAIN_STRATEGY = "native_input_domain_strategy"
    SOURCE_WORKSPACE = "native_source_workspace"
    SOURCE_PLANE_COUNT = "native_source_plane_count"
    SELECTED_WELLS = "native_selected_wells"
    SELECTED_SOURCE_FILE_COUNT = "native_selected_source_file_count"
    SELECTED_SOURCE_MODE = "native_selected_source_mode"
    SELECTED_SOURCE_FLATTENED = "native_selected_source_flattened"
    SELECTED_SOURCE_STAGING_ROOT = "native_selected_source_staging_root"
    FILE_LIST_PATH = "native_file_list_path"
    NUMPY_DISABLED_CPU_FEATURES = "native_numpy_disabled_cpu_features"


class HeadlessCellProfilerPipelinePolicy:
    """Prepare a CellProfiler pipeline for non-interactive native execution."""

    @staticmethod
    def execution_path(
        cppipe_path: Path,
        output_dir: Path,
        patches: tuple[HeadlessCellProfilerPipelinePatch, ...] = (
            HeadlessCellProfilerPipelinePatch.ALLOW_SAVE_OVERWRITE,
            HeadlessCellProfilerPipelinePatch.DISABLE_PAUSES,
        ),
    ) -> Path:
        source_text = Path(cppipe_path).read_text(encoding="utf-8")
        patched_text = source_text
        for patch in patches:
            patched_text = patch.apply(patched_text)
        if patched_text == source_text:
            return cppipe_path
        patched_path = output_dir / "native_cellprofiler_headless" / cppipe_path.name
        patched_path.parent.mkdir(parents=True, exist_ok=True)
        patched_path.write_text(patched_text, encoding="utf-8")
        return patched_path


@dataclass(frozen=True, slots=True)
class NativeCellProfilerImportedMetadataPipelinePatch:
    """Point native CellProfiler metadata-import blocks at staged input files."""

    imported_metadata_paths: tuple[Path, ...]

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "imported_metadata_paths",
            tuple(Path(path) for path in self.imported_metadata_paths),
        )

    def execution_path(self, cppipe_path: Path, output_dir: Path) -> Path:
        """Return a patched pipeline path when imported metadata paths are staged."""
        if not self.imported_metadata_paths:
            return cppipe_path
        source_text = Path(cppipe_path).read_text(encoding="utf-8")
        patched_text = self.patch_text(source_text)
        if patched_text == source_text:
            return cppipe_path
        patched_path = output_dir / "native_cellprofiler_headless" / cppipe_path.name
        patched_path.parent.mkdir(parents=True, exist_ok=True)
        patched_path.write_text(patched_text, encoding="utf-8")
        return patched_path

    def patch_text(self, source_text: str) -> str:
        """Rewrite imported-metadata settings in CellProfiler pipeline text."""
        lines = source_text.splitlines(keepends=True)
        patched_lines: list[str] = []
        in_metadata_module = False
        in_imported_metadata_block = False
        import_index = 0
        for line in lines:
            module_match = CPPipeParser.MODULE_HEADER_PATTERN.match(line.rstrip("\n"))
            if module_match is not None:
                in_metadata_module = module_match.group(1) == "Metadata"
                in_imported_metadata_block = False
                patched_lines.append(line)
                continue
            if not in_metadata_module:
                patched_lines.append(line)
                continue
            setting = _cppipe_setting_line(line)
            if setting is None:
                patched_lines.append(line)
                continue
            setting_name, setting_value, newline = setting
            if setting_name == "Metadata extraction method":
                in_imported_metadata_block = (
                    setting_value.strip()
                    == MetadataModule.ExtractionMethod.IMPORTED.value
                )
                patched_lines.append(line)
                continue
            if not in_imported_metadata_block:
                patched_lines.append(line)
                continue
            if setting_name == "Metadata file location":
                patched_lines.append(
                    "    Metadata file location:Default Input Folder|" + newline
                )
                continue
            if setting_name == "Metadata file name":
                if import_index >= len(self.imported_metadata_paths):
                    raise ToolExecutionError(
                        "Native CellProfiler pipeline declares more imported metadata "
                        "blocks than the source schema resolved."
                    )
                patched_lines.append(
                    "    Metadata file name:"
                    f"{self.imported_metadata_paths[import_index].name}"
                    f"{newline}"
                )
                import_index += 1
                continue
            patched_lines.append(line)
        if import_index != len(self.imported_metadata_paths):
            raise ToolExecutionError(
                "Native CellProfiler source schema resolved imported metadata tables "
                "that were not found in the pipeline Metadata module."
            )
        return "".join(patched_lines)


def _cppipe_setting_line(line: str) -> tuple[str, str, str] | None:
    """Return CellProfiler setting name, value, and newline suffix for one line."""
    newline = "\n" if line.endswith("\n") else ""
    content = line.removesuffix("\n")
    setting_match = CPPipeParser.SETTING_PATTERN.match(content)
    if setting_match is None:
        return None
    return setting_match.group(1).strip(), setting_match.group(2).strip(), newline


@dataclass(frozen=True, slots=True)
class CellProfilerRunRequest:
    """Decoded native CellProfiler request; no parameter map survives parsing."""

    dataset_path: Path
    pipeline_name: str
    cppipe_source: CPPipeSourceRequest
    first_image_set: int | None
    last_image_set: int | None
    timeout_seconds: float | None
    metrics: tuple[MetricCollector, ...]
    global_config: GlobalPipelineConfig

    @classmethod
    def from_pipeline_params(
        cls,
        *,
        dataset_path: Path,
        pipeline_name: str,
        pipeline_params: Mapping[str, object],
        metrics: tuple[MetricCollector, ...],
        output_dir: Path,
        global_config: GlobalPipelineConfig,
    ) -> "CellProfilerRunRequest":
        resolved_dataset_path = Path(dataset_path)
        timeout = pipeline_params.get("cellprofiler_timeout_seconds")
        timeout_seconds = coerce_benchmark_float(timeout) if timeout is not None else None
        if timeout_seconds is not None and (
            not isfinite(timeout_seconds) or timeout_seconds <= 0
        ):
            raise ValueError(
                "cellprofiler_timeout_seconds must be finite and positive."
            )
        dataset_id = str(pipeline_params.get("dataset_id", resolved_dataset_path.name))
        return cls(
            dataset_path=resolved_dataset_path,
            pipeline_name=pipeline_name,
            cppipe_source=CPPipeSourceRequest.from_pipeline_params(
                dataset_id=dataset_id,
                output_dir=output_dir,
                pipeline_params=pipeline_params,
            ),
            first_image_set=_optional_positive_int(
                pipeline_params.get(CELLPROFILER_FIRST_IMAGE_SET_PARAM),
                CELLPROFILER_FIRST_IMAGE_SET_PARAM,
            ),
            last_image_set=_optional_positive_int(
                pipeline_params.get(CELLPROFILER_LAST_IMAGE_SET_PARAM),
                CELLPROFILER_LAST_IMAGE_SET_PARAM,
            ),
            timeout_seconds=timeout_seconds,
            metrics=metrics,
            global_config=global_config,
        )

    @property
    def dataset_id(self) -> str:
        return self.cppipe_source.dataset_id

    @property
    def output_dir(self) -> Path:
        return self.cppipe_source.output_dir

    def image_set_reference_slug(self) -> str | None:
        """Derive the native-reference suffix from the parsed execution scope."""
        if self.first_image_set is None and self.last_image_set is None:
            return None
        parts = []
        if self.first_image_set is not None:
            parts.append(f"first{self.first_image_set}")
        if self.last_image_set is not None:
            parts.append(f"last{self.last_image_set}")
        return "image_sets_" + "_".join(parts)

    def native_cell_profiler_scanner_safe_input_path_input_dir(self, source: CPPipeSourceResolution) -> Path:
        return self.native_cell_profiler_scanner_safe_input_path_staging_root(source) / "input"

    def native_cell_profiler_scanner_safe_input_path_staging_root(self, source: CPPipeSourceResolution) -> Path:
        digest = hashlib.sha256(self.native_cell_profiler_scanner_safe_input_path_identity(source).encode("utf-8")).hexdigest()
        return Path("/tmp") / "openhcsnativecellprofiler" / _alpha_slug(digest[:16])

    def native_cell_profiler_scanner_safe_input_path_identity(self, source: CPPipeSourceResolution) -> str:
        return json.dumps(
            {
                "dataset": str(self.dataset_path),
                "pipeline": str(source.path),
            },
            sort_keys=True,
        )

    def native_cellprofiler_output_root(self) -> Path:
        """Return the output directory owned by one native CellProfiler run."""
        return (
            self.output_dir
            / f"{self.dataset_path.name}_{self.pipeline_name}_native_cellprofiler"
        )

    def _materialize_native_source_workspace(
        self,
        source_bindings: SourceBindingsConfig,
        *,
        workspace_name: str,
    ) -> tuple[SourceBindingWorkspaceMaterialization, FileManager]:
        filemanager = FileManager(_create_storage_registry())
        source_files = tuple(
            filemanager.list_files(
                self.dataset_path,
                Backend.DISK.value,
                recursive=True,
            )
        )
        workspace = materialize_source_binding_workspace(
            self.dataset_path,
            self.output_dir / workspace_name,
            source_bindings,
            filemanager=filemanager,
            source_backend=Backend.DISK,
            workspace_backend=Backend.DISK,
            source_files=source_files,
            parser=SourceSchemaFilenameParser(),
        )
        return workspace, filemanager

    def _selected_source_wells(
        self,
        workspace: SourceBindingWorkspaceMaterialization,
    ) -> tuple[str, ...]:
        available_wells = _primary_workspace_wells(workspace)
        partition_filter_config = self.global_config.partition_filter_config
        partition_filter = partition_filter_config.partition_filter
        if partition_filter is None:
            return available_wells
        selected_wells = tuple(
            PartitionFilterProcessor.resolve_filter_with_mode(
                partition_filter,
                partition_filter_config.partition_filter_mode,
                list(available_wells),
            )
        )
        if not selected_wells:
            raise ToolExecutionError(
                "Native CellProfiler public well filter selected no source wells."
            )
        return selected_wells

    def _request_has_partition_filter(self) -> bool:
        return self.global_config.partition_filter_config.partition_filter is not None


@dataclass(frozen=True, slots=True)
class NativeCellProfilerInputDomain:
    """Concrete native-CellProfiler input domain for one run."""

    cppipe_path: Path
    input_dir: Path
    provenance: dict[str, object]
    source_universe: NativeCellProfilerSelectedSourceUniverse
    file_list_path: Path | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "cppipe_path", Path(self.cppipe_path))
        object.__setattr__(self, "input_dir", Path(self.input_dir))
        object.__setattr__(self, "provenance", dict(self.provenance))
        if self.file_list_path is not None:
            object.__setattr__(self, "file_list_path", Path(self.file_list_path))


@dataclass(frozen=True, slots=True)
class NativeCellProfilerSourcePlacement:
    """One selected native CellProfiler source and its input-dir relative path."""

    source_path: Path
    relative_path: Path

    def __post_init__(self) -> None:
        object.__setattr__(self, "source_path", Path(self.source_path))
        object.__setattr__(
            self,
            "relative_path",
            Path(str(self.relative_path).lstrip("/")),
        )


@dataclass(frozen=True, slots=True)
class NativeCellProfilerSelectedSourceUniverse:
    """Selected source-binding files projected into a native CP input directory."""

    source_paths: tuple[Path, ...]
    placements: tuple[NativeCellProfilerSourcePlacement, ...] = ()
    imported_metadata_paths: tuple[Path, ...] = ()

    def __post_init__(self) -> None:
        source_paths = tuple(Path(path) for path in self.source_paths)
        object.__setattr__(
            self,
            "source_paths",
            source_paths,
        )
        placements = tuple(self.placements) or tuple(
            NativeCellProfilerSourcePlacement(path, Path(path.name))
            for path in source_paths
        )
        object.__setattr__(
            self,
            "placements",
            placements,
        )
        object.__setattr__(
            self,
            "imported_metadata_paths",
            tuple(Path(path) for path in self.imported_metadata_paths),
        )

    @classmethod
    def from_workspace_wells(
        cls,
        workspace: SourceBindingWorkspaceMaterialization,
        well_ids: tuple[str, ...],
        *,
        filemanager: FileManager,
        imported_metadata_tables: tuple[ImportedMetadataTable, ...] = (),
    ) -> "NativeCellProfilerSelectedSourceUniverse":
        selected_wells = set(well_ids)
        if not selected_wells:
            raise ValueError("well_ids must contain at least one well.")
        parser = SourceSchemaFilenameParser()
        source_paths = [
            cls._workspace_source_path(workspace, mapping, filemanager)
            for virtual_path, mapping in workspace.plane_mappings.items()
            if cls._virtual_path_well(parser, virtual_path) in selected_wells
        ]
        source_paths.extend(
            cls._workspace_source_path(workspace, mapping, filemanager)
            for mapping in workspace.artifact_mappings.values()
        )
        source_paths = [path for path in source_paths if path.is_file()]
        placement_plan = NativeCellProfilerImportedMetadataPlacementPlan(
            workspace.source_root,
            imported_metadata_tables,
            tuple(source_paths),
        )
        imported_metadata_paths = tuple(
            placement_plan.imported_metadata_path(table)
            for table in imported_metadata_tables
        )
        source_paths.extend(imported_metadata_paths)
        unique_source_paths = tuple(dict.fromkeys(source_paths))
        placement_plan = NativeCellProfilerImportedMetadataPlacementPlan(
            workspace.source_root,
            imported_metadata_tables,
            unique_source_paths,
        )
        return cls(
            unique_source_paths,
            placement_plan.placements(),
            imported_metadata_paths,
        )

    @staticmethod
    def _virtual_path_well(
        parser: SourceSchemaFilenameParser,
        virtual_path: str,
    ) -> str:
        parsed = parser.parse_filename(virtual_path)
        if parsed is None:
            raise ValueError(
                f"Cannot parse source-binding virtual filename {virtual_path!r}."
            )
        return str(parsed.required_value(Microscopy.Well))

    @staticmethod
    def _workspace_source_path(
        workspace: SourceBindingWorkspaceMaterialization,
        mapping: Mapping[str, object],
        filemanager: FileManager,
    ) -> Path:
        source_ref = SourcePixelRef.from_workspace_mapping(mapping)
        address = filemanager.resolve_address(
            source_ref.backend_address,
            source_ref.backend,
            base_path=workspace.source_root,
        )
        return Path(address).resolve()

    def materialize_flat_input_dir(
        self, input_dir: Path
    ) -> NativeCellProfilerSelectedSourceUniverse:
        input_dir = Path(input_dir)
        if input_dir.exists():
            shutil.rmtree(input_dir)
        input_dir.mkdir(parents=True, exist_ok=True)
        projected_paths: list[Path] = []
        seen_targets: dict[Path, Path] = {}
        for placement in self.placements:
            target_path = input_dir / placement.relative_path
            existing = seen_targets.get(target_path)
            if existing is not None and existing != placement.source_path:
                raise ToolExecutionError(
                    "Native CellProfiler selected source universe has ambiguous "
                    f"target path {target_path!s}: {existing} and {placement.source_path}."
                )
            seen_targets[target_path] = placement.source_path
            target_path.parent.mkdir(parents=True, exist_ok=True)
            if placement.source_path in self.imported_metadata_paths:
                self._materialize_selected_imported_metadata_table(
                    placement.source_path,
                    target_path,
                )
            else:
                try:
                    target_path.symlink_to(placement.source_path)
                except OSError:
                    shutil.copy2(placement.source_path, target_path)
            projected_paths.append(target_path)
        return NativeCellProfilerSelectedSourceUniverse(
            tuple(projected_paths),
            placements=tuple(
                NativeCellProfilerSourcePlacement(target_path, placement.relative_path)
                for placement, target_path in zip(
                    self.placements, projected_paths, strict=True
                )
            ),
            imported_metadata_paths=tuple(
                target_path
                for placement, target_path in zip(
                    self.placements, projected_paths, strict=True
                )
                if placement.source_path in self.imported_metadata_paths
            ),
        )

    def _materialize_selected_imported_metadata_table(
        self,
        source_path: Path,
        target_path: Path,
    ) -> None:
        source_names = {path.name for path in self.source_paths}
        with source_path.open(newline="", encoding="utf-8") as source_handle:
            reader = csv.DictReader(source_handle)
            if reader.fieldnames is None:
                raise ToolExecutionError(
                    f"Imported metadata table {source_path} has no header row."
                )
            rows = [
                row
                for row in reader
                if self._metadata_row_references_selected_source(row, source_names)
            ]
        with target_path.open("w", newline="", encoding="utf-8") as target_handle:
            writer = csv.DictWriter(target_handle, fieldnames=reader.fieldnames)
            writer.writeheader()
            writer.writerows(rows)

    @staticmethod
    def _metadata_row_references_selected_source(
        row: Mapping[str, str],
        source_names: set[str],
    ) -> bool:
        filenames = tuple(
            str(value).strip()
            for key, value in row.items()
            if key.startswith("Image_FileName_") and value
        )
        if not filenames:
            return True
        return any(filename in source_names for filename in filenames)








@dataclass(frozen=True, slots=True)
class NativeCellProfilerImportedMetadataPlacementPlan:
    """Project CP imported metadata path columns into native input paths."""

    source_root: Path
    imported_metadata_tables: tuple[ImportedMetadataTable, ...]
    source_paths: tuple[Path, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "source_root", Path(self.source_root))
        object.__setattr__(
            self,
            "imported_metadata_tables",
            tuple(self.imported_metadata_tables),
        )
        object.__setattr__(
            self,
            "source_paths",
            tuple(Path(path) for path in self.source_paths),
        )

    def placements(self) -> tuple[NativeCellProfilerSourcePlacement, ...]:
        relative_paths_by_name = self.relative_paths_by_name()
        placements: list[NativeCellProfilerSourcePlacement] = []
        for source_path in self.source_paths:
            relative_path = relative_paths_by_name.get(
                source_path.name,
                Path(source_path.name),
            )
            placements.append(
                NativeCellProfilerSourcePlacement(source_path, relative_path)
            )
        return tuple(placements)

    def relative_paths_by_name(self) -> Mapping[str, Path]:
        relative_paths: dict[str, Path] = {}
        for table in self.imported_metadata_tables:
            table_path = self.imported_metadata_path(table)
            with table_path.open(newline="", encoding="utf-8") as handle:
                for row in csv.DictReader(handle):
                    for filename_key, filename in row.items():
                        if (
                            not filename_key.startswith("Image_FileName_")
                            or not filename
                        ):
                            continue
                        alias = filename_key.removeprefix("Image_FileName_")
                        path_name = row.get(f"Image_PathName_{alias}", "")
                        relative_path = (
                            Path(str(path_name).strip()) / str(filename).strip()
                        )
                        if relative_path.is_absolute():
                            relative_path = Path(relative_path.name)
                        existing = relative_paths.get(str(filename).strip())
                        if existing is not None and existing != relative_path:
                            raise ToolExecutionError(
                                "Native CellProfiler imported metadata gives "
                                f"ambiguous paths for {filename!r}: {existing} and "
                                f"{relative_path}."
                            )
                        relative_paths[str(filename).strip()] = relative_path
        return relative_paths

    def imported_metadata_path(self, table: ImportedMetadataTable) -> Path:
        if table.location is None:
            raise ValueError("Imported metadata tables require a location.")
        location = Path(table.location)
        if not location.is_absolute():
            raise ToolExecutionError(
                "Native CellProfiler requires imported metadata locations resolved by "
                f"the source-binding authority, got {table.location!r}."
            )
        if not location.is_file():
            raise ToolExecutionError(
                "Resolved imported metadata table does not exist for native "
                f"CellProfiler: {location}."
            )
        return location


class NativeCellProfilerInputDomainStrategy(ABC, metaclass=AutoRegisterMeta):
    """Prepare the native CellProfiler pipeline/input domain from typed source semantics."""

    __registry_key__ = "strategy_key"
    __skip_if_no_key__ = True
    strategy_key: ClassVar[NativeCellProfilerInputDomainStrategyKey | None] = None

    @classmethod
    def select_for(
        cls,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
    ) -> "NativeCellProfilerInputDomainStrategy":
        candidate_strategies = tuple(
            strategy_type() for strategy_type in cls.__registry__.values()
        )
        matching_strategies = tuple(
            strategy
            for strategy in candidate_strategies
            if strategy.accepts(request, source)
        )
        if len(matching_strategies) > 1:
            names = tuple(strategy.strategy_key for strategy in matching_strategies)
            raise ToolExecutionError(
                "Native CellProfiler input domain is ambiguous for "
                f"{source.path}: {names!r}."
            )
        if matching_strategies:
            return matching_strategies[0]
        return DefaultNativeCellProfilerInputDomainStrategy()

    @classmethod
    def select_for_request(
        cls,
        request: CellProfilerRunRequest,
    ) -> "NativeCellProfilerInputDomainStrategy":
        """Select the input-domain owner from one complete run request."""

        return cls.select_for(
            request,
            resolve_cppipe_source(request.cppipe_source),
        )

    @abstractmethod
    def accepts(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
    ) -> bool:
        """Return whether this strategy owns the source semantics."""

    @abstractmethod
    def prepare(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
        execution_cppipe_path: Path,
    ) -> NativeCellProfilerInputDomain:
        """Return the concrete native CellProfiler input domain."""

    def reference_scope_slugs(
        self,
        request: CellProfilerRunRequest,
    ) -> tuple[str, ...]:
        """Return native-reference scope suffixes owned by this input domain."""
        slug = request.image_set_reference_slug()
        return (slug,) if slug is not None else ()

    def accepts_reference_provenance(
        self,
        provenance: Mapping[str, object],
    ) -> bool:
        """Return whether provenance proves this exact input-domain strategy."""
        declared = provenance.get(
            NativeCellProfilerProvenanceField.INPUT_DOMAIN_STRATEGY
        )
        try:
            declared_strategy = NativeCellProfilerInputDomainStrategyKey(coerce_benchmark_str(declared))
        except (TypeError, ValueError):
            return False
        return declared_strategy is self.strategy_key


class SelectedWellNativeCellProfilerInputDomainStrategy(
    NativeCellProfilerInputDomainStrategy
):
    """Run native CellProfiler on wells selected by public pipeline config."""

    strategy_key = NativeCellProfilerInputDomainStrategyKey.SELECTED_WELLS

    def accepts(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
    ) -> bool:
        source_bindings = _cellprofiler_source_bindings(
            source,
            source_root=request.dataset_path,
        )
        return not source_bindings.is_empty and request._request_has_partition_filter()

    def prepare(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
        execution_cppipe_path: Path,
    ) -> NativeCellProfilerInputDomain:
        source_bindings = _cellprofiler_source_bindings(
            source,
            source_root=request.dataset_path,
        )
        workspace, filemanager = request._materialize_native_source_workspace(
            source_bindings,
            workspace_name="native_cellprofiler_selected_source_workspace",
        )
        selected_wells = request._selected_source_wells(workspace)
        selected_source_universe = (
            NativeCellProfilerSelectedSourceUniverse.from_workspace_wells(
                workspace,
                selected_wells,
                filemanager=filemanager,
                imported_metadata_tables=source_bindings.imported_metadata_tables,
            )
        )
        selected_paths = selected_source_universe.source_paths
        if not selected_paths:
            raise ToolExecutionError(
                f"Native CellProfiler selected no source files for wells {selected_wells!r}."
            )
        selected_cppipe_path = HeadlessCellProfilerPipelinePolicy.execution_path(
            execution_cppipe_path,
            request.output_dir,
            patches=(HeadlessCellProfilerPipelinePatch.TRUST_SELECTED_SOURCE_UNIVERSE,),
        )
        selected_cppipe_path = NativeCellProfilerImportedMetadataPipelinePatch(
            selected_source_universe.imported_metadata_paths
        ).execution_path(
            selected_cppipe_path,
            request.output_dir,
        )
        if source_bindings.image_plane_sources:
            embedded_strategy = (
                EmbeddedImagePlaneNativeCellProfilerInputDomainStrategy()
            )
            patched_cppipe_path = (
                embedded_strategy.rewrite_embedded_image_plane_sources(
                    selected_cppipe_path,
                    request.output_dir / "native_cellprofiler_headless",
                    tuple(embedded_strategy.file_uri(path) for path in selected_paths),
                )
            )
            input_dir = request.output_dir / "native_cellprofiler_empty_input"
            if input_dir.exists():
                shutil.rmtree(input_dir)
            input_dir.mkdir(parents=True, exist_ok=True)
            return NativeCellProfilerInputDomain(
                cppipe_path=patched_cppipe_path,
                input_dir=input_dir,
                source_universe=selected_source_universe,
                provenance={
                    NativeCellProfilerProvenanceField.INPUT_DOMAIN_STRATEGY: (
                        self.strategy_key
                    ),
                    NativeCellProfilerProvenanceField.SOURCE_WORKSPACE: str(
                        workspace.workspace_root
                    ),
                    NativeCellProfilerProvenanceField.SELECTED_WELLS: selected_wells,
                    NativeCellProfilerProvenanceField.SELECTED_SOURCE_FILE_COUNT: len(
                        selected_paths
                    ),
                    NativeCellProfilerProvenanceField.SELECTED_SOURCE_MODE: (
                        NativeCellProfilerSelectedSourceMode.EMBEDDED_IMAGE_PLANES
                    ),
                },
            )
        requires_flat_input_dir = bool(
            workspace.artifact_mappings or source_bindings.imported_metadata_tables
        )
        selected_input_dir = request.native_cell_profiler_scanner_safe_input_path_input_dir(source)
        file_list_path = None
        if requires_flat_input_dir:
            selected_source_universe = selected_source_universe.materialize_flat_input_dir(
                selected_input_dir
            )
        else:
            file_list_path = self._write_file_list(
                request.output_dir / "native_cellprofiler_file_list.txt",
                selected_paths,
            )
        return NativeCellProfilerInputDomain(
            cppipe_path=selected_cppipe_path,
            input_dir=(
                selected_input_dir if requires_flat_input_dir else request.dataset_path
            ),
            file_list_path=file_list_path,
            source_universe=selected_source_universe,
            provenance={
                NativeCellProfilerProvenanceField.INPUT_DOMAIN_STRATEGY: (
                    self.strategy_key
                ),
                NativeCellProfilerProvenanceField.SOURCE_WORKSPACE: str(
                    workspace.workspace_root
                ),
                NativeCellProfilerProvenanceField.SELECTED_WELLS: selected_wells,
                NativeCellProfilerProvenanceField.SELECTED_SOURCE_FILE_COUNT: len(
                    selected_paths
                ),
                NativeCellProfilerProvenanceField.SELECTED_SOURCE_MODE: (
                    NativeCellProfilerSelectedSourceMode.FILE_LIST
                ),
                NativeCellProfilerProvenanceField.SELECTED_SOURCE_FLATTENED: bool(
                    requires_flat_input_dir
                ),
                NativeCellProfilerProvenanceField.SELECTED_SOURCE_STAGING_ROOT: (
                    str(request.native_cell_profiler_scanner_safe_input_path_staging_root(source))
                    if requires_flat_input_dir
                    else None
                ),
            },
        )

    def _write_file_list(self, path: Path, selected_paths: tuple[Path, ...]) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        uris = tuple(
            EmbeddedImagePlaneNativeCellProfilerInputDomainStrategy.file_uri(
                source_path
            )
            for source_path in selected_paths
        )
        path.write_text("\n".join(uris) + "\n", encoding="utf-8")
        return path

    def reference_scope_slugs(
        self,
        request: CellProfilerRunRequest,
    ) -> tuple[str, ...]:
        partition_filter_slug = native_cellprofiler_partition_filter_scope_slug(
            request.global_config.partition_filter_config
        )
        return tuple(
            slug
            for slug in (
                partition_filter_slug,
                *super().reference_scope_slugs(request),
            )
            if slug is not None
        )


class EmbeddedImagePlaneNativeCellProfilerInputDomainStrategy(
    NativeCellProfilerInputDomainStrategy
):
    """Run embedded image-plane pipelines against a closed local source universe."""

    strategy_key = NativeCellProfilerInputDomainStrategyKey.EMBEDDED_IMAGE_PLANES

    def accepts(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
    ) -> bool:
        if request._request_has_partition_filter():
            return False
        return bool(
            _cellprofiler_source_bindings(
                source,
                source_root=request.dataset_path,
            ).image_plane_sources
        )

    def prepare(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
        execution_cppipe_path: Path,
    ) -> NativeCellProfilerInputDomain:
        source_bindings = _cellprofiler_source_bindings(
            source,
            source_root=request.dataset_path,
        )
        workspace, filemanager = request._materialize_native_source_workspace(
            source_bindings,
            workspace_name="native_cellprofiler_source_workspace",
        )
        source_paths = tuple(
            dict.fromkeys(
                NativeCellProfilerSelectedSourceUniverse._workspace_source_path(
                    workspace,
                    mapping,
                    filemanager,
                )
                for mapping in workspace.plane_mappings.values()
            )
        )
        source_paths = tuple(path for path in source_paths if path.is_file())
        patched_cppipe_path = self.rewrite_embedded_image_plane_sources(
            execution_cppipe_path,
            request.output_dir / "native_cellprofiler_headless",
            tuple(self.file_uri(path) for path in source_paths),
        )
        input_dir = request.output_dir / "native_cellprofiler_empty_input"
        if input_dir.exists():
            shutil.rmtree(input_dir)
        input_dir.mkdir(parents=True, exist_ok=True)
        return NativeCellProfilerInputDomain(
            cppipe_path=patched_cppipe_path,
            input_dir=input_dir,
            source_universe=NativeCellProfilerSelectedSourceUniverse(source_paths),
            provenance={
                NativeCellProfilerProvenanceField.INPUT_DOMAIN_STRATEGY: (
                    self.strategy_key
                ),
                NativeCellProfilerProvenanceField.SOURCE_WORKSPACE: str(
                    workspace.workspace_root
                ),
                NativeCellProfilerProvenanceField.SOURCE_PLANE_COUNT: len(source_paths),
            },
        )

    def rewrite_embedded_image_plane_sources(
        self,
        cppipe_path: Path,
        target_dir: Path,
        source_uris: tuple[str, ...],
    ) -> Path:
        source_text = cppipe_path.read_text(encoding="utf-8")
        lines = source_text.splitlines()
        if not source_uris:
            raise ToolExecutionError(
                "Embedded image-plane native input strategy requires at least one "
                "materialized source mapping."
            )
        patched_lines = self._replace_image_plane_rows(lines, source_uris)
        target_dir.mkdir(parents=True, exist_ok=True)
        patched_path = target_dir / cppipe_path.name
        patched_path.write_text("\n".join(patched_lines) + "\n", encoding="utf-8")
        return patched_path

    def _replace_image_plane_rows(
        self,
        lines: list[str],
        source_uris: tuple[str, ...],
    ) -> list[str]:
        parser = CPPipeParser()
        for index, line in enumerate(lines):
            version_match = parser.IMAGE_PLANE_DETAILS_PATTERN.match(line.strip())
            if version_match is None:
                continue
            count_line = line.replace(
                f'"PlaneCount":"{version_match.group("count")}"',
                f'"PlaneCount":"{len(source_uris)}"',
            )
            header_index = index + 1
            row_start = header_index + 1
            row_stop = row_start + int(version_match.group("count"))
            if header_index >= len(lines) or row_stop > len(lines):
                raise ToolExecutionError("Malformed embedded image-plane table.")
            header = self._csv_image_plane_row(lines[header_index])
            if header[:4] != ["URL", "Series", "Index", "Channel"]:
                raise ToolExecutionError(
                    f"Embedded image-plane table has unsupported header {header!r}."
                )
            replacement_rows = [f'"{source_uri}",,,' for source_uri in source_uris]
            return [
                *lines[:index],
                count_line,
                lines[header_index],
                *replacement_rows,
                *lines[row_stop:],
            ]
        raise ToolExecutionError(
            "Pipeline has no embedded image-plane table to rewrite."
        )

    @staticmethod
    def file_uri(path: Path) -> str:
        return "file://" + quote(str(path))

    def _csv_image_plane_row(self, line: str) -> list[str]:
        return next(csv.reader([line]))


class DefaultNativeCellProfilerInputDomainStrategy(
    NativeCellProfilerInputDomainStrategy
):
    """Run native CellProfiler against the visible dataset directory."""

    strategy_key = NativeCellProfilerInputDomainStrategyKey.DATASET_FOLDER

    def accepts(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
    ) -> bool:
        del request, source
        return False

    def prepare(
        self,
        request: CellProfilerRunRequest,
        source: CPPipeSourceResolution,
        execution_cppipe_path: Path,
    ) -> NativeCellProfilerInputDomain:
        del source
        source_paths = tuple(
            path for path in request.dataset_path.rglob("*") if path.is_file()
        )
        return NativeCellProfilerInputDomain(
            cppipe_path=execution_cppipe_path,
            input_dir=request.dataset_path,
            source_universe=NativeCellProfilerSelectedSourceUniverse(
                source_paths,
                placements=tuple(
                    NativeCellProfilerSourcePlacement(
                        path, path.relative_to(request.dataset_path)
                    )
                    for path in source_paths
                ),
            ),
            provenance={
                NativeCellProfilerProvenanceField.INPUT_DOMAIN_STRATEGY: (
                    self.strategy_key
                )
            },
        )


class CellProfilerAdapter(ToolAdapter):
    """Run a native CellProfiler `.cppipe` as the semantic reference tool."""

    name = "CellProfiler"

    def __init__(
        self,
        executable: str | Path | None = None,
        *,
        global_config: GlobalPipelineConfig | None = None,
    ) -> None:
        self.configured_executable = Path(executable) if executable is not None else None
        self.environment: Mapping[str, str] = os.environ
        self.repo_root: Path = Path(__file__).resolve().parent.parent.parent
        self.python_executable = Path(sys.executable)
        self.version = "unknown"
        self.global_config = global_config or GlobalPipelineConfig()

    def validate_installation(self) -> None:
        """Check that the CellProfiler command-line runner is available."""
        executable = self._cellprofiler_executable()
        try:
            result = subprocess.run(
                [str(executable), "--version"],
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
        except FileNotFoundError as exc:
            raise ToolNotInstalledError(
                f"CellProfiler executable not found: {executable}"
            ) from exc
        if result.returncode != 0:
            raise ToolExecutionError(
                "Failed to query CellProfiler version:\n" + _subprocess_output(result)
            )
        self.version = (result.stdout or result.stderr).strip() or "unknown"

    def run(
        self,
        dataset_path: Path,
        pipeline_name: str,
        pipeline_params: Mapping[str, BenchmarkParameterValue],
        metrics: Sequence[MetricCollector],
        output_dir: Path,
    ) -> BenchmarkResult:
        """Execute a native CellProfiler pipeline headlessly."""
        request = CellProfilerRunRequest.from_pipeline_params(
            dataset_path=Path(dataset_path).resolve(),
            pipeline_name=pipeline_name,
            pipeline_params=pipeline_params,
            metrics=self._validated_metric_collectors(metrics),
            output_dir=Path(output_dir).resolve(),
            global_config=self.global_config,
        )
        request.output_dir.mkdir(parents=True, exist_ok=True)
        phase_timing = PhaseTimingTrace(
            run_id=f"{request.dataset_id}:{request.pipeline_name}:native_cellprofiler",
            pipeline_name=request.pipeline_name,
            tool=self.name,
        )
        with phase_timing.phase(BenchmarkPhase.RESOLVE_SOURCE):
            source = resolve_cppipe_source(request.cppipe_source)
            execution_cppipe_path = HeadlessCellProfilerPipelinePolicy.execution_path(
                source.path,
                request.output_dir,
            )
            native_input_strategy = NativeCellProfilerInputDomainStrategy.select_for(
                request,
                source,
            )
            native_input_domain = native_input_strategy.prepare(
                request,
                source,
                execution_cppipe_path,
            )
        native_output_root = request.native_cellprofiler_output_root()
        if native_output_root.exists():
            shutil.rmtree(native_output_root)
        native_output_root.mkdir(parents=True, exist_ok=True)
        command = [
            str(self._cellprofiler_executable()),
            "-c",
            "-r",
            "-p",
            str(native_input_domain.cppipe_path),
            "-i",
            str(native_input_domain.input_dir),
            "-o",
            str(native_output_root),
        ]
        if request.first_image_set is not None:
            command.extend(("--first-image-set", str(request.first_image_set)))
        if request.last_image_set is not None:
            command.extend(("--last-image-set", str(request.last_image_set)))
        if native_input_domain.file_list_path is not None:
            command.extend(("--file-list", str(native_input_domain.file_list_path)))
        subprocess_env = {
            **environ,
            PYTHONHASHSEED_ENV: environ.get(
                PYTHONHASHSEED_ENV,
                DETERMINISTIC_PYTHONHASHSEED,
            ),
            NUMPY_DISABLED_CPU_FEATURES_ENV: (
                DETERMINISTIC_NUMPY_DISABLED_CPU_FEATURES
            ),
        }

        with ExitStack() as stack:
            for metric in request.metrics:
                stack.enter_context(metric)
            try:
                with phase_timing.phase(BenchmarkPhase.EXECUTE_NATIVE_CP):
                    result = subprocess.run(
                        command,
                        cwd=native_output_root,
                        env=subprocess_env,
                        capture_output=True,
                        text=True,
                        timeout=request.timeout_seconds,
                        check=False,
                    )
            except subprocess.TimeoutExpired as exc:
                raise ToolExecutionError(
                    "Native CellProfiler execution timed out "
                    f"after {request.timeout_seconds}s:\n" + " ".join(command)
                ) from exc
            except FileNotFoundError as exc:
                raise ToolNotInstalledError(
                    f"CellProfiler executable not found: {command[0]}"
                ) from exc
        if result.returncode != 0:
            raise ToolExecutionError(
                "Native CellProfiler execution failed:\n" + _subprocess_output(result)
            )

        with phase_timing.phase(BenchmarkPhase.SNAPSHOT_OUTPUTS):
            snapshot = RuntimeOutputSnapshot.from_output_root(native_output_root)
        provenance: dict[str, object] = {
            "cellprofiler_version": self.version,
            "pipeline_source": "native_cppipe",
            "cppipe_path": str(source.path),
            "execution_cppipe_path": str(native_input_domain.cppipe_path),
            "native_input_dir": str(native_input_domain.input_dir),
            "csv_output_count": len(snapshot.tables),
            "image_output_count": len(snapshot.images),
            "pythonhashseed": subprocess_env[PYTHONHASHSEED_ENV],
            NativeCellProfilerProvenanceField.NUMPY_DISABLED_CPU_FEATURES: (
                subprocess_env[NUMPY_DISABLED_CPU_FEATURES_ENV]
            ),
            "phase_timing_records": phase_timing.payloads(),
            **native_input_domain.provenance,
        }
        if request.first_image_set is not None:
            provenance[CELLPROFILER_FIRST_IMAGE_SET_PARAM] = request.first_image_set
        if request.last_image_set is not None:
            provenance[CELLPROFILER_LAST_IMAGE_SET_PARAM] = request.last_image_set
        if native_input_domain.file_list_path is not None:
            provenance[NativeCellProfilerProvenanceField.FILE_LIST_PATH] = str(
                native_input_domain.file_list_path
            )
        if source.reference_url is not None:
            provenance["cppipe_reference_url"] = source.reference_url
        typed_provenance = coerce_benchmark_provenance_map(provenance)
        _write_native_reference_success_marker(native_output_root, typed_provenance)
        return BenchmarkResult(
            tool_name=self.name,
            dataset_id=request.dataset_id,
            pipeline_name=request.pipeline_name,
            metrics={metric.name: metric.get_result() for metric in request.metrics},
            output_path=native_output_root,
            success=True,
            error_message=None,
            provenance=typed_provenance,
        )

    def _cellprofiler_executable(self) -> Path:
        return self.resolve()

    def _validated_metric_collectors(
        self,
        metrics: Sequence[object],
    ) -> tuple[MetricCollector, ...]:
        validated_metrics: list[MetricCollector] = []
        for metric in metrics:
            if not isinstance(metric, MetricCollector):
                raise ToolExecutionError(
                    f"Metric {metric} does not extend MetricCollector"
                )
            validated_metrics.append(metric)
        return tuple(validated_metrics)

    def resolve(self) -> Path:
        """Return the first executable path accepted by the discovery contract."""
        for candidate in self.candidates():
            discovered_path = candidate.discovered_path()
            if discovered_path is not None:
                return discovered_path
        raise ToolNotInstalledError(self._not_found_message())

    def candidates(self) -> tuple[CellProfilerExecutableCandidate, ...]:
        """Return executable candidates in precedence order."""
        candidates: list[CellProfilerExecutableCandidate] = []
        if self.configured_executable is not None:
            candidates.append(
                CellProfilerExecutableCandidate(
                    CellProfilerExecutableSource.CONFIGURED,
                    self.configured_executable,
                )
            )
        env_value = self.environment.get(CELLPROFILER_EXECUTABLE_ENV)
        if env_value:
            candidates.append(
                CellProfilerExecutableCandidate(
                    CellProfilerExecutableSource.ENVIRONMENT,
                    Path(os.path.expandvars(env_value)).expanduser(),
                )
            )
        path_executable = shutil.which("cellprofiler")
        if path_executable is not None:
            candidates.append(
                CellProfilerExecutableCandidate(
                    CellProfilerExecutableSource.PATH,
                    Path(path_executable),
                )
            )
        candidates.extend(
            CellProfilerExecutableCandidate(
                CellProfilerExecutableSource.CURRENT_PYTHON_ENVIRONMENT,
                path,
            )
            for path in self._current_environment_candidates()
        )
        candidates.extend(
            CellProfilerExecutableCandidate(
                CellProfilerExecutableSource.DECLARED_TOOL_ROOT,
                path,
            )
            for path in self._declared_tool_root_candidates()
        )
        candidates.extend(
            CellProfilerExecutableCandidate(
                CellProfilerExecutableSource.LOCAL_WORKSPACE_TOOL_ROOT,
                path,
            )
            for path in self._local_workspace_tool_root_candidates()
        )
        return tuple(candidates)


    def _current_environment_candidates(self) -> tuple[Path, ...]:
        scripts_dir = self.python_executable.parent
        return (
            scripts_dir / "cellprofiler",
            scripts_dir / "cellprofiler.exe",
        )

    def _declared_tool_root_candidates(self) -> tuple[Path, ...]:
        raw_roots = self.environment.get(OPENHCS_BENCHMARK_TOOL_ROOTS_ENV)
        if not raw_roots:
            return ()
        return tuple(
            candidate
            for root in raw_roots.split(os.pathsep)
            if root
            for candidate in self._tool_root_executable_candidates(
                Path(os.path.expandvars(root)).expanduser()
            )
        )

    def _local_workspace_tool_root_candidates(self) -> tuple[Path, ...]:
        roots = (self.repo_root, *self._workspace_sibling_roots())
        return tuple(
            candidate
            for root in roots
            for candidate in self._tool_root_executable_candidates(root)
        )

    def _workspace_sibling_roots(self) -> tuple[Path, ...]:
        workspace_root = self.repo_root.parent
        if not workspace_root.is_dir():
            return ()
        return tuple(
            candidate
            for candidate in sorted(workspace_root.iterdir())
            if candidate.is_dir() and candidate != self.repo_root
        )

    @staticmethod
    def _tool_root_executable_candidates(root: Path) -> tuple[Path, ...]:
        environment_roots = (
            root,
            root / ".venv-cellprofiler39",
            root / ".venv-cellprofiler",
            root / ".venv",
        )
        return tuple(
            executable_path
            for environment_root in environment_roots
            for executable_path in (
                environment_root / "bin" / "cellprofiler",
                environment_root / "Scripts" / "cellprofiler.exe",
            )
        )

    def _not_found_message(self) -> str:
        searched = "\n".join(f"- {candidate.path}" for candidate in self.candidates())
        return (
            "CellProfiler executable not configured and no local installation was "
            "discovered. Install CellProfiler in the current environment, expose it "
            "on PATH, pass an executable path, or set "
            f"{CELLPROFILER_EXECUTABLE_ENV} or {OPENHCS_BENCHMARK_TOOL_ROOTS_ENV}."
            f"\nSearched:\n{searched}"
        )


def _subprocess_output(result: subprocess.CompletedProcess[str]) -> str:
    stdout = (result.stdout or "").strip()
    stderr = (result.stderr or "").strip()
    return "\n".join(part for part in (stdout, stderr) if part)


def native_cellprofiler_partition_filter_scope_slug(
    partition_filter_config: PartitionFilterConfig,
) -> str | None:
    """Return a stable native-reference suffix for public well filtering."""
    partition_filter = partition_filter_config.partition_filter
    if partition_filter is None:
        return None
    if isinstance(partition_filter, int):
        filter_slug = f"first{partition_filter}"
    elif isinstance(partition_filter, str):
        filter_slug = _scope_slug_fragment(partition_filter)
    else:
        filter_slug = (
            "_".join(_scope_slug_fragment(value) for value in partition_filter) or "empty"
        )
    return f"wells_{partition_filter_config.partition_filter_mode.name}_{filter_slug}"


def native_cellprofiler_reference_scope_slugs(
    *,
    dataset_path: Path,
    pipeline_name: str,
    pipeline_params: Mapping[str, object],
    output_dir: Path,
    global_config: GlobalPipelineConfig,
) -> tuple[str, ...]:
    """Return native-reference scope suffixes from the selected input domain."""
    request = CellProfilerRunRequest.from_pipeline_params(
        dataset_path=Path(dataset_path),
        pipeline_name=pipeline_name,
        pipeline_params=pipeline_params,
        metrics=(),
        output_dir=Path(output_dir),
        global_config=global_config,
    )
    strategy = NativeCellProfilerInputDomainStrategy.select_for_request(request)
    return strategy.reference_scope_slugs(request)


def native_cellprofiler_reference_matches_scope(
    reference_output_dir: Path,
    *,
    dataset_path: Path,
    pipeline_name: str,
    pipeline_params: Mapping[str, object],
    output_dir: Path,
    global_config: GlobalPipelineConfig,
) -> bool:
    """Return whether a completed reference proves the selected input domain."""

    request = CellProfilerRunRequest.from_pipeline_params(
        dataset_path=Path(dataset_path),
        pipeline_name=pipeline_name,
        pipeline_params=pipeline_params,
        metrics=(),
        output_dir=Path(output_dir),
        global_config=global_config,
    )
    strategy = NativeCellProfilerInputDomainStrategy.select_for_request(request)
    return strategy.accepts_reference_provenance(
        native_cellprofiler_reference_provenance(reference_output_dir)
    )




def _optional_positive_int(value: object, parameter_name: str) -> int | None:
    if value is None:
        return None
    resolved_value = coerce_benchmark_int(value)
    if resolved_value <= 0:
        raise ValueError(f"{parameter_name} must be positive.")
    return resolved_value


def _alpha_slug(value: str) -> str:
    return "".join(chr(ord("a") + int(char, 16)) for char in value.lower())


def _scope_slug_fragment(value: object) -> str:
    return (
        "".join(
            character if character.isalnum() else "_"
            for character in str(value).strip()
        ).strip("_")
        or "empty"
    )


def _cellprofiler_source_bindings(
    source: CPPipeSourceResolution,
    *,
    source_root: Path,
) -> SourceBindingsConfig:
    _steps, pipeline_config = import_cellprofiler_pipeline(
        source.path,
        source_root=source_root,
    )
    source_bindings = source_bindings_defaults_to_base(
        pipeline_config.source_bindings_config
    ).resolved_imported_metadata_locations(
        source_root,
        portable_roots=(source.path.parent,),
    )
    return source_bindings




def _primary_workspace_wells(
    workspace: SourceBindingWorkspaceMaterialization,
) -> tuple[str, ...]:
    parser = SourceSchemaFilenameParser()
    workspace_paths = (
        *workspace.plane_mappings,
        *workspace.artifact_mappings,
    )
    return tuple(
        dict.fromkeys(
            NativeCellProfilerSelectedSourceUniverse._virtual_path_well(
                parser,
                virtual_path,
            )
            for virtual_path in workspace_paths
        )
    )






def native_cellprofiler_reference_is_complete(
    reference_output_dir: Path,
) -> bool:
    """Return whether a native reference has a registered completeness proof."""
    reference = Path(reference_output_dir)
    return any(
        strategy_type().is_complete(reference)
        for strategy_type in NativeCellProfilerReferenceCompletenessStrategy.__registry__.values()
    )


class NativeCellProfilerReferenceCompletenessStrategy(
    ABC,
    metaclass=AutoRegisterMeta,
):
    """Nominal proof that a native CellProfiler reference can be reused."""

    __registry_key__ = "proof_name"
    __skip_if_no_key__ = True
    proof_name: ClassVar[str | None] = None

    @abstractmethod
    def is_complete(
        self,
        reference_output_dir: Path,
    ) -> bool:
        """Return whether this proof accepts the reference directory."""


class NativeCellProfilerSuccessMarkerReferenceCompletenessStrategy(
    NativeCellProfilerReferenceCompletenessStrategy
):
    """Accept references explicitly marked by the native adapter."""

    proof_name = "success_marker"

    def is_complete(
        self,
        reference_output_dir: Path,
    ) -> bool:
        return (reference_output_dir / NATIVE_CELLPROFILER_SUCCESS_MARKER).is_file()


class NativeCellProfilerSemanticSnapshotReferenceCompletenessStrategy(
    NativeCellProfilerReferenceCompletenessStrategy
):
    """Accept references with loadable semantic output artifacts."""

    proof_name = "semantic_snapshot"

    def is_complete(
        self,
        reference_output_dir: Path,
    ) -> bool:
        if not reference_output_dir.exists():
            return False
        try:
            snapshot = RuntimeOutputSnapshot.from_output_root(reference_output_dir)
        except (OSError, ValueError):
            return False
        return bool(snapshot.tables or snapshot.images)


def native_cellprofiler_reference_provenance(
    reference_output_dir: Path,
) -> dict[str, BenchmarkProvenanceValue]:
    """Load successful native-reference provenance, if present."""
    marker = Path(reference_output_dir) / NATIVE_CELLPROFILER_SUCCESS_MARKER
    if not marker.is_file():
        return {}
    payload = json.loads(marker.read_text(encoding="utf-8"))
    if payload.get("schema_version") != NATIVE_CELLPROFILER_REFERENCE_SCHEMA_VERSION:
        return {}
    provenance = payload.get("provenance")
    return coerce_benchmark_provenance_map(provenance) if isinstance(provenance, dict) else {}


def _write_native_reference_success_marker(
    reference_output_dir: Path,
    provenance: BenchmarkProvenanceMap,
) -> None:
    marker = reference_output_dir / NATIVE_CELLPROFILER_SUCCESS_MARKER
    marker.write_text(
        json.dumps(
            {
                "schema_version": NATIVE_CELLPROFILER_REFERENCE_SCHEMA_VERSION,
                "provenance": provenance,
            },
            indent=2,
            sort_keys=True,
        ),
        encoding="utf-8",
    )
