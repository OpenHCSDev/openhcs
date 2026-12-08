"""Public plate image inventory and bounded sampling helpers."""

from __future__ import annotations


from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef

from openhcs.constants.constants import Backend
from openhcs.core.dataset_sources.interfaces import AnalysisResultDirectory
from openhcs.core.dataset_sources.source import DatasetSource
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.plate.plate_file_inventory import PlateFileKind
from openhcs.core.io.result_file_formats import ResultFileFormat
from openhcs.core.pipeline.path_planner import PathPlannerPathAuthority
from openhcs.core.plate.plate_image_records import (
    FILE_NAME_FIELD,
    PlateFileInventoryQueryResult,
    PlateFileRecord,
    PlateFileRecordAmbiguityError,
    PlateFileRecordNotFoundError,
    PlateImageRecord,
    PlateResultFileRecord,
    file_modified_label,
    file_size_label,
)
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from python_introspect import JsonValue

import openhcs.core.util.numpy_jsonable  # noqa: F401  (numpy values in to_jsonable)
from openhcs.core.source.source_workspace_projection_cache import WorkspaceSourceProjections
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.source.source_projection import SourceProjection


@dataclass(frozen=True)
class PlateImageInventory:
    """Inventory of plate images resolved through microscope metadata authority."""

    plate_path: Path
    records: tuple[PlateImageRecord, ...]

    @classmethod
    def from_read_only_handler(
        cls,
        *,
        plate_path: Path,
        handler: DatasetSource,
        filemanager: FileManager,
    ) -> PlateImageInventory:
        """Inventory the selected metadata owner, not a different source domain.

        Acquisition owners expose their exact physical dataset. Workspace owners
        retain the persisted projection. Neither path prepares or rewrites it.
        """

        handler.register_source_backends(filemanager)
        source_dataset = handler.metadata_handler.source_dataset(plate_path)
        if source_dataset is not None:
            return cls.from_source_dataset(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                source_dataset=source_dataset,
            )
        source_projection = cls._projection(
            plate_path, handler.metadata_handler, filemanager
        )
        if source_projection is not None:
            handler.register_workspace_backends(plate_path, filemanager)
            return cls.from_handler_with_projection(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                backend=handler.get_primary_backend(plate_path, filemanager),
                source_projection=source_projection,
            )
        return cls.from_handler_unprojected(
            plate_path=plate_path,
            handler=handler,
            filemanager=filemanager,
            backend=handler.get_primary_backend(plate_path, filemanager),
            all_subdirs=True,
        )

    @classmethod
    def from_orchestrator(
        cls,
        orchestrator: PipelineOrchestrator,
        *,
        all_subdirs: bool = True,
    ) -> PlateImageInventory:
        handler = orchestrator.microscope_handler
        if handler is None:
            orchestrator.initialize_microscope_handler()
            handler = orchestrator.microscope_handler
        if handler is None:
            return cls(plate_path=Path(orchestrator.dataset_root), records=())
        plate_path = Path(orchestrator.dataset_root)
        source_projection = cls._projection(
            plate_path,
            handler.metadata_handler,
            orchestrator.filemanager,
        )
        backend = handler.get_primary_backend(
            orchestrator.dataset_root,
            orchestrator.filemanager,
        )
        if source_projection is not None:
            return cls.from_handler_with_projection(
                plate_path=plate_path,
                handler=handler,
                filemanager=orchestrator.filemanager,
                backend=backend,
                source_projection=source_projection,
            )
        return cls.from_handler_unprojected(
            plate_path=plate_path,
            handler=handler,
            filemanager=orchestrator.filemanager,
            backend=backend,
            all_subdirs=all_subdirs,
        )

    @classmethod
    def from_handler_with_projection(
        cls,
        *,
        plate_path: Path,
        handler: DatasetSource,
        filemanager: FileManager,
        backend: str,
        source_projection: VirtualWorkspaceSourceProjection,
    ) -> PlateImageInventory:
        image_files = tuple(sorted(source_projection.relative_virtual_paths()))
        records = tuple(
            cls._record_with_projection(
                plate_path=plate_path,
                image_file=image_file,
                handler=handler,
                projection=source_projection,
                filemanager=filemanager,
                backend=backend,
            )
            for image_file in image_files
        )
        return cls(plate_path=plate_path, records=records)

    @classmethod
    def from_handler_unprojected(
        cls,
        *,
        plate_path: Path,
        handler: DatasetSource,
        filemanager: FileManager,
        backend: str,
        all_subdirs: bool = True,
    ) -> PlateImageInventory:
        source_dataset = handler.metadata_handler.source_dataset(plate_path)
        if source_dataset is not None:
            return cls.from_source_dataset(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                source_dataset=source_dataset,
            )
        image_files = tuple(
            str(image_file)
            for image_file in sorted(
                handler.metadata_handler.get_image_files(
                    plate_path,
                    all_subdirs=all_subdirs,
                )
            )
        )
        records = tuple(
            cls._record_unprojected(
                plate_path=plate_path,
                image_file=image_file,
                handler=handler,
                filemanager=filemanager,
                backend=backend,
            )
            for image_file in image_files
        )
        return cls(plate_path=plate_path, records=records)

    @classmethod
    def from_source_dataset(
        cls,
        *,
        plate_path: Path,
        handler: DatasetSource,
        filemanager: FileManager,
        source_dataset: SourcePlaneDataset,
    ) -> PlateImageInventory:
        """Expose the metadata owner's exact acquisition planes, without writes."""

        parser = handler.require_filename_parser(
            "Exact source datasets require a filename parser for inventory projection."
        )
        return cls(
            plate_path=plate_path,
            records=tuple(
                cls._record_from_source_candidate(
                    plate_path=plate_path,
                    candidate=candidate,
                    handler=handler,
                    parser=parser,
                    filemanager=filemanager,
                )
                for candidate in source_dataset.candidates
            ),
        )

    @staticmethod
    def _record_from_source_candidate(
        *,
        plate_path: Path,
        candidate: SourceCandidate,
        handler: DatasetSource,
        parser: FilenameParser,
        filemanager: FileManager,
    ) -> PlateImageRecord:
        address = candidate.declared_address
        if address is None:
            raise ValueError(
                f"Source candidate {candidate.relative_path!r} lacks an exact plane "
                "address for image inventory projection."
            )
        image_file = handler.construct_filename(
            parser.bind_declared_values(address.parsed_component_values())
        )
        return PlateImageInventory._build_record(
            plate_path=plate_path,
            image_file=image_file,
            full_virtual_path=str(plate_path / image_file),
            filemanager=filemanager,
            backend=candidate.source_ref.backend,
            source_ref=candidate.source_ref,
            resolved_metadata=dict(candidate.metadata),
            source_projection=None,
        )

    @staticmethod
    def _projection(
        plate_path: Path,
        metadata_handler: MetadataHandler,
        filemanager: FileManager,
    ) -> VirtualWorkspaceSourceProjection | None:
        return WorkspaceSourceProjections.from_dataset_metadata(
            dataset_root=plate_path,
            metadata_handler=metadata_handler,
            filemanager=filemanager,
        ).projection_if_available()

    @classmethod
    def _record_with_projection(
        cls,
        *,
        plate_path: Path,
        image_file: str,
        handler: DatasetSource,
        projection: VirtualWorkspaceSourceProjection,
        filemanager: FileManager,
        backend: str,
    ) -> PlateImageRecord:
        resolved_plate_path = projection.resolve_plate_path(plate_path)
        full_virtual_path = str(resolved_plate_path / image_file)
        lookup = VirtualWorkspacePathLookup.from_paths(
            image_file,
            full_virtual_path,
        )
        source_metadata = projection.source_metadata_for(lookup)
        resolved_metadata = (
            dict(source_metadata)
            if source_metadata is not None
            else cls._parsed_image_metadata(handler, image_file)
        )
        source_ref = projection.source_ref_for(lookup) or SourcePixelRef(
            backend=backend,
            backend_address=image_file,
        )
        return cls._build_record(
            plate_path=resolved_plate_path,
            image_file=image_file,
            full_virtual_path=full_virtual_path,
            filemanager=filemanager,
            backend=backend,
            source_ref=source_ref,
            resolved_metadata=resolved_metadata,
            source_projection=projection.source_projection_for(lookup),
        )

    @classmethod
    def _record_unprojected(
        cls,
        *,
        plate_path: Path,
        image_file: str,
        handler: DatasetSource,
        filemanager: FileManager,
        backend: str,
    ) -> PlateImageRecord:
        return cls._build_record(
            plate_path=plate_path,
            image_file=image_file,
            full_virtual_path=str(plate_path / image_file),
            filemanager=filemanager,
            backend=backend,
            source_ref=SourcePixelRef(backend=backend, backend_address=image_file),
            resolved_metadata=cls._parsed_image_metadata(handler, image_file),
            source_projection=None,
        )

    @staticmethod
    def _parsed_image_metadata(
        handler: DatasetSource,
        image_file: str,
    ) -> dict[str, JsonValue]:
        parsed = handler.parse_image_path(image_file)
        return {} if parsed is None else dict(parsed.wire_mapping())

    @staticmethod
    def _build_record(
        *,
        plate_path: Path,
        image_file: str,
        full_virtual_path: str,
        filemanager: FileManager,
        backend: str,
        source_ref: SourcePixelRef,
        resolved_metadata: Mapping[str, JsonValue],
        source_projection: SourceProjection | None,
    ) -> PlateImageRecord:
        source_path = str(
            filemanager.source_path(
                source_ref.backend_address,
                source_ref.backend,
                base_path=plate_path,
            )
        )
        metadata: dict[str, JsonValue] = {
            FILE_NAME_FIELD: image_file,
            "virtual_path": image_file,
            "full_virtual_path": full_virtual_path,
            "source_path": source_path,
            "type": "Image",
        }
        metadata.update(resolved_metadata)
        source_file = Path(source_path)
        metadata["size"] = file_size_label(source_file)
        metadata["modified"] = file_modified_label(source_file)
        return PlateImageRecord(
            virtual_path=image_file,
            full_virtual_path=full_virtual_path,
            backend=backend,
            source_path=source_path,
            metadata=metadata,
            source_ref=source_ref,
            source_projection=source_projection,
        )

    def require_record(self, image_path: str) -> PlateImageRecord:
        """Return the uniquely matching image record for a virtual or source path."""
        exact_matches = tuple(
            record
            for record in self.records
            if image_path
            in {
                record.virtual_path,
                record.full_virtual_path,
                record.source_path,
            }
        )
        if len(exact_matches) == 1:
            return exact_matches[0]
        if len(exact_matches) > 1:
            raise ValueError(f"Image path {image_path!r} matched multiple records.")

        basename_matches = tuple(
            record
            for record in self.records
            if Path(record.virtual_path).name == image_path
            or Path(record.source_path).name == image_path
        )
        if len(basename_matches) == 1:
            return basename_matches[0]
        if len(basename_matches) > 1:
            raise ValueError(f"Image basename {image_path!r} is ambiguous.")
        raise ValueError(f"Image path {image_path!r} was not found in the plate.")


@dataclass(frozen=True)
class PlateResultFileInventory:
    """Inventory of plate analysis artifacts resolved through metadata authority."""

    plate_path: Path
    records: tuple[PlateResultFileRecord, ...]
    scanned_file_count: int = 0

    @classmethod
    def from_orchestrator(
        cls,
        orchestrator: PipelineOrchestrator,
    ) -> PlateResultFileInventory:
        plate_path = Path(orchestrator.dataset_root)
        handler = orchestrator.microscope_handler
        if handler is None:
            return cls.from_configured_output_root(
                plate_path=plate_path,
                path_config=orchestrator.get_effective_config().path_planning_config,
            )
        return cls.from_handler_and_configured_output_root(
            plate_path=plate_path,
            metadata_handler=handler.metadata_handler,
            parser=handler.parser,
            path_config=orchestrator.get_effective_config().path_planning_config,
        )

    @classmethod
    def from_handler_and_configured_output_root(
        cls,
        *,
        plate_path: Path,
        metadata_handler: MetadataHandler,
        parser: FilenameParser | None,
        path_config,
    ) -> PlateResultFileInventory:
        """Read handler-declared artifacts plus the configured OpenHCS output root."""
        handler_inventory = cls.from_directories(
            plate_path=plate_path,
            result_directories=metadata_handler.analysis_result_directories(plate_path),
            parser=parser,
        )
        direct_output_inventory = cls.from_configured_output_root(
            plate_path=plate_path,
            path_config=path_config,
            parser=parser,
        )
        source_output_inventory = cls.from_configured_source_output_root(
            plate_path=plate_path,
            path_config=path_config,
            parser=parser,
        )
        return cls._merged(
            plate_path=plate_path,
            inventories=(
                handler_inventory,
                direct_output_inventory,
                source_output_inventory,
            ),
        )

    @classmethod
    def from_configured_source_output_root(
        cls,
        *,
        plate_path: Path,
        path_config,
        parser: FilenameParser | None = None,
    ) -> PlateResultFileInventory:
        """Read artifacts from the output plate planned for a source plate."""
        output_dataset_root = PathPlannerPathAuthority.build_output_dataset_root(
            plate_path,
            path_config,
        )
        return cls.from_configured_output_root(
            plate_path=output_dataset_root,
            path_config=path_config,
            parser=parser,
        )

    @classmethod
    def configured_output_result_directory(
        cls,
        *,
        plate_path: Path,
        path_config,
    ) -> AnalysisResultDirectory | None:
        """Return the result directory for an already-built OpenHCS output root, if present."""
        if not path_config.sub_dir:
            return None
        result_path = PathPlannerPathAuthority.analysis_results_dir_for(
            plate_path / path_config.sub_dir,
        )
        if not result_path.is_dir():
            return None

        return AnalysisResultDirectory(
            subdirectory_name=path_config.sub_dir,
            path=result_path,
        )

    @staticmethod
    def _merged(
        *,
        plate_path: Path,
        inventories: tuple[PlateResultFileInventory, ...],
    ) -> PlateResultFileInventory:
        records_by_path: dict[str, PlateResultFileRecord] = {}
        scanned_file_count = 0
        for inventory in inventories:
            scanned_file_count += inventory.scanned_file_count
            # The handler's declared inventory precedes path-only projections.
            # Do not discard its typed source binding on duplicate discovery.
            for record in inventory.records:
                records_by_path.setdefault(record.full_path, record)
        return PlateResultFileInventory(
            plate_path=plate_path,
            records=tuple(
                sorted(
                    records_by_path.values(), key=lambda record: record.relative_path
                )
            ),
            scanned_file_count=scanned_file_count,
        )

    @classmethod
    def from_directories(
        cls,
        *,
        plate_path: Path,
        result_directories: tuple[AnalysisResultDirectory, ...],
        parser: FilenameParser | None,
    ) -> PlateResultFileInventory:
        records: list[PlateResultFileRecord] = []
        scanned_file_count = 0
        for result_directory in result_directories:
            directory_records, directory_count = cls._records_from_directory(
                plate_path=plate_path,
                result_directory=result_directory,
                parser=parser,
            )
            records.extend(directory_records)
            scanned_file_count += directory_count
        return cls(
            plate_path=plate_path,
            records=tuple(sorted(records, key=lambda record: record.relative_path)),
            scanned_file_count=scanned_file_count,
        )

    @classmethod
    def from_handler(
        cls,
        *,
        plate_path: Path,
        metadata_handler: MetadataHandler,
        parser: FilenameParser | None,
    ) -> PlateResultFileInventory:
        return cls.from_directories(
            plate_path=plate_path,
            result_directories=metadata_handler.analysis_result_directories(plate_path),
            parser=parser,
        )

    @classmethod
    def from_configured_output_root(
        cls,
        *,
        plate_path: Path,
        path_config,
        parser: FilenameParser | None = None,
    ) -> PlateResultFileInventory:
        """Read artifacts from the output-root layout declared by path planning."""
        if not path_config.sub_dir:
            return cls(plate_path=plate_path, records=())
        result_directory = cls.configured_output_result_directory(
            plate_path=plate_path,
            path_config=path_config,
        )
        if result_directory is None:
            return cls(plate_path=plate_path, records=())
        return cls.from_directories(
            plate_path=plate_path,
            result_directories=(result_directory,),
            parser=parser,
        )

    @classmethod
    def _records_from_directory(
        cls,
        *,
        plate_path: Path,
        result_directory: AnalysisResultDirectory,
        parser: FilenameParser | None,
    ) -> tuple[tuple[PlateResultFileRecord, ...], int]:
        inventory = cls.from_directory_files(
            plate_path=plate_path,
            result_directory=result_directory,
            file_paths=(
                path for path in result_directory.path.rglob("*") if path.is_file()
            ),
            parser=parser,
        )
        return inventory.records, inventory.scanned_file_count

    @classmethod
    def from_directory_files(
        cls,
        *,
        plate_path: Path,
        result_directory: AnalysisResultDirectory,
        file_paths: Iterable[Path],
        parser: FilenameParser | None = None,
    ) -> PlateResultFileInventory:
        """Project exact directory files admitted by a caller's read authority.

        This is also the shared record builder for handler-declared directories.
        Without a parser, paths identify files only, not acquisition components.
        """
        records: list[PlateResultFileRecord] = []
        scanned_file_count = 0
        for file_path in sorted(file_paths):
            scanned_file_count += 1
            file_format = cls._result_file_format(file_path)
            if file_format is None:
                continue
            relative_path = file_path.relative_to(plate_path)
            projection = result_directory.source_binding_for(
                str(relative_path), str(file_path)
            )
            metadata: dict[str, JsonValue] = {
                FILE_NAME_FIELD: str(relative_path),
                "type": file_format.name,
                "size": file_size_label(file_path),
                "modified": file_modified_label(file_path),
                "result_subdirectory": result_directory.subdirectory_name,
                "full_path": str(file_path),
            }
            if projection is not None:
                metadata.update(projection.source_metadata)
            elif parser is not None:
                parsed = parser.parse_filename(file_path.name)
                if parsed:
                    metadata.update(parsed.wire_mapping())
            records.append(
                PlateResultFileRecord(
                    relative_path=str(relative_path),
                    full_path=str(file_path),
                    file_format=file_format,
                    metadata=metadata,
                    source_projection=projection,
                    source_ref=(
                        projection.ref
                        if projection is not None
                        else (
                            SourcePixelRef(
                                backend=Backend.DISK.value,
                                backend_address=str(file_path),
                            )
                            if ImageFileFormat.is_image_path(file_path)
                            else None
                        )
                    ),
                )
            )
        return cls(
            plate_path=plate_path,
            records=tuple(records),
            scanned_file_count=scanned_file_count,
        )

    @staticmethod
    def _result_file_format(file_path: Path) -> type[ResultFileFormat] | None:
        if ImageFileFormat.is_image_path(file_path):
            return ImageFileFormat.require_path(file_path).browser_file_format
        return ResultFileFormat.for_suffix_of(file_path)


@dataclass(frozen=True)
class PlateFileInventory:
    """Unified plate file inventory shared by UI and agent services."""

    plate_path: Path
    image_records: tuple[PlateImageRecord, ...]
    result_records: tuple[PlateResultFileRecord, ...]
    scanned_result_file_count: int = 0

    @classmethod
    def from_orchestrator(
        cls,
        orchestrator: PipelineOrchestrator,
        *,
        all_subdirs: bool = True,
    ) -> PlateFileInventory:
        image_inventory = PlateImageInventory.from_orchestrator(
            orchestrator,
            all_subdirs=all_subdirs,
        )
        result_inventory = PlateResultFileInventory.from_orchestrator(orchestrator)
        return cls.from_inventories(image_inventory, result_inventory)

    @classmethod
    def from_handler(
        cls,
        *,
        plate_path: Path,
        handler: DatasetSource,
        filemanager: FileManager,
        backend: str,
        path_config=None,
        all_subdirs: bool = True,
    ) -> PlateFileInventory:
        """Build the same file inventory shape when only a handler is available."""
        source_projection = PlateImageInventory._projection(
            plate_path,
            handler.metadata_handler,
            filemanager,
        )
        image_inventory = (
            PlateImageInventory.from_handler_with_projection(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                backend=backend,
                source_projection=source_projection,
            )
            if source_projection is not None
            else PlateImageInventory.from_handler_unprojected(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                backend=backend,
                all_subdirs=all_subdirs,
            )
        )
        if path_config is None:
            result_inventory = PlateResultFileInventory.from_handler(
                plate_path=plate_path,
                metadata_handler=handler.metadata_handler,
                parser=handler.parser,
            )
        else:
            result_inventory = (
                PlateResultFileInventory.from_handler_and_configured_output_root(
                    plate_path=plate_path,
                    metadata_handler=handler.metadata_handler,
                    parser=handler.parser,
                    path_config=path_config,
                )
            )
        return cls.from_inventories(image_inventory, result_inventory)

    @classmethod
    def from_inventories(
        cls,
        image_inventory: PlateImageInventory,
        result_inventory: PlateResultFileInventory,
    ) -> PlateFileInventory:
        """Project image and result inventories into the unified file shape."""
        return cls(
            plate_path=image_inventory.plate_path,
            image_records=image_inventory.records,
            result_records=result_inventory.records,
            scanned_result_file_count=result_inventory.scanned_file_count,
        )

    @property
    def image_inventory(self) -> PlateImageInventory:
        return PlateImageInventory(
            plate_path=self.plate_path,
            records=self.image_records,
        )

    @property
    def result_inventory(self) -> PlateResultFileInventory:
        return PlateResultFileInventory(
            plate_path=self.plate_path,
            records=self.result_records,
            scanned_file_count=self.scanned_result_file_count,
        )

    def file_records(
        self,
        *,
        kinds: tuple[PlateFileKind, ...] = (),
    ) -> tuple[PlateFileRecord, ...]:
        """Return images and result artifacts in a common query shape."""
        records = (
            *(PlateFileRecord.from_image(record) for record in self.image_records),
            *(PlateFileRecord.from_result(record) for record in self.result_records),
        )
        if not kinds:
            return records
        return tuple(record for record in records if record.kind in kinds)

    def query_files(
        self,
        query: PlateFileInventoryQuery,
    ) -> PlateFileInventoryQueryResult:
        """Return a bounded file query over image and result records."""
        normalized = query.normalized()
        matched = tuple(
            record
            for record in self.file_records(kinds=normalized.kinds)
            if record.matches(normalized)
        )
        start = normalized.offset
        stop = start + normalized.limit
        records = matched[start:stop] if normalized.limit else ()
        return PlateFileInventoryQueryResult(
            records=records,
            total_count=len(matched),
            offset=start,
            limit=normalized.limit,
            truncated_count=max(0, len(matched) - start - len(records)),
        )

    def require_image_record(self, image_path: str) -> PlateImageRecord:
        """Return a uniquely matching image record from this file inventory."""
        return self.image_inventory.require_record(image_path)

    def require_file_record(
        self,
        file_path: str,
        *,
        kinds: tuple[PlateFileKind, ...] = (),
    ) -> PlateFileRecord:
        """Return a uniquely matching image or result record from this inventory."""
        records = self.file_records(kinds=kinds)
        try:
            return self._require_file_record_from(file_path, records)
        except PlateFileRecordNotFoundError as exc:
            if not kinds:
                raise
            unfiltered_record = self._require_file_record_from(
                file_path,
                self.file_records(),
            )
            requested = ", ".join(kind.value for kind in kinds)
            raise ValueError(
                f"File path {file_path!r} exists as kind "
                f"{unfiltered_record.kind.value!r}, but is excluded by the "
                f"requested kind filter ({requested})."
            ) from exc

    def require_stream_record(
        self,
        file_path: str,
        *,
        kinds: tuple[PlateFileKind, ...] = (),
    ) -> PlateFileRecord:
        """Resolve one viewer-stream record by its declared streaming address.

        A physical image may be projected both as a metadata-bearing image and
        as a result artifact.  Those semantic records remain visible to general
        inventory queries, while an explicit streaming address selects the one
        that declares that exact address for streaming.
        """
        try:
            return self.require_file_record(file_path, kinds=kinds)
        except PlateFileRecordAmbiguityError as exc:
            direct_stream_matches = tuple(
                record for record in exc.records if record.streamable_path == file_path
            )
            if len(direct_stream_matches) == 1:
                return direct_stream_matches[0]
            raise

    @staticmethod
    def _require_file_record_from(
        file_path: str,
        records: tuple[PlateFileRecord, ...],
    ) -> PlateFileRecord:
        """Resolve one path from an already selected record collection."""
        exact_matches = tuple(
            record
            for record in records
            if file_path
            in {
                value
                for value in (
                    record.key,
                    record.virtual_path,
                    record.full_virtual_path,
                    record.source_path,
                    record.relative_path,
                    record.full_path,
                )
                if value is not None
            }
        )
        if len(exact_matches) == 1:
            return exact_matches[0]
        if len(exact_matches) > 1:
            raise PlateFileRecordAmbiguityError(
                file_path,
                exact_matches,
                matched_basename=False,
            )

        basename_matches = tuple(
            record
            for record in records
            if any(
                Path(value).name == file_path
                for value in (
                    record.key,
                    record.virtual_path,
                    record.full_virtual_path,
                    record.source_path,
                    record.relative_path,
                    record.full_path,
                )
                if value is not None
            )
        )
        if len(basename_matches) == 1:
            return basename_matches[0]
        if len(basename_matches) > 1:
            raise PlateFileRecordAmbiguityError(
                file_path,
                basename_matches,
                matched_basename=True,
            )
        raise PlateFileRecordNotFoundError(
            f"File path {file_path!r} was not found in the plate."
        )
