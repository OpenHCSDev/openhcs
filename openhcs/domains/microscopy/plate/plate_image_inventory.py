"""Public plate image inventory and bounded sampling helpers."""

from __future__ import annotations


from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path

from arraypipe.dataset_sources.interfaces import ImageMetadataHandler
from arraypipe.dataset_sources.source import DatasetSource
from arraypipe.source.source_projection import SourceProjection
from arraypipe.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from arraypipe.source.source_workspace_projection_cache import WorkspaceSourceProjections
from arraypipe.source.workspace_path_lookup import VirtualWorkspacePathLookup
from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef

from python_introspect import JsonValue

import arraypipe.util.numpy_jsonable  # noqa: F401  (numpy values in to_jsonable)
from openhcs.domains.microscopy.plate.plate_file_inventory import PlateFileKind
from openhcs.domains.microscopy.plate.plate_image_records import (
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
from openhcs.domains.microscopy.plate.plate_result_file_inventory import PlateResultFileInventory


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
        source_dataset = handler.metadata_handler.at(plate_path).source_dataset()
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
        handler = orchestrator.source_handler
        if handler is None:
            orchestrator.initialize_source_handler()
            handler = orchestrator.source_handler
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
        source_dataset = handler.metadata_handler.at(plate_path).source_dataset()
        if source_dataset is not None:
            return cls.from_source_dataset(
                plate_path=plate_path,
                handler=handler,
                filemanager=filemanager,
                source_dataset=source_dataset,
            )
        metadata_handler = handler.metadata_handler
        if not isinstance(metadata_handler, ImageMetadataHandler):
            raise TypeError(
                f"Expected ImageMetadataHandler for {plate_path}, got {type(metadata_handler).__name__}"
            )
        image_files = tuple(
            str(image_file)
            for image_file in sorted(
                metadata_handler.at(plate_path).get_image_files(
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
        resolved_plate_path = projection.resolve_dataset_root(plate_path)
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
