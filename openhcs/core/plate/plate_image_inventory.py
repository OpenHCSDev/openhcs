"""Public plate image inventory and bounded sampling helpers."""

from __future__ import annotations


import csv
import zipfile
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import asdict, dataclass, field, is_dataclass
from datetime import datetime
from pathlib import Path

import numpy as np
from polystore.base import ImageSamplingRequest, ImageSamplingResult
from polystore.filemanager import FileManager
from polystore.roi import ROI, ROIShape, load_rois_from_zip
from polystore.virtual_workspace import SourcePixelRef

from openhcs.constants.constants import Backend
from openhcs.core.dataset_sources.interfaces import AnalysisResultDirectory
from openhcs.core.dataset_sources.source import DatasetSource
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.plate.plate_file_inventory import PlateFileKind
from openhcs.core.io.result_file_formats import (
    ResultFileFormat,
    ResultFilePreviewReader,
)
from openhcs.core.pipeline.path_planner import PathPlannerPathAuthority
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspaceSourceProjection,
    WorkspaceSourceProjections,
)
from python_introspect import JsonValue, to_jsonable

import openhcs.core.util.numpy_jsonable  # noqa: F401  (numpy values in to_jsonable)
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.source.source_projection import SourceProjection

JsonLike = str | int | float | bool | None


FILE_NAME_FIELD = "filename"
"""Metadata field of every file record that holds the name a file table shows."""


@dataclass(frozen=True, kw_only=True)
class MetadataSourceRefMixin:
    """Shared metadata, source_ref, source_projection declarations."""

    metadata: Mapping[str, JsonValue] = field(default_factory=dict)
    source_ref: SourcePixelRef | None = None
    source_projection: SourceProjection | None = None


@dataclass(frozen=True, kw_only=True)
class PlateVirtualPathFieldsMixin:
    """Shared required virtual and physical source paths for plate image records."""

    virtual_path: str
    full_virtual_path: str
    source_path: str


@dataclass(frozen=True, kw_only=True)
class OptionalPlateVirtualPathFieldsMixin:
    """Shared optional virtual and physical source paths for plate file records."""

    virtual_path: str | None = None
    full_virtual_path: str | None = None
    source_path: str | None = None


@dataclass(frozen=True, kw_only=True)
class PlateFileRecordIdentityMixin(OptionalPlateVirtualPathFieldsMixin):
    """Shared identity and path declarations for unified plate file records."""

    kind: PlateFileKind
    key: str
    relative_path: str | None = None
    full_path: str | None = None


@dataclass(frozen=True, kw_only=True)
class PlateImageRecord(PlateVirtualPathFieldsMixin, MetadataSourceRefMixin):
    """One image exposed by a plate, including virtual and physical identity."""

    backend: str

    @property
    def source_path_obj(self) -> Path:
        return Path(self.source_path)

    @property
    def size_bytes(self) -> int | None:
        source_path = self.source_path_obj
        if not source_path.exists():
            return None
        return source_path.stat().st_size

    def sample(
        self,
        filemanager: FileManager,
        *,
        plate_path: Path,
        request: ImageSamplingRequest,
    ) -> ImageSamplingResult:
        """Sample this record through its exact source reference when available."""

        if self.source_ref is not None:
            return filemanager.sample_source_ref(
                self.source_ref,
                base_path=plate_path,
                request=request,
            )
        return filemanager.sample(self.full_virtual_path, self.backend, request)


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


@dataclass(frozen=True, kw_only=True)
class PlateResultFileRecord(MetadataSourceRefMixin):
    """One analysis result artifact exposed by a plate metadata handler."""

    relative_path: str
    full_path: str
    file_format: type[ResultFileFormat]

    @property
    def full_path_obj(self) -> Path:
        return Path(self.full_path)


@dataclass(frozen=True, kw_only=True)
class PlateFileRecord(PlateFileRecordIdentityMixin, MetadataSourceRefMixin):
    """Unified file record shape shared by browser and agent projections."""

    file_format: type[ResultFileFormat] | None = None

    def require_image_source_ref(self) -> SourcePixelRef:
        """Return the inventory-authored source for an admitted native image."""
        if self.streamable_image_path is None or self.source_ref is None:
            raise ValueError("Streamable image requires an inventory source reference.")
        return self.source_ref

    def result_file_target(self) -> tuple[type[ResultFileFormat], Path] | None:
        """Return ``(file_format, full_path)`` when this record addresses a browsable result file."""
        if self.file_format is None or self.full_path is None:
            return None
        return (self.file_format, Path(self.full_path))

    @property
    def streamable_image_path(self) -> str | None:
        """Expose ordinary images and registered native image secondaries."""
        return self.kind.streamable_image_path(
            key=self.key,
            full_path=self.full_path,
            is_image_path=ImageFileFormat.is_image_path,
            require_image_path=ImageFileFormat.require_path,
        )

    @property
    def streamable_roi_path(self) -> str | None:
        """Expose ROI artifacts through their declared result format."""
        return self.kind.streamable_roi_path(
            key=self.key,
            full_path=self.full_path,
            roi_stream_path=self.file_format.roi_stream_path,
        )

    @property
    def streamable_path(self) -> str | None:
        """Return the exact address this record declares for viewer streaming."""
        return self.streamable_image_path or self.streamable_roi_path

    @classmethod
    def from_image(cls, record: PlateImageRecord) -> PlateFileRecord:
        return cls(
            kind=PlateFileKind.IMAGE,
            key=record.virtual_path,
            metadata=record.metadata,
            virtual_path=record.virtual_path,
            full_virtual_path=record.full_virtual_path,
            source_path=record.source_path,
            source_ref=record.source_ref,
            source_projection=record.source_projection,
        )

    @classmethod
    def from_result(cls, record: PlateResultFileRecord) -> PlateFileRecord:
        return cls(
            kind=PlateFileKind.RESULT,
            key=record.relative_path,
            metadata=record.metadata,
            relative_path=record.relative_path,
            full_path=record.full_path,
            file_format=record.file_format,
            source_ref=record.source_ref,
            source_projection=record.source_projection,
        )

    def matches(self, query: PlateFileInventoryQuery) -> bool:
        if query.kinds and self.kind not in query.kinds:
            return False
        if not query.matches_paths(
            (
                self.key,
                self.virtual_path,
                self.full_virtual_path,
                self.source_path,
                self.relative_path,
                self.full_path,
            )
        ):
            return False
        return query.component_filters.matches(self.metadata)

    def for_record_inventory_source_projection(self, image_path, builder, projections) -> None:
        """Handle record presence for PlateStreamingService._inventory_source_projection."""
        if self.source_ref is None:
            return
        builder.record_workspace_source_path(image_path, self.source_ref)
        if self.metadata:
            builder.record_source_metadata(image_path, self.metadata)
        if self.source_projection is not None:
            projections[image_path] = self.source_projection

    def as_result_file_record(self) -> PlateResultFileRecord | None:
        """Project this record into a previewable result file when complete."""
        if (
            self.relative_path is None
            or self.full_path is None
            or self.file_format is None
        ):
            return None
        return self.kind.result_file_record(
            relative_path=self.relative_path,
            full_path=self.full_path,
            file_format=self.file_format,
            metadata=self.metadata,
            record_cls=PlateResultFileRecord,
        )

    def as_streamable_record_tuple(self) -> tuple[PlateFileRecord, ...]:
        """Return ``(self,)`` when this record carries a streamable image path."""
        return () if self.streamable_image_path is None else (self,)

    def for_record_stream_files(self) -> bool:
        """Handle record presence for PlateStreamingService.stream_files."""
        return self.streamable_roi_path is not None


@dataclass(frozen=True)
class PlateFileInventoryQueryResult:
    """Bounded query result for unified plate file records."""

    records: tuple[PlateFileRecord, ...]
    total_count: int
    offset: int
    limit: int
    truncated_count: int


@dataclass(frozen=True)
class PlateResultFilePreview:
    """Bounded preview for agent-facing result artifacts."""

    text_lines: tuple[str, ...] = ()
    csv_columns: tuple[str, ...] = ()
    csv_rows: tuple[Mapping[str, str], ...] = ()
    roi_count: int | None = None
    roi_member_count: int | None = None
    roi_duplicate_member_count: int | None = None
    roi_area_min: float | None = None
    roi_area_max: float | None = None
    roi_area_mean: float | None = None
    roi_examples: tuple[Mapping[str, JsonValue], ...] = ()
    truncated: bool = False
    omitted_reason: str | None = None


class PlateResultFilePreviewReader(ResultFilePreviewReader):
    """Read bounded previews for analysis result files."""

    DEFAULT_MAX_LINES = 8
    DEFAULT_MAX_BYTES = 64 * 1024

    @classmethod
    def preview(
        cls,
        record: PlateResultFileRecord,
        *,
        max_lines: int = DEFAULT_MAX_LINES,
        max_bytes: int = DEFAULT_MAX_BYTES,
    ) -> PlateResultFilePreview | None:
        return record.file_format.preview(
            cls, record, max_lines=max_lines, max_bytes=max_bytes
        )

    @staticmethod
    def _unreadable_preview(path: Path, max_bytes: int) -> PlateResultFilePreview | None:
        """Return the preview that says why the file is not read, if it is not."""
        if not path.exists():
            return PlateResultFilePreview(omitted_reason="file does not exist")
        if path.stat().st_size > max_bytes:
            return PlateResultFilePreview(
                omitted_reason=f"file exceeds max preview bytes ({max_bytes})"
            )
        return None

    @classmethod
    def text_preview(
        cls,
        record: PlateResultFileRecord,
        *,
        max_lines: int,
        max_bytes: int,
    ) -> PlateResultFilePreview:
        path = record.full_path_obj
        unreadable = cls._unreadable_preview(path, max_bytes)
        if unreadable is not None:
            return unreadable
        lines, truncated = cls._text_lines(path, max_lines=max_lines)
        return PlateResultFilePreview(text_lines=lines, truncated=truncated)

    @classmethod
    def csv_preview(
        cls,
        record: PlateResultFileRecord,
        *,
        max_lines: int,
        max_bytes: int,
    ) -> PlateResultFilePreview:
        path = record.full_path_obj
        unreadable = cls._unreadable_preview(path, max_bytes)
        if unreadable is not None:
            return unreadable
        lines, truncated = cls._text_lines(path, max_lines=max_lines)
        columns, rows = cls._csv_table_from_path(path, max_rows=max_lines)
        return PlateResultFilePreview(
            text_lines=lines,
            csv_columns=columns,
            csv_rows=rows,
            truncated=truncated,
        )

    @classmethod
    def roi_preview(
        cls,
        record: PlateResultFileRecord,
        *,
        max_examples: int,
        max_bytes: int,
    ) -> PlateResultFilePreview:
        path = record.full_path_obj
        if not path.exists():
            return PlateResultFilePreview(omitted_reason="file does not exist")
        if path.stat().st_size > max_bytes:
            return PlateResultFilePreview(
                omitted_reason=f"file exceeds max preview bytes ({max_bytes})"
            )
        try:
            rois = load_rois_from_zip(path)
        except (OSError, ValueError, TypeError, KeyError, RuntimeError, zipfile.BadZipFile) as exc:
            return PlateResultFilePreview(
                omitted_reason=f"ROI preview failed: {type(exc).__name__}: {exc}"
            )

        bounded_examples = max(0, max_examples)
        semantic_rois = cls._semantic_rois(rois)
        areas = tuple(
            float(area)
            for roi in semantic_rois
            if isinstance((area := roi.metadata.get("area")), int | float)
        )
        return PlateResultFilePreview(
            roi_count=len(semantic_rois),
            roi_member_count=len(rois),
            roi_duplicate_member_count=max(0, len(rois) - len(semantic_rois)),
            roi_area_min=min(areas) if areas else None,
            roi_area_max=max(areas) if areas else None,
            roi_area_mean=(sum(areas) / len(areas)) if areas else None,
            roi_examples=tuple(
                cls._roi_example(roi) for roi in semantic_rois[:bounded_examples]
            ),
            truncated=len(semantic_rois) > bounded_examples,
        )

    @classmethod
    def _semantic_rois(cls, rois: Sequence[ROI]) -> tuple[ROI, ...]:
        """Collapse ImageJ archive members that represent one semantic ROI."""
        unique = {}
        for roi in rois:
            unique.setdefault(cls._semantic_roi_identity(roi), roi)
        return tuple(unique.values())

    @staticmethod
    def _semantic_roi_identity(roi: ROI):
        metadata = roi.metadata
        if metadata:
            return semantic_roi_identity_from_metadata(metadata)
        return tuple(
            PlateResultFilePreviewReader._roi_shape_identity(shape)
            for shape in roi.shapes
        )

    @staticmethod
    def _roi_shape_identity(shape: ROIShape):
        if not is_dataclass(shape):
            return _hashable(to_jsonable(shape.shape_type.value))
        return _hashable(
            to_jsonable(
                {
                    "shape_type": shape.shape_type.value,
                    "fields": asdict(shape),
                }
            )
        )

    @staticmethod
    def _roi_example(roi: ROI) -> Mapping[str, JsonValue]:
        metadata = roi.metadata
        example: dict[str, JsonValue] = {
            "shape_count": len(roi.shapes),
        }
        for key in ("label", "area", "bbox", "centroid", "plane_indices"):
            if key in metadata:
                example[key] = to_jsonable(metadata[key])
        return example

    @staticmethod
    def _text_lines(path: Path, *, max_lines: int) -> tuple[tuple[str, ...], bool]:
        bounded_max_lines = max(0, max_lines)
        lines: list[str] = []
        with path.open("r", encoding="utf-8", errors="replace", newline="") as handle:
            for index, line in enumerate(handle):
                if index >= bounded_max_lines:
                    return tuple(lines), True
                lines.append(line.rstrip("\r\n"))
        return tuple(lines), False

    @staticmethod
    def _csv_table(
        lines: tuple[str, ...],
    ) -> tuple[tuple[str, ...], tuple[Mapping[str, str], ...]]:
        records = tuple(
            PlateResultFilePreviewReader._csv_line_fields(line) for line in lines
        )
        return PlateResultFilePreviewReader._csv_table_from_records(
            records,
            max_rows=len(lines),
        )

    @staticmethod
    def _csv_table_from_path(
        path: Path,
        *,
        max_rows: int,
    ) -> tuple[tuple[str, ...], tuple[Mapping[str, str], ...]]:
        try:
            with path.open(
                "r", encoding="utf-8", errors="replace", newline=""
            ) as handle:
                records = tuple(
                    tuple(field.strip() for field in row) for row in csv.reader(handle)
                )
        except csv.Error:
            return (), ()
        return PlateResultFilePreviewReader._csv_table_from_records(
            records,
            max_rows=max_rows,
        )

    @staticmethod
    def _csv_table_from_records(
        records: tuple[tuple[str, ...], ...],
        *,
        max_rows: int,
    ) -> tuple[tuple[str, ...], tuple[Mapping[str, str], ...]]:
        if not records:
            return (), ()
        fallback_columns = records[0]
        fallback_columns = (
            fallback_columns
            if PlateResultFilePreviewReader._valid_csv_header(fallback_columns)
            else ()
        )
        bounded_max_rows = max(0, max_rows)
        for index, columns in enumerate(records[:-1]):
            if not PlateResultFilePreviewReader._valid_csv_header(columns):
                continue

            rows: list[Mapping[str, str]] = []
            for fields in records[index + 1 :]:
                if len(fields) != len(columns) or not any(fields):
                    break
                rows.append(dict(zip(columns, fields, strict=True)))
                if len(rows) >= bounded_max_rows:
                    break
            if rows:
                return columns, tuple(rows)
        return fallback_columns, ()

    @staticmethod
    def _csv_line_fields(line: str) -> tuple[str, ...]:
        try:
            parsed = next(csv.reader((line,)))
        except csv.Error:
            return ()
        return tuple(field.strip() for field in parsed)

    @staticmethod
    def _valid_csv_header(columns: tuple[str, ...]) -> bool:
        return bool(columns) and all(columns) and len(set(columns)) == len(columns)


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


class PlateFileRecordNotFoundError(ValueError):
    """Raised when no unified plate inventory record matches an explicit path."""


class PlateFileRecordAmbiguityError(ValueError):
    """Raised with the typed records behind an ambiguous file address."""

    def __init__(
        self,
        file_path: str,
        records: tuple[PlateFileRecord, ...],
        *,
        matched_basename: bool,
    ) -> None:
        self.file_path = file_path
        self.records = records
        self.matched_basename = matched_basename
        if matched_basename:
            message = f"File basename {file_path!r} is ambiguous."
        else:
            message = f"File path {file_path!r} matched multiple records."
        super().__init__(message)


@dataclass(frozen=True)
class PlateImageSample:
    """Bounded pixel sample and summary statistics for one plate image."""

    record: PlateImageRecord
    shape: tuple[int, ...]
    resolution_shape: tuple[int, ...]
    dtype: str
    minimum: JsonLike
    maximum: JsonLike
    mean: float | None
    sample_origin_yx: tuple[int, int]
    sample_shape: tuple[int, ...]
    selected_resolution_index: int
    resolution_count: int
    downsample_yx: tuple[float, float]
    statistics_scope: str
    sample_included: bool
    sample_values: JsonValue = ()
    sample_omitted_reason: str | None = None


class PlateImageSampler:
    """Read and summarize plate images through a resolved image inventory record."""

    @staticmethod
    def sample(
        record: PlateImageRecord,
        image: object,
        *,
        y: int = 0,
        x: int = 0,
        height: int = 32,
        width: int = 32,
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> PlateImageSample:
        if y < 0 or x < 0:
            raise ValueError("Sample origin y/x must be nonnegative.")
        if height <= 0 or width <= 0:
            raise ValueError("Sample height/width must be positive.")
        if max_array_elements < 0:
            raise ValueError("max_array_elements must be nonnegative.")

        array = np.asarray(image)
        if array.ndim < 2:
            raise ValueError(
                f"Plate image {record.source_path!r} must have at least 2 dimensions."
            )

        y_stop = min(array.shape[-2], y + height)
        x_stop = min(array.shape[-1], x + width)
        sample = array[..., y:y_stop, x:x_stop]
        return PlateImageSampler._summarize(
            record,
            sample,
            statistics_array=array,
            source_shape=tuple(int(value) for value in array.shape),
            resolution_shape=tuple(int(value) for value in array.shape),
            sample_origin_yx=(int(y), int(x)),
            selected_resolution_index=0,
            resolution_count=1,
            downsample_yx=(1.0, 1.0),
            statistics_scope="source_resolution",
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    @staticmethod
    def from_storage_sample(
        record: PlateImageRecord,
        sampled: ImageSamplingResult,
        *,
        include_array_values: bool = True,
        max_array_elements: int = 4096,
    ) -> PlateImageSample:
        """Summarize pixels already bounded by the owning data source."""

        if max_array_elements < 0:
            raise ValueError("max_array_elements must be nonnegative.")
        sample = np.asarray(sampled.data)
        statistics_array = np.asarray(sampled.statistics_data)
        if sample.ndim < 2:
            raise ValueError(
                f"Plate image {record.source_path!r} must have at least 2 dimensions."
            )
        return PlateImageSampler._summarize(
            record,
            sample,
            statistics_array=statistics_array,
            source_shape=sampled.source_shape,
            resolution_shape=sampled.resolution_shape,
            sample_origin_yx=sampled.sample_origin_yx,
            selected_resolution_index=sampled.selected_resolution_index,
            resolution_count=sampled.resolution_count,
            downsample_yx=sampled.downsample_yx,
            statistics_scope=sampled.statistics_scope.value,
            include_array_values=include_array_values,
            max_array_elements=max_array_elements,
        )

    @staticmethod
    def _summarize(
        record: PlateImageRecord,
        sample: np.ndarray,
        *,
        statistics_array: np.ndarray,
        source_shape: tuple[int, ...],
        resolution_shape: tuple[int, ...],
        sample_origin_yx: tuple[int, int],
        selected_resolution_index: int,
        resolution_count: int,
        downsample_yx: tuple[float, float],
        statistics_scope: str,
        include_array_values: bool,
        max_array_elements: int,
    ) -> PlateImageSample:
        sample_included = include_array_values and sample.size <= max_array_elements
        omitted_reason = None
        sample_values: JsonValue = ()
        if sample_included:
            sample_values = to_jsonable(sample)
        elif not include_array_values:
            omitted_reason = "include_array_values is false"
        else:
            omitted_reason = (
                f"sample has {sample.size} elements, above max_array_elements="
                f"{max_array_elements}"
            )

        return PlateImageSample(
            record=record,
            shape=tuple(int(value) for value in source_shape),
            resolution_shape=tuple(int(value) for value in resolution_shape),
            dtype=str(sample.dtype),
            minimum=(
                to_jsonable(statistics_array.min())
                if statistics_array.size
                else None
            ),
            maximum=(
                to_jsonable(statistics_array.max())
                if statistics_array.size
                else None
            ),
            mean=(float(statistics_array.mean()) if statistics_array.size else None),
            sample_origin_yx=sample_origin_yx,
            sample_shape=tuple(int(value) for value in sample.shape),
            selected_resolution_index=selected_resolution_index,
            resolution_count=resolution_count,
            downsample_yx=downsample_yx,
            statistics_scope=statistics_scope,
            sample_included=sample_included,
            sample_values=sample_values,
            sample_omitted_reason=omitted_reason,
        )


def file_size_label(file_path: Path) -> str:
    if not file_path.exists():
        return "N/A"
    size_bytes = file_path.stat().st_size
    if size_bytes < 1024:
        return f"{size_bytes} B"
    if size_bytes < 1024 * 1024:
        return f"{size_bytes / 1024:.1f} KB"
    return f"{size_bytes / (1024 * 1024):.1f} MB"


def file_modified_label(file_path: Path) -> str:
    if not file_path.exists():
        return "N/A"
    return datetime.fromtimestamp(file_path.stat().st_mtime).isoformat(
        timespec="seconds"
    )


def semantic_roi_identity_from_metadata(metadata: Mapping):
    """Return a hashable semantic ROI identity from ROI metadata."""
    return _hashable(to_jsonable(metadata))


def _hashable(jsonable: JsonValue):
    """Freeze an encoded value: mappings become sorted pairs, lists tuples."""
    if isinstance(jsonable, Mapping):
        return tuple(sorted((key, _hashable(item)) for key, item in jsonable.items()))
    if isinstance(jsonable, list):
        return tuple(_hashable(item) for item in jsonable)
    return jsonable
