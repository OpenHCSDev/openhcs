from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path

from arraypipe.source.source_projection import SourceProjection
from polystore.base import ImageSamplingRequest, ImageSamplingResult
from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef
from python_introspect import JsonValue

from openhcs.core.io.result_file_formats import ResultFileFormat
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.domains.microscopy.plate.plate_file_inventory import (
    PlateFileInventoryQuery,
    PlateFileKind,
)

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
            roi_stream_path=self.file_format.viewer_stream_path,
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
