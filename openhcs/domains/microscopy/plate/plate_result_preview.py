from __future__ import annotations

import csv
import zipfile
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, is_dataclass
from pathlib import Path

from polystore.roi import ROI, ROIShape, load_rois_from_zip
from python_introspect import JsonValue, to_jsonable

from openhcs.domains.microscopy.plate.plate_image_records import PlateResultFileRecord
from openhcs.domains.microscopy.roi_result_files import RoiPreviewReader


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


class PlateResultFilePreviewReader(RoiPreviewReader):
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
