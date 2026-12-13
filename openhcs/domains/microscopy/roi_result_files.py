"""ImageJ ROI archives as a result-file kind.

The generic result-file family knows text, tables and arrays. This module adds
the ``.roi.zip`` archive Fiji and ImageJ write. Registered from
``openhcs/__init__.py``.
"""

from __future__ import annotations

from pathlib import Path

from arraypipe.io.result_file_formats import (
    ResultFileFormat,
    RoiPreviewReader,
    RoiStreamOpener,
)


class RoiArchiveResultFile(ResultFileFormat):
    """A ``.roi.zip`` archive of ROIs."""

    name = "ROI"
    suffixes = (".roi.zip",)

    @classmethod
    def viewer_stream_path(cls, full_path: str | None, key: str) -> str | None:
        return full_path or key

    @classmethod
    def names_path(cls, file_path: Path) -> bool:
        return file_path.name.endswith(cls.suffixes)

    @classmethod
    def preview(
        cls, reader: type[RoiPreviewReader], record, *, max_lines, max_bytes
    ):
        return reader.roi_preview(
            record, max_examples=max_lines, max_bytes=max_bytes
        )

    @classmethod
    def open_with(cls, opener: RoiStreamOpener, file_path: Path) -> None:
        opener.stream_rois(file_path)
