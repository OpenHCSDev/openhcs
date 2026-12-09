"""ImageJ ROI archives as a result-file kind.

The generic result-file family knows text, tables and arrays. This module adds
the ``.roi.zip`` archive Fiji and ImageJ write: readers that can preview ROIs
inherit :class:`RoiPreviewReader`, and openers that can send ROIs to a viewer
inherit :class:`RoiStreamOpener`. Registered from ``openhcs/__init__.py``.
"""
from __future__ import annotations

from abc import abstractmethod
from pathlib import Path

from openhcs.core.io.result_file_formats import (
    ResultFileFormat,
    ResultFileOpener,
    ResultFilePreviewReader,
)


class RoiPreviewReader(ResultFilePreviewReader):
    """A preview reader that can also summarize an ROI archive."""

    @classmethod
    @abstractmethod
    def roi_preview(cls, record, *, max_examples: int, max_bytes: int):
        """Preview the ROIs the archive holds."""


class RoiStreamOpener(ResultFileOpener):
    """A result-file opener that can also send ROIs to the enabled viewers."""

    @abstractmethod
    def stream_rois(self, file_path: Path) -> None:
        """Send the file's ROIs to the enabled viewers."""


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
    def preview(cls, reader: type[RoiPreviewReader], record, *, max_lines, max_bytes):
        return reader.roi_preview(record, max_examples=max_lines, max_bytes=max_bytes)

    @classmethod
    def open_with(cls, opener: RoiStreamOpener, file_path: Path) -> None:
        opener.stream_rois(file_path)
