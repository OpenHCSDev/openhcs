"""Microscopy TIFF source-path matcher registered on ArrayPipe's PathMatchType."""

from __future__ import annotations

import os

from arraypipe.dataset_sources.source_matchers import PathMatchType


class PathIsTif(PathMatchType):
    """Match paths with TIFF filename extensions."""

    name = "is_tif"

    @staticmethod
    def holds_for(file_path: str) -> bool:
        return os.path.splitext(file_path)[1].lower() in {".tif", ".tiff"}
