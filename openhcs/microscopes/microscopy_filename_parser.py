"""Microscopy-specific filename parser base with acquisition-filename projection."""

from __future__ import annotations

import re
from pathlib import Path
from typing import ClassVar

from arraypipe.components.parser_metaprogramming import FilenameParseResult
from arraypipe.dataset_sources.filename_parser import FilenameParser

from openhcs.domains.microscopy.axes import Microscopy


class MicroscopyFilenameParser(FilenameParser):
    """Microscopy filename parser owning physical acquisition-name spelling."""

    _pattern: ClassVar[re.Pattern[str]]

    @classmethod
    def can_parse(cls, filename: str) -> bool:
        """Check if this parser can parse the given filename."""
        return bool(cls._pattern.match(Path(str(filename)).name))

    @staticmethod
    def _parse_optional_int_component(value: str | None) -> int | None:
        """Parse an integer filename component, returning None for empty or template placeholders."""
        if not value or "{" in value:
            return None
        return int(value)

    @staticmethod
    def _build_parse_result(
        *,
        well: str,
        site: int | None,
        channel: int | None,
        z_index: int | None,
        timepoint: int | None,
        extension: str | None,
    ) -> FilenameParseResult:
        return FilenameParseResult(
            (
                (Microscopy.Well, well),
                (Microscopy.Site, site),
                (Microscopy.Channel, channel),
                (Microscopy.ZIndex, z_index),
                (Microscopy.Timepoint, timepoint),
            ),
            extension=extension if extension else ".tif",
        )

    def _acquisition_filename_arguments(
        self,
        components: FilenameParseResult,
        *,
        include_all_components: bool = False,
        plate_name: str | None = None,
        include_site: bool = True,
        include_channel: bool = True,
    ) -> tuple[FilenameParseResult, dict[str, object]]:
        """Project acquisition-specific components and construct_filename kwargs."""
        del include_all_components, plate_name, include_site, include_channel
        return components, {}

    def construct_acquisition_filename(
        self,
        components: FilenameParseResult,
        *,
        include_all_components: bool = False,
        plate_name: str | None = None,
        include_site: bool = True,
        include_channel: bool = True,
    ) -> str:
        """Spell a physical acquisition name; semantic identity stays complete.

        Formats with folder-encoded axes or acquisition-specific spelling own
        those conventions in their existing parser, not in the producer.
        """
        resolved_components, kwargs = self._acquisition_filename_arguments(
            components,
            include_all_components=include_all_components,
            plate_name=plate_name,
            include_site=include_site,
            include_channel=include_channel,
        )
        return self.construct_filename(resolved_components, **kwargs)
