"""Microscopy-specific filename parser base with acquisition-filename projection."""

from __future__ import annotations

from arraypipe.components.parser_metaprogramming import FilenameParseResult
from arraypipe.dataset_sources.filename_parser import FilenameParser


class MicroscopyFilenameParser(FilenameParser):
    """Microscopy filename parser owning physical acquisition-name spelling."""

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
