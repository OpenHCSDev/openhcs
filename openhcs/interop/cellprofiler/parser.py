"""
CPPipeParser - Parse CellProfiler .cppipe pipeline files.

Parses the custom .cppipe format (not XML, but a custom text format) into
structured ModuleBlock dataclasses for conversion to OpenHCS.

Format example:
    ModuleName:[module_num:5|svn_version:'Unknown'|...]
        Setting Name:Value
        Another Setting:Another Value
"""

import csv
import logging
import re
from pathlib import Path

from arraypipe.util.vfs_protocol import FileManagerLike
from arraypipe.dataset_sources.source_binding_roles import ImagePlaneSource


from polystore.constants import Backend

from openhcs.interop.cellprofiler.parser_models import (
    ModuleBlock,
    ModuleSetting,
    _ImagePlaneDetailsTable,
)

logger = logging.getLogger(__name__)


class CPPipeParser:
    """
    Parser for CellProfiler .cppipe pipeline files.

    The .cppipe format is a custom text format (not XML) with:
    - Header lines (CellProfiler Pipeline, Version, etc.)
    - Module blocks starting with ModuleName:[metadata]
    - Indented setting lines: "    Setting Name:Value"
    """

    # Pattern for module header line: ModuleName:[metadata]
    # The metadata can contain nested brackets like array([], dtype=uint8)
    MODULE_HEADER_PATTERN = re.compile(r"^\s*(\w+):\[(.+)\]$")

    # Pattern for module metadata parsing
    METADATA_PATTERN = re.compile(r"(\w+):([^|]+)")

    # Pattern for setting line (4 spaces + Setting Name:Value)
    SETTING_PATTERN = re.compile(r"^    ([^:]+):(.*)$")

    IMAGE_PLANE_DETAILS_PATTERN = re.compile(
        r'^"Version":"(?P<version>[^"]+)","PlaneCount":"(?P<count>\d+)"$'
    )

    # Older .pipeline resources store module settings without indentation.
    UNINDENTED_SETTING_PATTERN = re.compile(r"^([^:]+):(.*)$")

    def __init__(self, cppipe_path: str | Path):
        """Initialize parser bound to one `.cppipe` path."""
        self.cppipe_path = Path(cppipe_path)
        self.modules: list[ModuleBlock] = []
        self.header: dict[str, str] = {}
        self.image_plane_sources: tuple[ImagePlaneSource, ...] = ()

    def parse(self) -> list[ModuleBlock]:
        """Parse the bound `.cppipe` file directly from disk."""
        path = self.cppipe_path
        if not path.exists():
            raise FileNotFoundError(f".cppipe file not found: {path}")
        logger.debug(f"Parsing .cppipe file: {path}")
        return self._parse_content(path.read_text(encoding="utf-8"))

    def parse_from_filemanager(
        self,
        *,
        filemanager: FileManagerLike,
        backend: Backend = Backend.DISK,
    ) -> list[ModuleBlock]:
        """Parse the bound `.cppipe` file loaded through a FileManager backend."""
        if not isinstance(backend, Backend):
            raise TypeError(
                "CPPipeParser.parse backend must be an openhcs.constants.Backend, "
                f"got {type(backend).__name__}."
            )
        logger.debug(f"Parsing .cppipe file: {self.cppipe_path}")
        content = self._read_cppipe_text_from_filemanager(
            filemanager=filemanager, backend=backend
        )
        return self._parse_content(content)

    def _parse_content(self, content: str) -> list[ModuleBlock]:
        path = self.cppipe_path
        lines = content.split("\n")
        image_plane_details = self._parse_image_plane_details(lines)

        self.modules = []
        self.header = {}
        self.image_plane_sources = (
            image_plane_details.sources if image_plane_details is not None else ()
        )
        current_module: ModuleBlock | None = None

        for line_index, line in enumerate(lines):
            if (
                image_plane_details is not None
                and line_index in image_plane_details.line_span
            ):
                continue

            # Check for module header
            header_match = self.MODULE_HEADER_PATTERN.match(line)
            if header_match:
                # Save previous module
                if current_module:
                    self.modules.append(current_module)

                # Parse new module
                module_name = header_match.group(1)
                metadata_str = header_match.group(2)
                metadata = self._parse_metadata(metadata_str)

                current_module = ModuleBlock(
                    name=module_name,
                    module_num=int(metadata.get("module_num", 0)),
                    enabled=metadata.get("enabled", "True") == "True",
                    metadata=metadata,
                    cppipe_path=path,
                )
                continue

            if current_module is not None:
                setting = self.module_setting_from_line(
                    line,
                    include_legacy_unindented=False,
                )
                if setting is not None:
                    current_module.setting_records.append(setting)
                    continue

            # Skip comments
            if line.strip().startswith("#"):
                continue

            # Skip empty lines
            if not line.strip():
                continue

            if current_module is not None:
                setting = self.module_setting_from_line(
                    line,
                    include_legacy_unindented=True,
                )
                if setting is not None:
                    current_module.setting_records.append(setting)
                    continue

            # Header line (key:value without module bracket)
            if ":" in line and not line.startswith(" "):
                parts = line.split(":", 1)
                if len(parts) == 2:
                    self.header[parts[0].strip()] = parts[1].strip()

        # Don't forget the last module
        if current_module:
            self.modules.append(current_module)

        logger.debug(f"Parsed {len(self.modules)} modules from {path.name}")
        return self.modules

    def _read_cppipe_text_from_filemanager(
        self,
        *,
        filemanager: FileManagerLike,
        backend: Backend,
    ) -> str:
        # CPPipe documents are UTF-8 by CellProfiler's writer contract; decoding
        # through the process locale makes parsing depend on each reader's
        # environment (ZMQ servers and benchmark runners run with C locales).
        content = filemanager.load(str(self.cppipe_path), backend.value)
        if isinstance(content, bytes):
            return content.decode("utf-8")
        if not isinstance(content, str):
            raise TypeError(
                "CPPipeParser expected FileManager.load to return str or bytes "
                f"for {self.cppipe_path}, got {type(content).__name__}."
            )
        return content

    def module_setting_from_line(
        self,
        line: str,
        *,
        include_legacy_unindented: bool,
    ) -> ModuleSetting | None:
        """Parse one module setting line for the current CellProfiler module."""
        patterns = (self.SETTING_PATTERN,)
        if include_legacy_unindented:
            patterns = (*patterns, self.UNINDENTED_SETTING_PATTERN)
        for pattern in patterns:
            setting_match = pattern.match(line)
            if setting_match is None:
                continue
            if not setting_match.group(1).strip():
                continue
            return ModuleSetting(
                name=setting_match.group(1), value=setting_match.group(2)
            )
        return None

    def _parse_metadata(self, metadata_str: str) -> dict[str, str]:
        """Parse module metadata from bracket content."""
        metadata = {}
        for match in self.METADATA_PATTERN.finditer(metadata_str):
            key = match.group(1)
            value = match.group(2).strip().strip("'")
            metadata[key] = value
        return metadata

    def _parse_image_plane_details(
        self,
        lines: list[str],
    ) -> _ImagePlaneDetailsTable | None:
        """Return the typed embedded table and its exclusive source-line span."""

        for index, line in enumerate(lines):
            version_match = self.IMAGE_PLANE_DETAILS_PATTERN.match(line.strip())
            if version_match is None:
                continue
            header_index = index + 1
            if header_index >= len(lines):
                return _ImagePlaneDetailsTable((), range(index, index + 1))
            header = self._csv_image_plane_row(lines[header_index])
            if not header or header[0] != "URL":
                return _ImagePlaneDetailsTable((), range(index, header_index + 1))
            plane_sources: list[ImagePlaneSource] = []
            expected_count = int(version_match.group("count"))
            last_table_index = header_index
            if expected_count == 0:
                return _ImagePlaneDetailsTable(
                    (),
                    range(index, header_index + 1),
                )
            for row_index, row_line in enumerate(
                lines[header_index + 1 :],
                start=header_index + 1,
            ):
                last_table_index = row_index
                if not row_line.strip():
                    continue
                row = self._csv_image_plane_row(row_line)
                if not row:
                    continue
                source = self._image_plane_source_from_row(header, row)
                if source is None:
                    continue
                plane_sources.append(source)
                if len(plane_sources) == expected_count:
                    break
            return _ImagePlaneDetailsTable(
                tuple(plane_sources),
                range(index, last_table_index + 1),
            )
        return None

    def _csv_image_plane_row(self, line: str) -> list[str]:

        return next(csv.reader([line]))

    @staticmethod
    def _image_plane_source_from_row(
        header: list[str], row: list[str]
    ) -> ImagePlaneSource | None:
        values = {
            name: (value.strip() or None)
            for name, value in zip(header, row, strict=False)
        }
        url = values.get("URL")
        if not url:
            return None
        return ImagePlaneSource(
            uri=url,
            series=values.get("Series"),
            index=values.get("Index"),
            colour_sample=values.get("Channel"),
        )
