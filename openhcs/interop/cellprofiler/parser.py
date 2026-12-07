"""
CPPipeParser - Parse CellProfiler .cppipe pipeline files.

Parses the custom .cppipe format (not XML, but a custom text format) into
structured ModuleBlock dataclasses for conversion to OpenHCS.

Format example:
    ModuleName:[module_num:5|svn_version:'Unknown'|...]
        Setting Name:Value
        Another Setting:Another Value
"""

import logging
import re
from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType

from openhcs.constants import Backend
from openhcs.core.source.source_bindings import ImagePlaneSource
from openhcs.core.payload.vfs_protocol import FileManagerLike

from openhcs.interop.cellprofiler.cellprofiler_literals import decode_cellprofiler_setting_literal

logger = logging.getLogger(__name__)

CellProfilerMetadataValue = str | tuple[str, ...]


@dataclass(frozen=True, slots=True)
class _ImagePlaneDetailsTable:
    """Typed image-plane table and the source lines it owns."""

    sources: tuple[ImagePlaneSource, ...]
    line_span: range


@dataclass(frozen=True, slots=True)
class ModuleSetting:
    """One ordered CellProfiler module setting."""

    name: str
    value: str

    def __post_init__(self) -> None:
        normalized_name = decode_cellprofiler_setting_literal(self.name).strip()
        if not normalized_name:
            raise ValueError("ModuleSetting.name cannot be empty.")
        object.__setattr__(self, "name", normalized_name)
        object.__setattr__(
            self,
            "value",
            decode_cellprofiler_setting_literal(self.value).strip(),
        )


@dataclass
class ModuleBlock:
    """Represents a single CellProfiler module from a .cppipe file."""

    name: str  # e.g., "IdentifyPrimaryObjects"
    module_num: int  # Position in pipeline
    enabled: bool = True
    setting_records: list[ModuleSetting] = field(default_factory=list)
    metadata: dict[str, CellProfilerMetadataValue] = field(default_factory=dict)
    cppipe_path: Path | None = None

    @property
    def settings(self) -> Mapping[str, str]:
        """Return a read-only last-value mapping derived from ordered settings."""
        return MappingProxyType(
            {setting.name: setting.value for setting in self.setting_records}
        )

    @property
    def library_module_name(self) -> str:
        """Convert module name to library module filename (lowercase with underscore prefix)."""
        # IdentifyPrimaryObjects -> _identifyprimaryobjects
        return f"_{self.name.lower()}"

    def get_setting(self, key: str, default: str = "") -> str:
        """Get a setting value by key."""
        return self.settings.get(key, default)

    @property
    def variable_revision_number(self) -> int | None:
        """Return the CellProfiler module schema revision when declared."""
        value = self.metadata.get("variable_revision_number")
        if value is None:
            return None
        try:
            return int(value)
        except (TypeError, ValueError):
            return None

    def get_setting_values(self, key: str) -> tuple[str, ...]:
        """Get all values for a setting key in .cppipe order."""
        normalized_key = key.strip()
        return tuple(
            setting.value
            for setting in self.setting_records
            if setting.name == normalized_key
        )

    def iter_settings(self, key: str | None = None) -> tuple[ModuleSetting, ...]:
        """Iterate ordered typed settings, optionally filtered by key."""
        if key is None:
            return tuple(self.setting_records)
        normalized_key = key.strip()
        return tuple(
            setting
            for setting in self.setting_records
            if setting.name == normalized_key
        )


@dataclass(frozen=True)
class _CPPipeParserParseImagePlaneDetailsValuesRecord:
    URL: object = None
    Series: object = None
    Index: object = None
    Channel: object = None


class CurrentModulePresence(ABC):
    """Presence family for current_module in CPPipeParser.module_setting_from_line."""

    def for_current_module_module_setting_from_line(self, owner, include_legacy_unindented: bool, line: str) -> ModuleSetting | None:
        """Apply current_module presence in CPPipeParser.module_setting_from_line."""
        pass

    @classmethod
    def from_optional(cls, value: ModuleBlock | None) -> 'CurrentModulePresence':
        return AbsentCurrentModulePresence() if value is None else HeldCurrentModulePresence(value)


@dataclass(frozen=True)
class AbsentCurrentModulePresence(CurrentModulePresence):
    """Absent `CurrentModulePresence` carrying no value."""


@dataclass(frozen=True)
class HeldCurrentModulePresence(CurrentModulePresence):
    """Held `CurrentModulePresence` carrying its present value."""

    value: ModuleBlock

    def for_current_module_module_setting_from_line(self, owner, include_legacy_unindented: bool, line: str) -> ModuleSetting | None:
        patterns = (owner.SETTING_PATTERN,)
        if include_legacy_unindented:
            patterns = (*patterns, owner.UNINDENTED_SETTING_PATTERN)
        for pattern in patterns:
            setting_match = pattern.match(line)
            if setting_match is None:
                continue
            if not setting_match.group(1).strip():
                continue
            return ModuleSetting(name=setting_match.group(1), value=setting_match.group(2))
        return None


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

    def __init__(self, cppipe_path: Path | None = None):
        """
        Initialize parser.

        Args:
            cppipe_path: Path to .cppipe file (can also pass to parse())
        """
        self.cppipe_path = Path(cppipe_path) if cppipe_path else None
        self.modules: list[ModuleBlock] = []
        self.header: dict[str, str] = {}
        self.image_plane_sources: tuple[ImagePlaneSource, ...] = ()

    def parse(
        self,
        cppipe_path: Path | None = None,
        *,
        filemanager: FileManagerLike | None = None,
        backend: Backend = Backend.DISK,
    ) -> list[ModuleBlock]:
        """
        Parse a .cppipe file and return list of ModuleBlock.

        Args:
            cppipe_path: Path to .cppipe file (uses self.cppipe_path if None)

        Returns:
            List of ModuleBlock dataclasses
        """
        path = Path(cppipe_path) if cppipe_path else self.cppipe_path
        if not path:
            raise ValueError("No .cppipe path provided")

        if not isinstance(backend, Backend):
            raise TypeError(
                "CPPipeParser.parse backend must be an openhcs.constants.Backend, "
                f"got {type(backend).__name__}."
            )

        if filemanager is None and not path.exists():
            raise FileNotFoundError(f".cppipe file not found: {path}")

        logger.debug(f"Parsing .cppipe file: {path}")

        content = self._read_cppipe_text(path, filemanager=filemanager, backend=backend)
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

            setting = self.module_setting_from_line(
                line,
                CurrentModulePresence.from_optional(current_module),
                include_legacy_unindented=False,
            )
            if setting is not None and current_module is not None:
                current_module.setting_records.append(setting)
                continue

            # Skip comments
            if line.strip().startswith("#"):
                continue

            # Skip empty lines
            if not line.strip():
                continue

            setting = self.module_setting_from_line(
                line,
                CurrentModulePresence.from_optional(current_module),
                include_legacy_unindented=True,
            )
            if setting is not None and current_module is not None:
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

    @staticmethod
    def _read_cppipe_text(
        path: Path,
        *,
        filemanager: FileManagerLike | None,
        backend: Backend,
    ) -> str:
        # CPPipe documents are UTF-8 by CellProfiler's writer contract; decoding
        # through the process locale makes parsing depend on each reader's
        # environment (ZMQ servers and benchmark runners run with C locales).
        if filemanager is None:
            return path.read_text(encoding="utf-8")
        content = filemanager.load(str(path), backend.value)
        if isinstance(content, bytes):
            return content.decode("utf-8")
        if not isinstance(content, str):
            raise TypeError(
                "CPPipeParser expected FileManager.load to return str or bytes "
                f"for {path}, got {type(content).__name__}."
            )
        return content

    def module_setting_from_line(
        self,
        line: str,
        current_module: CurrentModulePresence,
        *,
        include_legacy_unindented: bool,
    ) -> ModuleSetting | None:
        """Parse one module setting line for the current CellProfiler module."""
        return current_module.for_current_module_module_setting_from_line(self, include_legacy_unindented, line)

    def _parse_metadata(self, metadata_str: str) -> dict[str, str]:
        """Parse module metadata from bracket content."""
        metadata = {}
        for match in self.METADATA_PATTERN.finditer(metadata_str):
            key = match.group(1)
            value = match.group(2).strip().strip("'")
            metadata[key] = value
        return metadata

    def _parse_image_plane_sources(
        self,
        lines: list[str],
    ) -> tuple[ImagePlaneSource, ...]:
        """Parse CellProfiler's optional embedded image-plane details table."""

        details = self._parse_image_plane_details(lines)
        return details.sources if details is not None else ()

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
                values = {
                    name: (value.strip() or None)
                    for name, value in zip(header, row, strict=False)
                }
                _decoded_values = _CPPipeParserParseImagePlaneDetailsValuesRecord(
                    URL=values.get('URL'),
                    Series=values.get('Series'),
                    Index=values.get('Index'),
                    Channel=values.get('Channel'),
                )
                uri = _decoded_values.URL
                if not uri:
                    continue
                plane_sources.append(
                    ImagePlaneSource(
                        uri=uri,
                        series=_decoded_values.Series,
                        index=_decoded_values.Index,
                        colour_sample=_decoded_values.Channel,
                    )
                )
                if len(plane_sources) == expected_count:
                    break
            return _ImagePlaneDetailsTable(
                tuple(plane_sources),
                range(index, last_table_index + 1),
            )
        return None

    def _csv_image_plane_row(self, line: str) -> list[str]:
        import csv

        return next(csv.reader([line]))

    def get_module_by_name(self, name: str) -> ModuleBlock | None:
        """Get a module by name (case-insensitive)."""
        name_lower = name.lower()
        for module in self.modules:
            if module.name.lower() == name_lower:
                return module
        return None

    def get_enabled_modules(self) -> list[ModuleBlock]:
        """Get only enabled modules."""
        return [m for m in self.modules if m.enabled]
