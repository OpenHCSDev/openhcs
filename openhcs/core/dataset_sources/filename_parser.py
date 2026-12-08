from __future__ import annotations

import re
from abc import ABC, abstractmethod
from collections.abc import Hashable, Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Tuple

from metaclass_registry import AutoRegisterMeta
from polystore.streaming.viewer_transport import ViewerFilenameParserABC
from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.components.parser_metaprogramming import GenericFilenameParser


@dataclass(frozen=True)
class MetadataViewEntry:
    """One metadata object projected for UI/document consumers."""

    name: str
    object_instance: OpenHCSMetadata
    summary: str | None = None


@dataclass(frozen=True)
class MetadataViewDocument:
    """UI-neutral metadata document projection."""

    title: str
    entries: tuple[MetadataViewEntry, ...]
    selector_label: str = "Entry:"

    def __post_init__(self) -> None:
        if not self.entries:
            raise ValueError("MetadataViewDocument requires at least one entry.")


class FilenameParser(
    ViewerFilenameParserABC,
    GenericFilenameParser,
    metaclass=AutoRegisterMeta,
):
    """
    Abstract base class for parsing microscopy image filenames.

    Parsers bind filename values to the axes of the active axis family.
    """

    # Registry configuration for AutoRegisterMeta
    __registry_key__ = "__name__"  # Use class name as registration key
    __registry_name__ = "filename parser"  # Human-readable name for logging

    def __init__(self):
        """Initialize the parser over the active axis family."""
        self.pattern_format: str | None = None
        super().__init__()

    def semantic_identity(self) -> tuple[Hashable, ...]:
        """Return the parser semantics that affect filename parsing."""
        parser_type = type(self)
        return (
            parser_type.__module__,
            parser_type.__qualname__,
            self.pattern_format,
        )

    @classmethod
    @abstractmethod
    def can_parse(cls, filename: str) -> bool:
        """
        Check if this parser can parse the given filename.

        Args:
            filename (str): Filename to check

        Returns:
            bool: True if this parser can parse the filename, False otherwise
        """

    @abstractmethod
    def parse_filename(self, filename: str) -> Optional[FilenameParseResult]:
        """
        Parse a microscopy image filename to extract all components.

        Args:
            filename (str): Filename to parse

        Returns:
            A complete nominal component result, or ``None`` when parsing fails.
        """

    @abstractmethod
    def extract_component_coordinates(self, component_value: str) -> Tuple[str, str]:
        """
        Extract coordinates from component identifier (typically well).

        Args:
            component_value (str): Component identifier (e.g., 'A01', 'R03C04', 'C04')

        Returns:
            Tuple[str, str]: (row, column) where row is like 'A', 'B' and column is like '01', '04'

        Raises:
            ValueError: If component format is invalid for this parser
        """

    @abstractmethod
    def construct_filename(self, components: FilenameParseResult) -> str:
        """Construct a filename from one complete nominal component result."""


class FilenameParserCapability(ABC):
    """Optional filename-parser capability of a dataset source.

    Independent folder capabilities cooperate through ``image_path_components``;
    consumers never need to know which acquisition layout supplies an axis.
    """

    parser: FilenameParser | None

    def parse_filename(self, filename: str) -> FilenameParseResult | None:
        """Delegate to the declared filename parser, when available."""
        return None if self.parser is None else self.parser.parse_filename(filename)

    def construct_filename(self, components: FilenameParseResult) -> str:
        """Delegate nominal filename construction to the parser."""
        return self.require_filename_parser(
            "Filename construction requires a filename parser"
        ).construct_filename(components)

    def require_filename_parser(self, absence_message: str) -> FilenameParser:
        """Require this owner's optional parser with the caller's operation context."""
        if self.parser is None:
            raise ValueError(absence_message)
        return self.parser

    def parse_image_path(self, relative_path: str) -> FilenameParseResult | None:
        """Decode once, then compose nominal coordinates from the relative path."""
        path = Path(relative_path)
        parsed = self.parse_filename(path.name)
        return (
            None
            if parsed is None
            else parsed.with_values(self.image_path_components(path))
        )

    @classmethod
    def indexed_folder_axis_patterns(
        cls,
    ) -> tuple[tuple[type[Axis], re.Pattern[str]], ...]:
        """Cooperative acquisition-coordinate folder patterns declared by capabilities."""
        return ()

    def image_path_components(
        self, path: Path
    ) -> tuple[tuple[type[Axis], int], ...]:
        """Extract all acquisition-coordinate components declared by folder capabilities."""
        components: list[tuple[type[Axis], int]] = []
        for axis, pattern in self.indexed_folder_axis_patterns():
            components.extend(self.indexed_folder_components(path, axis, pattern))
        return tuple(components)

    @staticmethod
    def indexed_folder_components(
        path: Path,
        component: type[Axis],
        pattern: re.Pattern[str],
    ) -> tuple[tuple[type[Axis], int], ...]:
        """Project a declared folder grammar onto an existing nominal component."""
        return tuple(
            (component, int(match.group(1)))
            for part in path.parent.parts
            if (match := pattern.search(part)) is not None
        )

    def acquisition_workspace_mapping(
        self,
        image_paths: Iterable[str],
        *,
        backend: str,
    ) -> dict[str, SourcePixelRef]:
        """Collect the same interpreted acquisition identities for initialization."""
        mapping: dict[str, SourcePixelRef] = {}
        for relative_path in image_paths:
            parsed = self.parse_image_path(relative_path)
            if parsed is None:
                continue
            virtual_path = self.construct_filename(parsed)
            source_ref = SourcePixelRef(backend=backend, backend_address=relative_path)
            if virtual_path in mapping and mapping[virtual_path] != source_ref:
                raise ValueError(f"Acquisition paths collide at {virtual_path!r}")
            mapping[virtual_path] = source_ref
        return mapping


# ============================================================================
# Parser Registry Export
# ============================================================================
# Reference to the auto-created registry from FilenameParser metaclass
# The AutoRegisterMeta metaclass creates FilenameParser.__registry__ automatically
FILENAME_PARSERS = FilenameParser.__registry__
