import logging
import os
import re
from typing import Optional, Tuple

from arraypipe.components.parser_metaprogramming import (
    FilenameParseResult,
    format_filename_component,
)
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.microscopy_filename_parser import MicroscopyFilenameParser
from openhcs.microscopes.opera_phenix_xml_parser import OperaPhenixXmlParser


logger = logging.getLogger(__name__)


class OperaPhenixFilenameParser(MicroscopyFilenameParser):
    """Parser for Opera Phenix microscope filenames.

    Handles Opera Phenix format filenames like:
    - r01c01f001p01-ch1sk1fk1fl1.tiff
    - r01c01f001p01-ch1.tiff
    """

    DEFAULT_EXTENSION = ".tiff"

    # Regular expression pattern for Opera Phenix filenames
    # Supports: row, column, site (field), z_index (plane), channel, timepoint (sk=stack)
    # sk = stack/timepoint, fk = field stack, fl = focal level
    # Also supports result files with suffixes like: r01c01f001p01-ch1_cell_counts_step7.json
    _pattern = re.compile(
        r"r(\d{1,2})c(\d{1,2})f(\d+|\{[^\}]*\})p(\d+|\{[^\}]*\})-ch(\d+|\{[^\}]*\})(?:sk(\d+|\{[^\}]*\}))?(?:fk\d+)?(?:fl\d+)?(?:_.*?)?(\.\w+)$",
        re.I,
    )

    # Pattern for extracting row and column from Opera Phenix well format
    _well_pattern = re.compile(r"R(\d{2})C(\d{2})", re.I)

    def __init__(self, filemanager=None, pattern_format=None):
        """
        Initialize the parser.

        Args:
            filemanager: FileManager instance (not used, but required for interface compatibility)
            pattern_format: Optional pattern format (not used, but required for interface compatibility)
        """
        super().__init__()  # Initialize the generic parser interface

        # These parameters are not used by this parser, but are required for interface compatibility
        self.filemanager = filemanager
        self.pattern_format = pattern_format

    @classmethod
    def can_parse(cls, filename: str) -> bool:
        """
        Check if this parser can parse the given filename.

        Args:
            filename (str): Filename to check

        Returns:
            bool: True if this parser can parse the filename, False otherwise
        """
        # This is a string operation that doesn't perform actual file I/O
        # Extract just the basename
        basename = os.path.basename(filename)
        # Check if the filename matches the Opera Phenix pattern
        return bool(cls._pattern.match(basename))

    def parse_filename(self, filename: str) -> Optional[FilenameParseResult]:
        """
        Parse an Opera Phenix filename to extract all components.
        Supports placeholders like {iii} which will return None for that field.

        Args:
            filename (str): Filename to parse

        Returns:
            dict or None: Dictionary with extracted components or None if parsing fails.
        """
        # This is a string operation that doesn't perform actual file I/O
        basename = os.path.basename(filename)
        logger.debug(
            "OperaPhenixFilenameParser attempting to parse basename: '%s'", basename
        )

        # Try parsing using the Opera Phenix pattern
        match = self._pattern.match(basename)
        if match:
            logger.debug("Regex match successful for '%s'", basename)
            row, col, site_str, z_str, channel_str, sk_str, ext = match.groups()

            # Helper function to parse component strings
            def parse_comp(s):
                """Parse component string to int or None if it's a placeholder."""
                if not s or "{" in s:
                    return None
                return int(s)

            # Create well ID from row and column
            well = f"R{int(row):02d}C{int(col):02d}"

            # Parse components
            site = parse_comp(site_str)
            channel = parse_comp(channel_str)
            z_index = parse_comp(z_str)
            timepoint = parse_comp(sk_str)  # sk = stack/timepoint

            result = FilenameParseResult(
                (
                    (Microscopy.Well, well),
                    (Microscopy.Site, site),
                    (Microscopy.Channel, channel),
                    (Microscopy.ZIndex, z_index),
                    (Microscopy.Timepoint, timepoint),
                ),
                extension=ext if ext else ".tif",
            )
            return result

        logger.warning("Regex match failed for basename: '%s'", basename)
        return None

    def construct_filename(
        self,
        components: FilenameParseResult,
        site_padding: int = 3,
        z_padding: int = 3,
    ) -> str:
        """Construct an Opera Phenix filename from nominal component values."""

        well = components.required_value(Microscopy.Well)
        site = components.required_value(Microscopy.Site)
        channel = components.required_value(Microscopy.Channel)
        z_index = components.required_value(Microscopy.ZIndex)
        timepoint = components.required_value(Microscopy.Timepoint)

        row_name, column_name = self.extract_component_coordinates(well)
        row = ord(row_name) - ord("A") + 1
        col = int(column_name)

        # Construct filename in Opera Phenix format
        site_part = f"f{format_filename_component(site, site_padding)}"
        z_part = f"p{format_filename_component(z_index, z_padding)}"
        sk_part = f"sk{format_filename_component(timepoint)}"

        return (
            f"r{row:02d}c{col:02d}{site_part}{z_part}"
            f"-ch{format_filename_component(channel)}{sk_part}fk1fl1{components.extension}"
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
        """Keep Harmony's physical field/plane spelling on the format owner."""
        del include_all_components, plate_name, include_site, include_channel
        return components, {"site_padding": 0, "z_padding": 2}

    def remap_field_in_filename(
        self, filename: str, xml_parser: Optional[OperaPhenixXmlParser] = None
    ) -> str:
        """
        Remap the field ID in a filename to follow a top-left to bottom-right pattern.

        Args:
            filename: Original filename
            xml_parser: Parser with XML data

        Returns:
            str: New filename with remapped field ID
        """
        if xml_parser is None:
            return filename

        # Parse the filename
        metadata = self.parse_filename(filename)
        if metadata is None:
            return filename
        site = metadata.value_for(Microscopy.Site)
        if site is None:
            return filename

        # Get the mapping and remap the field ID
        mapping = xml_parser.get_field_id_mapping()
        new_field_id = xml_parser.remap_field_id(site, mapping)

        # Always create a new filename with the remapped field ID and consistent padding
        # This ensures all filenames have the same format, even if the field ID didn't change
        return self.construct_filename(
            metadata.with_value(
                Microscopy.Site,
                new_field_id,
            )
        )

    def extract_component_coordinates(self, component_value: str) -> Tuple[str, str]:
        """
        Extract coordinates from component identifier (typically well).

        Args:
            component_value (str): Component identifier (e.g., 'R03C04' or 'A01')

        Returns:
            Tuple[str, str]: (row, column) where row is like 'A', 'B' and column is like '01', '04'

        Raises:
            ValueError: If component format is invalid
        """
        if not component_value:
            raise ValueError(f"Invalid component format: {component_value}")

        # Check if component is in Opera Phenix format (e.g., 'R01C03')
        match = self._well_pattern.match(component_value)
        if match:
            # Extract row and column from Opera Phenix format
            row_num = int(match.group(1))
            col_num = int(match.group(2))
            # Convert to letter-number format: R01C03 -> A, 03
            row = chr(ord("A") + row_num - 1)  # R01 -> A, R02 -> B, etc.
            col = f"{col_num:02d}"  # Ensure 2-digit padding
            return row, col
        else:
            # Assume simple format like 'A01', 'C04'
            if len(component_value) < 2:
                raise ValueError(f"Invalid component format: {component_value}")
            row = component_value[0]
            col = component_value[1:]
            if not row.isalpha() or not col.isdigit():
                raise ValueError(
                    f"Invalid Opera Phenix component format: {component_value}. Expected 'R01C03' or 'A01' format"
                )
            return row, col
