"""
Opera Phenix microscope implementations for openhcs.

This module provides concrete implementations of FilenameParser and MetadataHandler
for Opera Phenix microscopes.
"""

import logging
import os
from pathlib import Path
from typing import Optional

from arraypipe.dataset_sources.source import ImagesRootDatasetSource

from polystore.constants import Backend
from typing import Union
from arraypipe.source.image_metadata_interfaces import DiskImageFileListingMetadataHandler
from arraypipe.dataset_sources.metadata_component_values import MetadataComponentValueSet
from polystore.filemanager import FileManager
from openhcs.domains.microscopy.axes import Microscopy
import re
import xml.etree.ElementTree as ET
from typing import Dict, Tuple
import numpy as np
from arraypipe.components.parser_metaprogramming import (
    FilenameParseResult,
    format_filename_component,
)
from openhcs.microscopes.microscopy_filename_parser import MicroscopyFilenameParser
from polystore.virtual_workspace import SourcePixelRef
from openhcs.microscopes.vendor_layout import VirtualMappingSource
from itertools import product


logger = logging.getLogger(__name__)

class OperaPhenixXmlError(Exception):
    """Base exception for Opera Phenix XML parsing errors."""

class OperaPhenixXmlParseError(OperaPhenixXmlError):
    """Exception raised when parsing the XML file fails."""

class OperaPhenixXmlContentError(OperaPhenixXmlError):
    """Exception raised when the XML content is invalid or missing required elements."""

class OperaPhenixXmlParser:
    """Parser for Opera Phenix Index.xml files."""

    def __init__(self, xml_path: Union[str, Path]):
        """
        Initialize the parser with the path to the Index.xml file.

        Args:
            xml_path: Path to the Index.xml file (string or Path object)
        """
        # Convert to Path object for filesystem operations
        if isinstance(xml_path, str):
            self.xml_path = Path(xml_path)
        else:
            self.xml_path = xml_path

        # Ensure the path exists
        if not self.xml_path.exists():
            raise FileNotFoundError(f"XML file does not exist: {self.xml_path}")

        self.tree = None
        self.root = None
        self.namespace = ""
        self._parse_xml()

    def _parse_xml(self):
        """
        Parse the XML file and extract the namespace.

        Raises:
            FileNotFoundError: If the XML file doesn't exist
            PermissionError: If there's no permission to read the file
            OperaPhenixXmlParseError: If the XML is malformed or cannot be parsed
            TypeError: If the XML path is not a string or Path object
            AttributeError: If the XML structure is unexpected
            ValueError: If there are issues with the XML content
        """
        try:
            self.tree = ET.parse(self.xml_path)
            self.root = self.tree.getroot()

            # Extract namespace from the root tag
            match = re.match(r"{.*}", self.root.tag)
            self.namespace = match.group(0) if match else ""

            logger.info("Parsed Opera Phenix XML file: %s", self.xml_path)
            logger.debug("XML namespace: %s", self.namespace)
        except FileNotFoundError:
            logger.error("XML file not found: %s", self.xml_path)
            raise
        except PermissionError:
            logger.error("Permission denied when reading XML file: %s", self.xml_path)
            raise
        except ET.ParseError as e:
            logger.error("XML parse error in file %s: %s", self.xml_path, e)
            raise OperaPhenixXmlParseError(
                f"Failed to parse XML file {self.xml_path}: {e}"
            )
        except re.error as e:
            logger.error(
                "Regex error when extracting namespace from %s: %s", self.xml_path, e
            )
            raise OperaPhenixXmlParseError(
                f"Failed to extract namespace from XML file {self.xml_path}: {e}"
            )
        except TypeError as e:
            logger.error("Type error when parsing XML file %s: %s", self.xml_path, e)
            raise TypeError(f"Invalid type for XML path: {e}")
        except AttributeError as e:
            logger.error(
                "Attribute error when parsing XML file %s: %s", self.xml_path, e
            )
            raise OperaPhenixXmlParseError(
                f"Unexpected XML structure in file {self.xml_path}: {e}"
            )
        except ValueError as e:
            logger.error("Value error when parsing XML file %s: %s", self.xml_path, e)
            raise OperaPhenixXmlParseError(
                f"Invalid value in XML file {self.xml_path}: {e}"
            )

    def require_root(self, action: str) -> ET.Element:
        if self.root is None:
            raise OperaPhenixXmlParseError(f"XML not parsed, cannot {action}")
        return self.root

    def _iter_image_field_positions(
        self, action: str, *, require_images: bool = False
    ) -> list[tuple[ET.Element, int, Tuple[float, float]]]:
        root = self.require_root(action)
        image_elements = root.findall(f".//{self.namespace}Image")
        if require_images and not image_elements:
            raise OperaPhenixXmlContentError("No Image elements found in XML")
        entries: list[tuple[ET.Element, int, Tuple[float, float]]] = []
        for image in image_elements:
            field_position = self._get_field_position(image)
            if field_position is not None:
                field_id, position = field_position
                entries.append((image, field_id, position))
        return entries

    def get_grid_size(self) -> Tuple[int, int]:
        """Determine grid size (cols, rows) by analyzing image positions."""
        image_groups: dict[tuple[int, ...], list[tuple[float, float]]] = {}
        for image, _, position in self._iter_image_field_positions(
            "determine grid size", require_images=True
        ):
            try:
                group_key = tuple(
                    int(self._get_element_text(image, tag))
                    for tag in ("Row", "Col", "ChannelID", "PlaneID")
                )
            except (ValueError, TypeError):
                continue
            image_groups.setdefault(group_key, []).append(position)

        if not image_groups:
            raise OperaPhenixXmlContentError("Could not determine grid size from XML data")

        # Preserve the first multi-image group's precedence on partial exports;
        # an acquisition consisting solely of singleton groups is also geometry.
        groups = tuple(image_groups.values())
        positions = next((group for group in groups if len(group) > 1), groups[0])
        x_positions, y_positions = zip(*positions)
        epsilon = 1e-10
        columns = len(np.unique(np.round(np.array(x_positions) / epsilon) * epsilon))
        rows = len(np.unique(np.round(np.array(y_positions) / epsilon) * epsilon))
        logger.info("Determined grid size from positions: %dx%d", columns, rows)
        return (columns, rows)

    def get_pixel_size(self) -> float:
        """
        Extract pixel size from the XML.

        The pixel size is stored in ImageResolutionX/Y elements with Unit="m".

        Returns:
            Pixel size in micrometers (μm)

        Raises:
            OperaPhenixXmlParseError: If XML is not parsed
            OperaPhenixXmlContentError: If pixel size cannot be determined or parsed
        """
        root = self.require_root("determine pixel size")

        for tag_name in ("ImageResolutionX", "ImageResolutionY"):
            resolution = root.find(f".//{self.namespace}{tag_name}")
            if resolution is None or not resolution.text:
                continue
            try:
                pixel_size = float(resolution.text) * 1e6
                logger.info("Found pixel size from %s: %.4f μm", tag_name, pixel_size)
                return pixel_size
            except ValueError as e:
                logger.warning(
                    "Could not parse pixel size from %s (invalid number format): %s",
                    tag_name,
                    e,
                )
            except TypeError as e:
                logger.warning(
                    "Could not parse pixel size from %s (wrong type): %s",
                    tag_name,
                    e,
                )

        raise OperaPhenixXmlContentError(
            "Pixel size not found or could not be parsed in XML"
        )

    def _get_element_text(self, parent_elem, tag_name: str) -> Optional[str]:
        """Helper method to get element text with namespace."""
        elem = parent_elem.find(f"{self.namespace}{tag_name}")
        return elem.text if elem is not None else None

    def _get_field_position(
        self, image: ET.Element
    ) -> Optional[Tuple[int, Tuple[float, float]]]:
        """Decode one finite Harmony stage position for grid and remapping readers."""
        field_id_text = self._get_element_text(image, "FieldID")
        if field_id_text is None:
            return None
        pos_x_text = self._get_element_text(image, "PositionX")
        pos_y_text = self._get_element_text(image, "PositionY")
        if pos_x_text is None or pos_y_text is None:
            return None
        try:
            field_id = int(field_id_text)
            position = (float(pos_x_text), float(pos_y_text))
        except (ValueError, TypeError) as error:
            logger.debug("Skipping field with invalid position data: %s", error)
            return None
        if not np.isfinite(position).all():
            logger.debug("Skipping field %d with nonfinite position: %s", field_id, position)
            return None
        return field_id, position

    def detect_orphan_fields(
        self,
        positions: Dict[int, Tuple[float, float]],
        distance_threshold_multiplier: float = 3.0,
    ) -> set:
        """
        Detect orphan fields that are significantly far from the main grid.

        An orphan field is one whose distance to its nearest neighbor is much larger
        than the typical spacing between fields in the grid.

        Args:
            positions: Dictionary mapping field IDs to (x, y) position tuples
            distance_threshold_multiplier: How many times the median spacing to consider orphan

        Returns:
            set: Set of field IDs that are orphans
        """
        if len(positions) < 3:
            return set()  # Need at least 3 fields to detect orphans

        # Calculate distance from each field to its nearest neighbor
        field_ids = list(positions.keys())
        nearest_distances = {}

        for field_id in field_ids:
            x1, y1 = positions[field_id]
            min_dist = float("inf")

            for other_id in field_ids:
                if other_id == field_id:
                    continue
                x2, y2 = positions[other_id]
                dist = np.sqrt((x2 - x1) ** 2 + (y2 - y1) ** 2)
                min_dist = min(min_dist, dist)

            nearest_distances[field_id] = min_dist

        # Calculate median nearest-neighbor distance
        distances = list(nearest_distances.values())
        median_distance = np.median(distances)

        # Fields with nearest-neighbor distance > threshold are orphans
        threshold = median_distance * distance_threshold_multiplier
        orphans = {fid for fid, dist in nearest_distances.items() if dist > threshold}

        if orphans:
            logger.warning(
                f"Detected {len(orphans)} orphan field(s): {sorted(orphans)}"
            )
            logger.warning(
                f"Median field spacing: {median_distance:.6f}, threshold: {threshold:.6f}"
            )
            for fid in sorted(orphans):
                logger.warning(
                    f"  Field {fid}: nearest neighbor distance = {nearest_distances[fid]:.6f}"
                )

        return orphans

    def get_field_positions(
        self, exclude_orphans: bool = False
    ) -> Dict[int, Tuple[float, float]]:
        """Extract field IDs and their X,Y positions from Index.xml."""
        field_positions: Dict[int, Tuple[float, float]] = {}
        for _, field_id, position in self._iter_image_field_positions(
            "extract field positions"
        ):
            field_positions.setdefault(field_id, position)

        if exclude_orphans and len(field_positions) > 2:
            orphans = self.detect_orphan_fields(field_positions)
            if orphans:
                logger.info(
                    f"Excluding {len(orphans)} orphan field(s) from mapping: {sorted(orphans)}"
                )
                field_positions = {
                    fid: pos
                    for fid, pos in field_positions.items()
                    if fid not in orphans
                }

        return field_positions

    def sort_fields_by_position(
        self, positions: Dict[int, Tuple[float, float]]
    ) -> list:
        """
        Sort fields based on their positions in a raster pattern starting from the top.
        All rows go left-to-right in a consistent raster scan pattern.

        Args:
            positions: Dictionary mapping field IDs to (x, y) position tuples

        Returns:
            list: Field IDs sorted in raster pattern order starting from the top
        """
        if not positions:
            return []

        # Get all unique x and y coordinates
        x_coords = sorted(set(pos[0] for pos in positions.values()))
        y_coords = sorted(
            set(pos[1] for pos in positions.values()), reverse=True
        )  # Reverse to get top row first

        # Create a grid of field IDs
        grid = {}
        for field_id, (x, y) in positions.items():
            # Find the closest x and y coordinates in our sorted lists
            x_idx = x_coords.index(x)
            y_idx = y_coords.index(y)  # This will now map top row to index 0
            grid[(x_idx, y_idx)] = field_id

        # Debug output to help diagnose field mapping issues
        logger.info("Field position grid:")
        for y_idx in range(len(y_coords)):
            row_str = ""
            for x_idx in range(len(x_coords)):
                field_id = grid.get((x_idx, y_idx), 0)
                row_str += f"{field_id:3d} "
            logger.info(row_str)

        # Sort field IDs by row (y) then column (x)
        # Use raster pattern: all rows go left-to-right in a consistent pattern
        sorted_field_ids = []
        for y_idx in range(len(y_coords)):
            row_fields = []
            # All rows go left to right in a raster pattern
            x_range = range(len(x_coords))

            for x_idx in x_range:
                if (x_idx, y_idx) in grid:
                    row_fields.append(grid[(x_idx, y_idx)])
            sorted_field_ids.extend(row_fields)

        return sorted_field_ids

    def get_field_id_mapping(self, exclude_orphans: bool = True) -> Dict[int, int]:
        """
        Generate a mapping from original field IDs to new field IDs based on position data.

        Args:
            exclude_orphans: If True, exclude orphan fields from the mapping

        Returns:
            dict: Mapping of original field IDs to new field IDs
        """
        # Get field positions (excluding orphans if requested)
        field_positions = self.get_field_positions(exclude_orphans=exclude_orphans)

        # Sort fields by position
        sorted_field_ids = self.sort_fields_by_position(field_positions)

        # Create mapping from original to new field IDs
        return {field_id: i + 1 for i, field_id in enumerate(sorted_field_ids)}



logger = logging.getLogger(__name__)

class OperaPhenixMetadataHandler(DiskImageFileListingMetadataHandler):
    """
    Metadata handler for Opera Phenix microscopes.

    Handles finding and parsing Index.xml files for Opera Phenix microscopes.
    """

    def __init__(self, filemanager: FileManager):
        """
        Initialize the metadata handler.

        Args:
            filemanager: FileManager instance for file operations.
        """
        super().__init__()
        self.filemanager = filemanager

    # Legacy mode has been completely purged

    def find_metadata_file(self):
        """
        Find the Index.xml file in the plate directory.

        Returns:
            Path to the Index.xml file

        Raises:
            FileNotFoundError: If no Index.xml file is found
        """
        dataset_root = Path(self.dataset_root)

        if not dataset_root.exists():
            raise FileNotFoundError(f"Plate path does not exist: {dataset_root}")

        # Check for Index.xml in the plate directory
        index_xml = dataset_root / "Index.xml"
        if index_xml.exists():
            return index_xml

        # Check for Index.xml in the Images directory
        images_dir = dataset_root / "Images"
        if images_dir.exists():
            index_xml = images_dir / "Index.xml"
            if index_xml.exists():
                return index_xml

        # No recursive search - only check root and Images directories
        raise FileNotFoundError(
            f"Index.xml not found in {dataset_root} or {dataset_root}/Images. "
            "Opera Phenix metadata requires Index.xml file."
        )

    def _open_xml_parser(self) -> OperaPhenixXmlParser:
        """Locate and open the Index.xml parser for the bound dataset root."""
        return self.create_xml_parser(self.find_metadata_file())

    def get_grid_dimensions(self):
        """
        Get grid dimensions for stitching from Index.xml file.

        Returns:
            Tuple of (grid_rows, grid_cols) for MIST compatibility

        Raises:
            FileNotFoundError: If no Index.xml file is found
            OperaPhenixXmlParseError: If the XML cannot be parsed
            OperaPhenixXmlContentError: If grid dimensions cannot be determined
        """
        grid_size = self._open_xml_parser().get_grid_size()

        # Validate the grid size
        if grid_size[0] <= 0 or grid_size[1] <= 0:
            raise ValueError(
                f"Invalid grid dimensions: {grid_size[0]}x{grid_size[1]}. "
                "Grid dimensions must be positive integers."
            )

        logger.info(
            "Grid size from Index.xml: %dx%d (cols x rows)", grid_size[0], grid_size[1]
        )
        # Return (rows, cols) for MIST compatibility instead of (cols, rows)
        return (grid_size[1], grid_size[0])

    def get_pixel_size(self):
        """
        Get the pixel size from Index.xml file.

        Returns:
            Pixel size in micrometers

        Raises:
            FileNotFoundError: If no Index.xml file is found
            OperaPhenixXmlParseError: If the XML cannot be parsed
            OperaPhenixXmlContentError: If pixel size cannot be determined
        """
        pixel_size = self._open_xml_parser().get_pixel_size()

        # Validate the pixel size
        if pixel_size <= 0:
            raise ValueError(
                f"Invalid pixel size: {pixel_size}. "
                "Pixel size must be a positive number."
            )

        logger.info("Pixel size from Index.xml: %.4f μm", pixel_size)
        return pixel_size

    def component_value_set(
        self,
    ) -> MetadataComponentValueSet:
        """Return channel labels declared by Opera Phenix Index.xml."""

        try:
            xml_parser = self._open_xml_parser()

            # Extract channel information
            channel_mapping: dict[str, str | None] = {}

            # Look for channel entries in the XML
            # Opera Phenix stores channel info in multiple places, try the most common
            root = xml_parser.require_root("retrieve channel metadata")
            namespace = xml_parser.namespace

            # Find channel entries with ChannelName elements
            channel_entries = root.findall(f".//{namespace}Entry[@ChannelID]")
            for entry in channel_entries:
                channel_id = entry.get("ChannelID")
                channel_name_elem = entry.find(f"{namespace}ChannelName")

                if channel_id and channel_name_elem is not None:
                    channel_name = channel_name_elem.text
                    if channel_name:
                        channel_mapping[channel_id] = channel_name

            channel_values = channel_mapping or None

        except Exception as e:
            logger.debug(
                f"Could not extract channel names from Opera Phenix metadata: {e}"
            )
            channel_values = None
        return MetadataComponentValueSet.from_partial(
            ((Microscopy.Channel, channel_values),)
        )

    def create_xml_parser(self, xml_path: Union[str, Path]):
        """
        Create an OperaPhenixXmlParser for the given XML file.

        Args:
            xml_path: Path to the XML file

        Returns:
            OperaPhenixXmlParser: Parser for the XML file

        Raises:
            FileNotFoundError: If the XML file does not exist
        """
        xml_path = Path(xml_path)
        if not xml_path.exists():
            raise FileNotFoundError(f"XML file does not exist: {xml_path}")
        return OperaPhenixXmlParser(xml_path)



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

    def parse_filename(self, filename: str) -> Optional[FilenameParseResult]:
        """Parse an Opera Phenix filename to extract all components, including placeholders."""
        basename = os.path.basename(filename)
        match = self._pattern.match(basename)
        if not match:
            logger.warning("Regex match failed for basename: '%s'", basename)
            return None
        row, col, site_str, z_str, channel_str, sk_str, ext = match.groups()
        return self._build_parse_result(
            well=f"R{int(row):02d}C{int(col):02d}",
            site=self._parse_optional_int_component(site_str),
            channel=self._parse_optional_int_component(channel_str),
            z_index=self._parse_optional_int_component(z_str),
            timepoint=self._parse_optional_int_component(sk_str),
            extension=ext,
        )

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

    def extract_component_coordinates(self, component_value: str) -> Tuple[str, str]:
        """Extract (row, column) coordinates from an Opera Phenix well identifier ('R03C04' or 'A01')."""
        if not component_value:
            raise ValueError(f"Invalid component format: {component_value}")

        match = self._well_pattern.match(component_value)
        if match:
            row_num = int(match.group(1))
            col_num = int(match.group(2))
            return chr(ord("A") + row_num - 1), f"{col_num:02d}"

        return super().extract_component_coordinates(component_value)


logger = logging.getLogger(__name__)


class OperaPhenixHandler(ImagesRootDatasetSource, VirtualMappingSource):
    """
    DatasetSource implementation for Opera Phenix systems.

    This handler combines the OperaPhenix filename parser with its
    corresponding metadata handler. It guarantees aligned behavior
    for plate structure parsing, metadata extraction, and any optional
    post-processing steps required after workspace setup.
    """

    # Explicit microscope type for proper registration
    source_name = "opera_phenix"
    metadata_handler_class = OperaPhenixMetadataHandler

    # Class attribute for automatic metadata handler registration (set after class definition)
    # metadata handler class assigned post-definition


    def __init__(self, filemanager: FileManager, pattern_format: Optional[str] = None):
        self.parser = OperaPhenixFilenameParser(
            filemanager, pattern_format=pattern_format
        )
        self.metadata_handler = OperaPhenixMetadataHandler(filemanager)
        super().__init__(parser=self.parser, metadata_handler=self.metadata_handler)

    # Uses default workspace initialization from base class

    def _collect_virtual_workspace_mapping(
        self, dataset_root: Path, filemanager: FileManager
    ) -> tuple[dict[str, object], Path]:
        """Build Opera Phenix virtual workspace mapping using plate-relative paths."""
        logger.info(
            f"🔄 BUILDING VIRTUAL MAPPING: Opera Phenix field remapping for {dataset_root}"
        )

        # Opera Phenix images are always in Images/ subdirectory
        image_dir = dataset_root / self.root_dir

        # Default to empty field mapping (no remapping)
        field_mapping = {}

        # Try to load field mapping from Index.xml if available
        xml_parser = None
        try:
            index_xml = filemanager.find_file_recursive(
                dataset_root, "Index.xml", Backend.DISK.value
            )
            if index_xml:
                xml_parser = OperaPhenixXmlParser(index_xml)
                field_mapping = xml_parser.get_field_id_mapping()
                logger.debug("Loaded field mapping from Index.xml: %s", field_mapping)
            else:
                logger.debug("Index.xml not found. Using default field mapping.")
        except Exception as e:
            logger.error("Error loading Index.xml: %s", e)
            logger.debug("Using default field mapping due to error.")

        if xml_parser:
            num_filled = self._fill_missing_images(image_dir, filemanager)
            if num_filled > 0:
                logger.info(
                    f"Created {num_filled} placeholder images for autofocus failures"
                )

        # Get all image files in the directory (including newly created placeholders)
        image_files = filemanager.list_image_files(image_dir, Backend.DISK.value)

        # Initialize mapping dict (PLATE-RELATIVE paths)
        workspace_mapping = {}

        # Process each file
        for file_path in image_files:
            # FileManager should return strings, but handle Path objects too
            if isinstance(file_path, str):
                file_name = os.path.basename(file_path)
            elif isinstance(file_path, Path):
                file_name = file_path.name
            else:
                # Skip any unexpected types
                logger.warning(
                    "Unexpected file path type: %s", type(file_path).__name__
                )
                continue

            # Parse file metadata
            metadata = self.parser.parse_filename(file_name)
            if metadata is None:
                continue
            original_field_id = metadata.value_for(Microscopy.Site)
            if original_field_id is None:
                continue

            # Remap the field ID using the spatial layout
            new_field_id = field_mapping.get(original_field_id, original_field_id)

            # Construct the new filename with proper padding
            new_name = self.parser.construct_filename(
                metadata.with_value(
                    Microscopy.Site,
                    new_field_id,
                )
            )

            # Build PLATE-RELATIVE mapping (no workspace directory)
            # Use .as_posix() to ensure forward slashes on all platforms (Windows uses backslashes with str())
            virtual_relative = (Path("Images") / new_name).as_posix()
            real_relative = (Path("Images") / file_name).as_posix()
            workspace_mapping[virtual_relative] = SourcePixelRef(
                backend=Backend.DISK.value,
                backend_address=real_relative,
            )

        logger.info(
            f"Built {len(workspace_mapping)} virtual path mappings for Opera Phenix"
        )

        return workspace_mapping, image_dir

    def _fill_missing_images(
        self,
        image_dir: Path,
        filemanager: FileManager,
    ) -> int:
        """Fill missing images with black pixels by detecting gaps in continuous sequences."""
        actual_file_paths = filemanager.list_image_files(image_dir, Backend.DISK.value)
        if not actual_file_paths:
            return 0

        wells, channels, sites, z_indices, timepoints = set(), set(), set(), set(), set()
        actual_combinations = set()
        has_timepoint = None
        sample_metadata = None

        for file_path in actual_file_paths:
            filename = os.path.basename(file_path)
            metadata = self.parser.parse_filename(filename)
            if not metadata:
                logger.warning(f"Could not parse filename: {filename}")
                continue
            if sample_metadata is None:
                sample_metadata = metadata

            well = metadata.value_for(Microscopy.Well)
            channel = metadata.value_for(Microscopy.Channel)
            site = metadata.value_for(Microscopy.Site)
            z_index = metadata.value_for(Microscopy.ZIndex)
            timepoint = metadata.value_for(Microscopy.Timepoint)

            if well:
                wells.add(well)
            if channel is not None:
                channels.add(channel)
            if site is not None:
                sites.add(site)
            if z_index is not None:
                z_indices.add(z_index)
            if timepoint is not None:
                timepoints.add(timepoint)
                has_timepoint = True
            elif has_timepoint is None:
                has_timepoint = False

            actual_combinations.add((well, channel, site, z_index, timepoint))

        if not wells or not channels or not sites:
            logger.warning(
                "Could not extract sufficient dimension information from filenames"
            )
            return 0

        if not z_indices:
            z_indices.add(1)
        if not timepoints and has_timepoint:
            timepoints.add(1)

        expected_combinations = set(
            product(wells, channels, sites, z_indices, timepoints or (None,))
        )
        missing_combinations = expected_combinations - actual_combinations
        if not missing_combinations:
            return 0

        logger.info(
            f"Found {len(missing_combinations)} missing images in continuous sequence"
        )
        missing_files = [
            self.parser.construct_filename(
                sample_metadata.with_values(
                    (
                        (Microscopy.Well, well),
                        (Microscopy.Channel, channel),
                        (Microscopy.Site, site),
                        (Microscopy.ZIndex, z_index),
                        (Microscopy.Timepoint, timepoint),
                    )
                ),
                site_padding=3,
                z_padding=3,
            )
            for well, channel, site, z_index, timepoint in missing_combinations
        ]

        try:
            first_image = filemanager.load(actual_file_paths[0], Backend.DISK.value)
            height, width = first_image.shape
            dtype = first_image.dtype
        except Exception as e:
            logger.warning(f"Could not load existing image for dimensions: {e}")
            height, width = 2160, 2160
            dtype = np.uint16

        black_image = np.zeros((height, width), dtype=dtype)
        created_count = 0
        skipped_count = 0
        for filename in missing_files:
            output_path = image_dir / filename
            if output_path.exists():
                logger.warning(
                    f"Image already exists, skipping to prevent data loss: {filename}"
                )
                skipped_count += 1
                continue
            filemanager.save(black_image, output_path, Backend.DISK.value)
            created_count += 1

        if skipped_count > 0:
            logger.warning(
                f"Skipped {skipped_count} existing files to prevent overwriting"
            )
        logger.info(
            f"Successfully created {created_count} missing images with black pixels"
        )
        return created_count
