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
from openhcs.microscopes.opera_phenix_metadata import OperaPhenixMetadataHandler
import re
from typing import Tuple
from arraypipe.components.parser_metaprogramming import (
    FilenameParseResult,
    format_filename_component,
)
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.microscopy_filename_parser import MicroscopyFilenameParser
from openhcs.microscopes.opera_phenix_xml_parser import OperaPhenixXmlParser
from polystore.filemanager import FileManager
from polystore.virtual_workspace import SourcePixelRef
from openhcs.microscopes.vendor_layout import VirtualMappingSource
import numpy as np
from itertools import product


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
