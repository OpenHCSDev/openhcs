"""
ImageXpress microscope implementations for openhcs.

This module provides concrete implementations of FilenameParser and MetadataHandler
for ImageXpress microscopes.
"""

import logging
import re
from pathlib import Path
from typing import Optional

from openhcs.constants.constants import Backend
from polystore.filemanager import FileManager
from openhcs.core.dataset_sources.filename_parser import FilenameParserCapability
from openhcs.microscopes.imagexpress_metadata import (
    ImageXpressFilenameParser,
    ImageXpressMetadataHandler,
)
from openhcs.microscopes.vendor_layout import VirtualMappingSource
from openhcs.core.axes.axis_declarations import Axis
from openhcs.domains.microscopy.axes import Microscopy

logger = logging.getLogger(__name__)


class ImageXpressTimePointPaths(FilenameParserCapability):
    """TimePoint folders independently own the acquisition time coordinate."""

    _timepoint_folder_pattern = re.compile(r"TimePoint[_-]?(\d+)", re.IGNORECASE)

    @classmethod
    def indexed_folder_axis_patterns(
        cls,
    ) -> tuple[tuple[type[Axis], re.Pattern[str]], ...]:
        return (
            *super().indexed_folder_axis_patterns(),
            (Microscopy.Timepoint, cls._timepoint_folder_pattern),
        )


class ImageXpressZStepPaths(FilenameParserCapability):
    """ZStep folders independently own the acquisition depth coordinate."""

    _zstep_folder_pattern = re.compile(r"ZStep[_-]?(\d+)", re.IGNORECASE)

    @classmethod
    def indexed_folder_axis_patterns(
        cls,
    ) -> tuple[tuple[type[Axis], re.Pattern[str]], ...]:
        return (
            *super().indexed_folder_axis_patterns(),
            (Microscopy.ZIndex, cls._zstep_folder_pattern),
        )


class ImageXpressHandler(
    ImageXpressTimePointPaths, ImageXpressZStepPaths, VirtualMappingSource
):
    """
    DatasetSource implementation for Molecular Devices ImageXpress systems.

    This handler binds the ImageXpress filename parser and metadata handler,
    enforcing semantic alignment between file layout parsing and metadata resolution.
    """

    # Explicit microscope type for proper registration
    source_name = "imagexpress"
    metadata_handler_class = ImageXpressMetadataHandler

    # Class attribute for automatic metadata handler registration (set after class definition)


    def __init__(self, filemanager: FileManager, pattern_format: Optional[str] = None):
        # Initialize parser with filemanager, respecting its interface
        self.parser = ImageXpressFilenameParser(filemanager, pattern_format)
        self.metadata_handler = ImageXpressMetadataHandler(filemanager)
        super().__init__(parser=self.parser, metadata_handler=self.metadata_handler)

    @property
    def root_dir(self) -> str:
        """
        Root directory for ImageXpress virtual workspace preparation.

        Returns "." (plate root) because ImageXpress TimePoint/ZStep folders
        are flattened starting from the plate root, and virtual paths have no prefix.
        """
        return "."



    # Uses default workspace initialization from base class

    def _collect_virtual_workspace_mapping(
        self, dataset_root: Path, filemanager: FileManager
    ) -> tuple[dict[str, object], Path]:
        """Build ImageXpress virtual workspace mapping using plate-relative paths."""
        del filemanager
        logger.info(
            f"🔄 BUILDING VIRTUAL MAPPING: ImageXpress folder flattening for {dataset_root}"
        )

        workspace_mapping = self.acquisition_workspace_mapping(
            self.metadata_handler.get_image_files(dataset_root, all_subdirs=True),
            backend=Backend.DISK.value,
        )

        logger.info(
            f"Built {len(workspace_mapping)} virtual path mappings for ImageXpress"
        )

        return workspace_mapping, dataset_root
