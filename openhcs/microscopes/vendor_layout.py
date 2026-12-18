"""Vendor acquisition layouts opened through a virtual workspace mapping."""

from __future__ import annotations

import logging
import os
from abc import abstractmethod
from collections.abc import Mapping
from pathlib import Path

from arraypipe.source.image_metadata_interfaces import ImageMetadataHandler
from arraypipe.dataset_sources.source import DiskOnlyDatasetSource, FormatSpecificSource
from arraypipe.source.workspace_metadata import WorkspaceMetadataHandler
from arraypipe.io.virtual_workspace_metadata import AtomicMetadataWriter
from arraypipe.dataset_sources.workspace_metadata_config import get_metadata_path
from arraypipe.io.virtual_workspace_metadata_schema import FIELDS
from polystore.filemanager import FileManager
from polystore.metadata_writer import resolve_subdirectory_path
from polystore.virtual_workspace import SourcePixelRef

from polystore.constants import Backend
from openhcs.domains.microscopy.axes import Microscopy
from polystore.exceptions import MetadataNotFoundError

logger = logging.getLogger(__name__)


class VirtualMappingSource(FormatSpecificSource, DiskOnlyDatasetSource):
    """A vendor layout whose files are mapped to plane filenames in metadata.

    No workspace directory is created: the mapping lives in OpenHCS metadata
    and is read through the virtual workspace backend.
    """

    metadata_handler: ImageMetadataHandler

    @classmethod
    def supports_explicit_incomplete_export(cls) -> bool:
        return False

    @classmethod
    def source_selection_guidance(cls) -> str:
        """Explain that virtual-mapped vendor layouts require their complete export."""

        return (
            "Use only when this handler's complete detection contract succeeds. "
            "Parser recognition without the required vendor metadata is filename "
            "evidence, not a valid native dataset. Obtain the complete export, or "
            "treat independently decodable ordinary files through the declared-file "
            "fallback with explicit source semantics."
        )

    @abstractmethod
    def _collect_virtual_workspace_mapping(
        self, dataset_root: Path, filemanager: FileManager
    ) -> tuple[dict[str, object], Path]:
        """Build this layout's virtual workspace mapping and return ``(mapping, image_dir)``."""

    def save_virtual_workspace_metadata(
        self,
        dataset_root: Path,
        workspace_mapping: Mapping[str, SourcePixelRef],
    ) -> None:
        """Write a virtual workspace mapping and this source's facts to metadata."""

        metadata_path = get_metadata_path(dataset_root)
        metadata_dict = {
            FIELDS.WORKSPACE_MAPPING: {
                virtual_path: source_ref.to_workspace_mapping()
                for virtual_path, source_ref in workspace_mapping.items()
            },
            FIELDS.SOURCE_METADATA: self.metadata_handler.at(dataset_root).source_metadata_by_path(
                self.parser, workspace_mapping
            ),
            FIELDS.AVAILABLE_BACKENDS: {
                Backend.DISK.value: True,
                Backend.VIRTUAL_WORKSPACE.value: True,
            },
            FIELDS.SOURCE_HANDLER_NAME: self.source_name,
            FIELDS.SOURCE_FILENAME_PARSER_NAME: self.parser.__class__.__name__,
            FIELDS.GRID_DIMENSIONS: self.metadata_handler.at(dataset_root).get_grid_dimensions(
                ),
            FIELDS.PIXEL_SIZE: self.metadata_handler.at(dataset_root).get_metadata_pixel_size(
                ),
        }
        AtomicMetadataWriter().merge_subdirectory_metadata(
            metadata_path, {self.root_dir: metadata_dict}
        )
        logger.info(f"Saved virtual workspace metadata to {metadata_path}")

    def _build_virtual_mapping(self, dataset_root: Path, filemanager: FileManager) -> Path:
        """Write this layout's mapping to metadata and return the image directory."""
        dataset_root = Path(dataset_root)
        workspace_mapping, image_dir = self._collect_virtual_workspace_mapping(
            dataset_root, filemanager
        )
        self.save_virtual_workspace_metadata(dataset_root, workspace_mapping)
        return image_dir

    def initialize_workspace(self, dataset_root: Path, filemanager: FileManager) -> Path:
        dataset_root = Path(dataset_root)
        self.dataset_root = dataset_root
        self._build_virtual_mapping(dataset_root, filemanager)
        self._register_virtual_workspace_backend(dataset_root, filemanager)
        return self._normalize_mapped_filenames(dataset_root, filemanager)

    def _normalize_mapped_filenames(
        self,
        dataset_root: Path,
        filemanager: FileManager,
    ) -> Path:
        """Rename mapped files to their padded vendor spelling with a Z index."""


        metadata = WorkspaceMetadataHandler(filemanager).at(dataset_root)._load_metadata_dict()
        if FIELDS.SUBDIRECTORIES not in metadata:
            raise MetadataNotFoundError(
                f"'{FIELDS.SUBDIRECTORIES}' is missing from metadata for {dataset_root}."
            )
        subdir_with_mapping = next(
            (
                name
                for name, data in metadata[FIELDS.SUBDIRECTORIES].items()
                if FIELDS.WORKSPACE_MAPPING in data
            ),
            None,
        )
        if subdir_with_mapping is None:
            raise MetadataNotFoundError(
                f"No {FIELDS.WORKSPACE_MAPPING} found in metadata for {dataset_root}."
            )
        image_dir = resolve_subdirectory_path(subdir_with_mapping, dataset_root)

        backend_type = (
            Backend.VIRTUAL_WORKSPACE.value
            if Backend.VIRTUAL_WORKSPACE.value in filemanager.registry
            else Backend.DISK.value
        )
        rename_map = {}
        for file_path in filemanager.list_image_files(image_dir, backend_type):
            listed_name = os.path.basename(str(file_path))
            parsed = self.parser.parse_filename(listed_name)
            if not parsed:
                logger.warning("Could not parse filename: %s", listed_name)
                continue
            if (
                parsed.value_for(Microscopy.Site) is None
                or parsed.value_for(Microscopy.Channel) is None
            ):
                logger.warning("Missing site or channel in filename: %s", listed_name)
                continue
            z_index = parsed.value_for(Microscopy.ZIndex)
            new_name = self.parser.construct_filename(
                parsed.with_value(Microscopy.ZIndex, 1 if z_index is None else z_index)
            )
            if listed_name != new_name:
                rename_map[listed_name] = new_name

        for listed_name, new_name in rename_map.items():
            listed_path = Path(image_dir) / listed_name
            new_path = Path(image_dir) / new_name
            try:
                filemanager.ensure_directory(new_path.parent, Backend.DISK.value)
                filemanager.move(
                    listed_path, new_path, Backend.DISK.value, replace_symlinks=True
                )
            except Exception as e:
                logger.error("Error renaming %s to %s: %s", listed_path, new_path, e)
        return image_dir

