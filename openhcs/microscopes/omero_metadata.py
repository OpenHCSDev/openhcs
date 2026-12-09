"""OMERO filename parser and metadata handler."""

import logging
import re
from pathlib import Path
from typing import ClassVar

from polystore import (
    OMEROAddressComponent,
    OMEROPlaneAddress,
    OMEROPlaneFilenameTemplate,
    OMEROWellAddress,
)
from polystore.exceptions import MetadataNotFoundError
from polystore.filemanager import FileManager

from openhcs.constants.constants import Backend
from openhcs.core.components.parser_metaprogramming import FilenameParseResult
from openhcs.core.dataset_sources.filename_parser import FilenameParser
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.dataset_sources.metadata_component_values import MetadataComponentValueSet
from openhcs.domains.microscopy.axes import Microscopy


logger = logging.getLogger(__name__)


class OMEROMetadataHandler(MetadataHandler):
    GRID_DIMENSIONS_METADATA_KEY: ClassVar[str] = "openhcs.grid_dimensions"

    """
    Metadata handler that queries OMERO API for native metadata with caching.

    Does NOT read OpenHCS metadata files - uses OMERO's native metadata.
    Caches metadata per plate to avoid repeated OMERO queries.
    
    Retrieves OMERO connection from backend registry via filemanager (Option B pattern).
    """

    def __init__(self, filemanager: FileManager):
        super().__init__()
        self.filemanager = filemanager
        self._metadata_cache: dict[int, MetadataComponentValueSet] = {}

    def _get_omero_conn(self):
        """
        Get OMERO connection from backend registry.

        Retrieves the connection from the OMERO backend instance in the registry,
        using the backend's _get_connection() method which handles lazy connection
        management for multiprocessing compatibility.

        Returns:
            BlitzGateway connection instance

        Raises:
            RuntimeError: If OMERO backend cannot provide a connection
        """
        # Get OMERO backend from registry (via filemanager)
        omero_backend = self.filemanager.registry[Backend.OMERO_LOCAL.value]

        # Use the backend's connection retrieval method
        # This handles lazy connection management and multiprocessing
        try:
            conn = omero_backend._get_connection()
            return conn
        except Exception as e:
            raise RuntimeError(
                f"Failed to get OMERO connection from backend: {e}. "
                "Ensure OMERO backend is properly initialized with connection."
            ) from e

    def _load_plate_metadata(self, plate_id: int) -> MetadataComponentValueSet:
        """
        Load all metadata for a plate in one OMERO query (cached).

        Queries OMERO once per plate and caches results.
        Subsequent calls return cached data.
        """
        if plate_id in self._metadata_cache:
            return self._metadata_cache[plate_id]

        # Get connection from backend registry
        conn = self._get_omero_conn()

        plate = conn.getObject("Plate", plate_id)
        if not plate:
            raise ValueError(f"OMERO Plate not found: {plate_id}")

        # Get metadata from all wells to ensure complete coverage
        # (different wells might have different dimensions)
        all_channels: dict[str, str] = {}
        all_wells: dict[str, str] = {}
        max_z = 0
        max_t = 0

        for well in plate.listChildren():
            well_label = OMEROWellAddress(
                row_index=well.getRow(),
                column_index=well.getColumn(),
            ).label
            all_wells[well_label] = well_label
            well_sample = well.getWellSample(0)
            if well_sample:
                image = well_sample.getImage()

                # Collect channel names
                for i, channel in enumerate(image.getChannels()):
                    channel_index = str(i + 1)
                    if channel_index not in all_channels:
                        all_channels[channel_index] = (
                            channel.getLabel() or f"Channel {channel_index}"
                        )

                # Track max dimensions
                max_z = max(max_z, image.getSizeZ())
                max_t = max(max_t, image.getSizeT())

        metadata = MetadataComponentValueSet.from_partial(
            (
                (Microscopy.Channel, all_channels),
                (Microscopy.Well, all_wells),
                (
                    Microscopy.ZIndex,
                    {str(z + 1): f"Z{z + 1}" for z in range(max_z)},
                ),
                (
                    Microscopy.Timepoint,
                    {str(t + 1): f"T{t + 1}" for t in range(max_t)},
                ),
            )
        )

        # Cache it
        self._metadata_cache[plate_id] = metadata
        return metadata

    def find_metadata_file(self, dataset_root: str | Path) -> Path:
        """
        OMERO doesn't use metadata files, but detects based on /omero/ path pattern.

        Returns the dataset_root itself if it matches the OMERO virtual path pattern,
        otherwise raises MetadataNotFoundError.
        """
        dataset_root = Path(dataset_root)
        # OMERO plates use virtual paths like /omero/plate_123
        if str(dataset_root).startswith("/omero/plate_"):
            return dataset_root
        raise MetadataNotFoundError(
            f"OMERO plate path must use /omero/plate_<id>, got {dataset_root}"
        )

    def _extract_plate_id(self, dataset_root: str | Path | int) -> int:
        """
        Extract plate_id from various path formats.

        Handles:
        - int: plate_id directly
        - Path('/omero/plate_57'): extracts 57 from 'plate_57'
        - Path('/omero/plate_57_outputs'): extracts 57 from 'plate_57_outputs'

        Args:
            dataset_root: Plate identifier (int or Path)

        Returns:
            Plate ID as integer

        Raises:
            ValueError: If path format is invalid
        """
        if isinstance(dataset_root, int):
            return dataset_root

        # Extract from path: /omero/plate_57 or /omero/plate_57_outputs
        path_str = str(Path(dataset_root).name)  # Get just the filename part

        # Match 'plate_<id>' or 'plate_<id>_<suffix>'
        match = re.match(r"plate_(\d+)", path_str)
        if not match:
            raise ValueError(
                f"Invalid OMERO path format: {dataset_root}. Expected /omero/plate_<id> or /omero/plate_<id>_<suffix>"
            )

        return int(match.group(1))

    def component_value_set(
        self,
        dataset_root: str | Path | int,
    ) -> MetadataComponentValueSet:
        """Return one cached nominal metadata projection for the OMERO plate."""

        plate_id = self._extract_plate_id(dataset_root)
        return self._load_plate_metadata(plate_id)

    def get_grid_dimensions(self, dataset_root: str | Path | int) -> tuple[int, int]:
        """
        Extract grid dimensions from OMERO plate metadata.

        Grid dimensions should be stored in the plate's MapAnnotation under
        the key declared by ``GRID_DIMENSIONS_METADATA_KEY`` as ``rows,cols``.

        Returns:
            Tuple of (rows, cols) representing the grid dimensions
        """
        plate_id = self._extract_plate_id(dataset_root)
        conn = self._get_omero_conn()
        plate = conn.getObject("Plate", plate_id)

        if not plate:
            raise ValueError(f"OMERO Plate not found: {plate_id}")

        import omero.model  # Lazy import - only needed when OMERO is actually used

        for ann in plate.listAnnotations():
            if ann.OMERO_TYPE != omero.model.MapAnnotationI:
                continue
            for nv in ann.getMapValue():
                if nv.name == self.GRID_DIMENSIONS_METADATA_KEY:
                    rows, cols = map(int, nv.value.split(","))
                    logger.info(
                        "Found grid_dimensions (%s, %s) in OMERO metadata",
                        rows,
                        cols,
                    )
                    return (rows, cols)

        raise ValueError(
            f"OMERO Plate {plate_id} metadata does not declare "
            f"{self.GRID_DIMENSIONS_METADATA_KEY}."
        )

    def get_pixel_size(self, dataset_root: str | Path | int) -> float:
        """
        Get pixel size from OMERO image metadata.

        Queries the first image in the plate for pixel size.
        """
        plate_id = self._extract_plate_id(dataset_root)
        conn = self._get_omero_conn()
        plate = conn.getObject("Plate", plate_id)

        if not plate:
            raise ValueError(f"OMERO Plate not found: {plate_id}")

        for well in plate.listChildren():
            well_sample = well.getWellSample(0)
            if well_sample:
                image = well_sample.getImage()
                pixels = image.getPrimaryPixels()
                pixel_size_x = pixels.getPhysicalSizeX()
                if pixel_size_x:
                    return float(pixel_size_x)
                break

        raise ValueError(f"OMERO Plate {plate_id} does not declare pixel size.")

    def get_image_files(
        self, dataset_root: str | Path | int, all_subdirs: bool = False
    ) -> list[str]:
        """
        Get list of virtual filenames from OMERO backend.

        Delegates to OMEROLocalBackend.list_files() to generate virtual filenames.

        Args:
            dataset_root: Path to the plate folder or plate ID
            all_subdirs: Unused for OMERO (no subdirectories), kept for interface compatibility
        """
        plate_id = (
            dataset_root if isinstance(dataset_root, int) else int(Path(dataset_root).name)
        )

        # Get OMERO backend from registry
        omero_backend = self.filemanager.registry[Backend.OMERO_LOCAL.value]

        # Call list_files with plate_id to get virtual filenames
        virtual_files = omero_backend.list_files(str(plate_id), plate_id=plate_id)

        # Return just the basenames (they're already basenames from backend)
        return [Path(f).name for f in virtual_files]


OMERO_ADDRESS_AXES = (
    (OMEROAddressComponent.WELL, Microscopy.Well),
    (OMEROAddressComponent.SITE, Microscopy.Site),
    (OMEROAddressComponent.CHANNEL, Microscopy.Channel),
    (OMEROAddressComponent.Z_INDEX, Microscopy.ZIndex),
    (OMEROAddressComponent.TIMEPOINT, Microscopy.Timepoint),
)
"""PolyStore's OMERO address components bound to the microscopy axes."""


class OMEROFilenameParser(FilenameParser):
    """
    Parser for OMERO virtual filenames.

    OMERO backend generates filenames in standard format with ALL components:
    A01_s001_w1_z001_t001.tif

    PolyStore owns the virtual address declaration. This parser projects that
    declaration onto OpenHCS component metadata without copying its grammar.
    """

    @classmethod
    def can_parse(cls, filename: str) -> bool:
        """Check if this parser can parse the given filename."""
        return OMEROPlaneAddress.from_filename(filename) is not None

    def parse_filename(self, filename: str) -> FilenameParseResult | None:
        """Project one PolyStore OMERO filename template onto OpenHCS components."""

        template = OMEROPlaneFilenameTemplate.from_filename(filename)
        if template is None:
            return None
        values = dict(template.projected_values())
        return FilenameParseResult(
            ((axis, values[component]) for component, axis in OMERO_ADDRESS_AXES),
            extension=template.extension,
        )

    def construct_filename(self, components: FilenameParseResult) -> str:
        """
        Construct OMERO virtual filename.

        OMERO always generates complete filenames with all components.
        """
        return OMEROPlaneFilenameTemplate(
            (
                (component, components.value_for(axis))
                for component, axis in OMERO_ADDRESS_AXES
            ),
            extension=components.extension,
        ).filename()


    def extract_component_coordinates(self, component_value: str) -> tuple[str, str]:
        """Extract coordinates from well identifier (e.g., 'A01' → ('A', '01'))."""

        well = OMEROWellAddress.from_label(component_value)
        return well.row_label, f"{well.column_index + 1:02d}"
