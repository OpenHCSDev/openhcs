import logging
from pathlib import Path
from typing import Union

from arraypipe.dataset_sources.interfaces import DiskImageFileListingMetadataHandler
from arraypipe.dataset_sources.metadata_component_values import MetadataComponentValueSet
from polystore.filemanager import FileManager

from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.opera_phenix_xml_parser import OperaPhenixXmlParser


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
