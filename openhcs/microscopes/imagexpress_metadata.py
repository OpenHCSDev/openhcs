"""ImageXpress filename parser and metadata handler."""

from __future__ import annotations

import logging
import math
import re
from pathlib import Path
from typing import Optional, Tuple

from arraypipe.components.parser_metaprogramming import (
    FilenameParseResult,
    format_filename_component,
)
from arraypipe.source.image_metadata_interfaces import DiskImageFileListingMetadataHandler
from arraypipe.dataset_sources.metadata_component_values import MetadataComponentValueSet
from polystore.exceptions import MetadataNotFoundError
from polystore.filemanager import FileManager

from polystore.constants import Backend
from openhcs.domains.microscopy.axes import Microscopy
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing
from typing import Final
from xml.etree import ElementTree
from arraypipe.source.source_binding_workspace import SourceMetadataEnricher
from arraypipe.dataset_sources.source_metadata import (
    DeclaredSourceMetadata,
    SourceMetadataMapping,
)
from polystore.source_tile_geometry import SourceTileGeometry
from polystore.tiff_header import TiffImageHeader
from openhcs.microscopes.microscopy_filename_parser import MicroscopyFilenameParser
from dataclasses import dataclass


_MICROMETER_UNITS: Final[tuple[str, ...]] = ("um", "µm", "μm")

@dataclass(frozen=True)
class ImageXpressTiffPlaneInfo:
    """Typed MetaMorph ``<MetaData><PlaneInfo>`` properties parsed from an ImageXpress TIFF."""

    path: Path
    header: TiffImageHeader
    spatial_calibration_x: str | None = None
    spatial_calibration_y: str | None = None
    spatial_calibration_units: str | None = None
    spatial_calibration_state: str | None = None
    offset_from_well_center_um_x: str | None = None
    offset_from_well_center_um_y: str | None = None
    site_x: str | None = None
    site_y: str | None = None

    @classmethod
    def read(cls, path: Path) -> ImageXpressTiffPlaneInfo | None:
        header = TiffImageHeader.read(path)
        if header is None or not header.description:
            return None
        description = header.description.lstrip()
        if not description.startswith("<MetaData"):
            return None
        root = ElementTree.fromstring(description)
        plane = root.find("PlaneInfo")
        if plane is None:
            return None
        props: dict[str, str] = {}
        for prop in plane:
            if prop.tag not in ("prop", "custom-prop"):
                continue
            key, value = prop.attrib["id"], prop.attrib["value"]
            if key in props and props[key] != value:
                raise ValueError(
                    f"Conflicting embedded TIFF property {key!r} in {path}."
                )
            props[key] = value
        return cls(
            path=path,
            header=header,
            spatial_calibration_x=props.get("spatial-calibration-x"),
            spatial_calibration_y=props.get("spatial-calibration-y"),
            spatial_calibration_units=props.get("spatial-calibration-units"),
            spatial_calibration_state=props.get("spatial-calibration-state"),
            offset_from_well_center_um_x=props.get("OffsetFromWellCenterUmX"),
            offset_from_well_center_um_y=props.get("OffsetFromWellCenterUmY"),
            site_x=props.get("SiteX"),
            site_y=props.get("SiteY"),
        )

    def has_spatial_calibration(self) -> bool:
        return any(
            value is not None
            for value in (
                self.spatial_calibration_x,
                self.spatial_calibration_y,
                self.spatial_calibration_units,
                self.spatial_calibration_state,
            )
        )

    def has_stage_geometry(self) -> bool:
        return any(
            value is not None
            for value in (
                self.offset_from_well_center_um_x,
                self.offset_from_well_center_um_y,
                self.site_x,
                self.site_y,
            )
        )

    def voxel_spacing(self) -> SourceVoxelSpacing | None:
        if not self.has_spatial_calibration():
            return None
        missing = tuple(
            name
            for name, value in (
                ("spatial-calibration-x", self.spatial_calibration_x),
                ("spatial-calibration-y", self.spatial_calibration_y),
                ("spatial-calibration-units", self.spatial_calibration_units),
                ("spatial-calibration-state", self.spatial_calibration_state),
            )
            if value is None
        )
        if missing:
            raise ValueError(
                f"Incomplete ImageXpress spatial calibration in {self.path}: {missing!r}."
            )
        assert self.spatial_calibration_state is not None
        assert self.spatial_calibration_units is not None
        assert self.spatial_calibration_y is not None
        assert self.spatial_calibration_x is not None
        if self.spatial_calibration_state != "on":
            raise ValueError(
                f"ImageXpress spatial calibration requires enabled calibration in {self.path}."
            )
        if self.spatial_calibration_units not in _MICROMETER_UNITS:
            raise ValueError(
                f"ImageXpress spatial calibration requires micrometer units in {self.path}."
            )
        return SourceVoxelSpacing(
            (
                float(self.spatial_calibration_y),
                float(self.spatial_calibration_x),
            )
        )

    def declared_tile_geometry_mapping(self) -> dict[str, str]:
        pairs = (
            ("OffsetFromWellCenterUmX", self.offset_from_well_center_um_x),
            ("OffsetFromWellCenterUmY", self.offset_from_well_center_um_y),
            ("SiteX", self.site_x),
            ("SiteY", self.site_y),
            ("spatial-calibration-x", self.spatial_calibration_x),
            ("spatial-calibration-y", self.spatial_calibration_y),
            ("spatial-calibration-units", self.spatial_calibration_units),
            ("spatial-calibration-state", self.spatial_calibration_state),
        )
        missing = [name for name, value in pairs if value is None]
        if missing:
            raise ValueError(
                f"Incomplete ImageXpress tile geometry in {self.path}: {missing!r}."
            )
        return {name: value for name, value in pairs if value is not None}

class ImageXpressTiffMetadataEnricher(SourceMetadataEnricher):
    """Interpret exact MetaMorph PlaneInfo properties on ordinary raw TIFFs.

    OffsetFromWellCenterUmX/Y are acquisition-relative stage positions. ImageXpress
    SiteX/Y increase along array X/Y; coordinates are converted independently by
    the declared micrometer-per-pixel X/Y calibration. These offsets establish
    exact acquisition placement, not correlation-derived registration.
    """

    registry_key = "imagexpress_tiff_source_metadata"

    def metadata_for_path(self, path: Path) -> SourceMetadataMapping:
        plane_info = ImageXpressTiffPlaneInfo.read(path)
        if plane_info is None or not plane_info.has_stage_geometry():
            return {}
        declared_mapping = plane_info.declared_tile_geometry_mapping()
        spacing = plane_info.voxel_spacing()
        if spacing is None:
            raise ValueError(
                f"Incomplete ImageXpress tile geometry in {path}: missing spatial calibration."
            )
        assert plane_info.site_x is not None
        assert plane_info.site_y is not None
        assert plane_info.offset_from_well_center_um_x is not None
        assert plane_info.offset_from_well_center_um_y is not None
        x_site, y_site = float(plane_info.site_x), float(plane_info.site_y)
        if (
            not x_site.is_integer()
            or not y_site.is_integer()
            or min(x_site, y_site) < 1
        ):
            raise ValueError(
                f"ImageXpress SiteX/Y must be positive integer coordinates in {path}."
            )
        header = plane_info.header
        if len(header.shape) != 2 or header.page_count != 1:
            raise ValueError(
                f"ImageXpress tile geometry requires a single 2D TIFF page in {path}."
            )
        geometry = SourceTileGeometry(
            x_pixels=float(plane_info.offset_from_well_center_um_x)
            / spacing.values_zyx[-1],
            y_pixels=float(plane_info.offset_from_well_center_um_y)
            / spacing.values_zyx[-2],
            row=int(y_site) - 1,
            column=int(x_site) - 1,
            width_pixels=int(header.shape[1]),
            height_pixels=int(header.shape[0]),
        )
        metadata = {SourceTileGeometry.metadata_field: geometry.as_metadata_value()}
        spacing.merge_into(metadata, path=str(path))
        DeclaredSourceMetadata.from_mapping(declared_mapping).merge_into(
            metadata,
            path=str(path),
        )
        return metadata



logger = logging.getLogger(__name__)


class ImageXpressFilenameParser(MicroscopyFilenameParser):
    """
    Parser for ImageXpress microscope filenames.

    Handles standard ImageXpress format filenames like:
    - A01_s001_w1.tif
    - A01_s1_w1_z1.tif
    """

    # Regular expression pattern for ImageXpress filenames
    # Supports: well, site, channel, z_index, timepoint
    # Also supports result files with suffixes like: A01_s001_w1_z001_t001_cell_counts_step7.json
    _pattern = re.compile(
        r"(?:.*?_)?([A-Z]\d+)(?:_s(\d+|\{[^\}]*\}))?(?:_w(\d+|\{[^\}]*\}))?(?:_z(\d+|\{[^\}]*\}))?(?:_t(\d+|\{[^\}]*\}))?(?:_.*?)?(\.\w+)?$"
    )

    # This is a string operation that doesn't perform actual file I/O
    # but is needed for filename parsing during runtime.
    def parse_filename(self, filename: str) -> Optional[FilenameParseResult]:
        """Parse an ImageXpress filename to extract all components, including extension."""
        match = self._pattern.match(Path(str(filename)).name)
        if not match:
            logger.debug("Could not parse ImageXpress filename: %s", filename)
            return None
        well, site_str, channel_str, z_str, t_str, ext = match.groups()
        # Missing MetaXpress site/z/timepoint tokens represent scalar axes.
        return self._build_parse_result(
            well=well,
            site=1 if site_str is None else self._parse_optional_int_component(site_str),
            channel=self._parse_optional_int_component(channel_str),
            z_index=1 if z_str is None else self._parse_optional_int_component(z_str),
            timepoint=1 if t_str is None else self._parse_optional_int_component(t_str),
            extension=ext,
        )

    def construct_filename(
        self,
        components: FilenameParseResult,
        site_padding: int = 3,
        z_padding: int = 3,
        timepoint_padding: int = 3,
        *,
        plate_name: str | None = None,
        include_site: bool = True,
        include_channel: bool = True,
    ) -> str:
        """Construct an ImageXpress filename from nominal component values."""

        well = components.required_value(Microscopy.Well)
        site = components.required_value(Microscopy.Site)
        channel = components.required_value(Microscopy.Channel)
        z_index = components.value_for(Microscopy.ZIndex)
        timepoint = components.value_for(Microscopy.Timepoint)

        parts = [f"{plate_name}_{well}" if plate_name is not None else well]

        if include_site:
            parts.append(f"_s{format_filename_component(site, site_padding)}")

        if include_channel:
            parts.append(f"_w{format_filename_component(channel)}")

        if z_index is not None:
            parts.append(f"_z{format_filename_component(z_index, z_padding)}")

        if timepoint is not None:
            parts.append(f"_t{format_filename_component(timepoint, timepoint_padding)}")

        base_name = "".join(parts)
        return f"{base_name}{components.extension}"

    def _acquisition_filename_arguments(
        self,
        components: FilenameParseResult,
        *,
        include_all_components: bool = False,
        plate_name: str | None = None,
        include_site: bool = True,
        include_channel: bool = True,
    ) -> tuple[FilenameParseResult, dict[str, object]]:
        """Own MetaXpress acquisition spelling, including folder-only Z axes."""
        if not include_all_components or plate_name is not None:
            components = components.with_values(
                ((Microscopy.ZIndex, None), (Microscopy.Timepoint, None))
            )
        return components, {
            "site_padding": 0 if plate_name is not None else 3,
            "plate_name": plate_name,
            "include_site": include_site if plate_name is not None else True,
            "include_channel": include_channel if plate_name is not None else True,
        }


class ImageXpressMetadataHandler(DiskImageFileListingMetadataHandler):
    """
    Metadata handler for ImageXpress microscopes.

    Handles finding and parsing HTD files for ImageXpress microscopes.
    Inherits fallback values from MetadataHandler ABC.
    """

    def __init__(self, filemanager: FileManager):
        """
        Initialize the metadata handler.

        Args:
            filemanager: FileManager instance for file operations.
        """
        super().__init__()  # Call parent's __init__ without parameters
        self.filemanager = filemanager  # Store filemanager as an instance attribute

    def _read_htd_content(
        self,
    ) -> str:
        htd_file = self.find_metadata_file()
        encodings_to_try = ("utf-8", "windows-1252", "latin-1", "cp1252", "iso-8859-1")

        for encoding in encodings_to_try:
            try:
                with open(htd_file, "r", encoding=encoding) as f:
                    return f.read()
            except UnicodeDecodeError:
                logger.debug("Failed to read HTD file with encoding: %s", encoding)

        raise ValueError(
            f"Could not read HTD file with any supported encoding: {encodings_to_try}"
        )

    def find_metadata_file(
        self,
    ) -> Path:
        """
        Find the HTD file for an ImageXpress plate.

        Args:
            dataset_root: Path to the plate folder
        Returns:
            Path to the HTD file

        Raises:
            MetadataNotFoundError: If no HTD file is found
            TypeError: If dataset_root is not a valid path type
        """
        # Ensure dataset_root is a Path object
        dataset_root = self.dataset_root
        if isinstance(dataset_root, str):
            dataset_root = Path(dataset_root)
        elif not isinstance(dataset_root, Path):
            raise TypeError(f"Expected str or Path, got {type(dataset_root).__name__}")

        # Ensure the path exists
        if not dataset_root.exists():
            raise FileNotFoundError(f"Plate path does not exist: {dataset_root}")

        # Use filemanager to list files
        # Pass the backend parameter as required by Clause 306 (Backend Positional Parameters)
        htd_files = self.filemanager.list_files(
            dataset_root, Backend.DISK.value, pattern="*.HTD"
        )
        if htd_files:
            for htd_file in htd_files:
                # Convert to Path if it's a string
                if isinstance(htd_file, str):
                    htd_file = Path(htd_file)

                if "plate" in htd_file.name.lower():
                    return htd_file

            # Return the first file
            first_file = htd_files[0]
            if isinstance(first_file, str):
                return Path(first_file)
            return first_file

        # Fail loudly if no HTD file is found
        raise MetadataNotFoundError(
            "No HTD or metadata file found. ImageXpressHandler requires declared metadata."
        )

    def get_grid_dimensions(
        self,
    ) -> Tuple[int, int]:
        """
        Get grid dimensions for stitching from HTD file.

        Args:
            dataset_root: Path to the plate folder
        Returns:
            (grid_rows, grid_cols) - UPDATED: Now returns (rows, cols) for MIST compatibility

        Raises:
            MetadataNotFoundError: If no HTD file is found
            ValueError: If grid dimensions cannot be determined from metadata
        """
        try:
            htd_content = self._read_htd_content()

            # Extract grid dimensions - try multiple formats
            # First try the new format with "XSites" and "YSites"
            cols_match = re.search(r'"XSites", (\d+)', htd_content)
            rows_match = re.search(r'"YSites", (\d+)', htd_content)

            # If not found, try the old format with SiteColumns and SiteRows
            if not (cols_match and rows_match):
                cols_match = re.search(r"SiteColumns=(\d+)", htd_content)
                rows_match = re.search(r"SiteRows=(\d+)", htd_content)

            if cols_match and rows_match:
                grid_size_x = int(cols_match.group(1))  # cols from metadata
                grid_size_y = int(rows_match.group(1))  # rows from metadata
                logger.info(
                    "Using grid dimensions from HTD file: %dx%d (cols x rows)",
                    grid_size_x,
                    grid_size_y,
                )
                # FIXED: Return (rows, cols) for MIST compatibility instead of (cols, rows)
                return grid_size_y, grid_size_x

            # Fail loudly if grid dimensions cannot be determined
            raise ValueError(
                f"Could not find grid dimensions in HTD metadata for {self.dataset_root}"
            )
        except Exception as e:
            # Fail loudly on any error
            raise ValueError(
                f"Error parsing ImageXpress grid dimensions for {self.dataset_root}: {e}"
            )

    def _htd_pixel_size(self) -> float | None:
        htd_content = self._read_htd_content()
        pixel_size_match = re.search(
            r'"(?:PixelSizeUM|PixelSizeMicrons|PixelSize)",\s*([0-9]+(?:\.[0-9]+)?)',
            htd_content,
        )
        if pixel_size_match:
            return float(pixel_size_match.group(1))
        return None

    def _tiff_voxel_spacing(self) -> SourceVoxelSpacing | None:
        dataset_root = Path(self.dataset_root)
        for rel_path in self.get_image_files():
            image_path = Path(rel_path)
            if not image_path.is_absolute():
                image_path = dataset_root / image_path
            plane_info = ImageXpressTiffPlaneInfo.read(image_path)
            if plane_info is None:
                continue
            spacing = plane_info.voxel_spacing()
            if spacing is not None:
                return spacing
        return None

    def source_voxel_spacing(self) -> SourceVoxelSpacing:
        """Project ImageXpress calibration from HTD or embedded MetaMorph TIFF XML."""
        htd_pixel_size = self._htd_pixel_size()
        if htd_pixel_size is not None:
            return SourceVoxelSpacing((htd_pixel_size, htd_pixel_size))
        tiff_spacing = self._tiff_voxel_spacing()
        if tiff_spacing is not None:
            return tiff_spacing
        raise ValueError(
            f"ImageXpress HTD and TIFF metadata do not declare pixel size for {self.dataset_root}"
        )

    def get_pixel_size(
        self,
    ) -> float:
        """Get pixel size in micrometers from ImageXpress HTD or embedded MetaMorph TIFF metadata."""
        spacing = self.source_voxel_spacing()
        y_um, x_um = spacing.values_zyx[-2], spacing.values_zyx[-1]
        if not math.isclose(y_um, x_um, rel_tol=1e-4):
            raise ValueError(
                f"ImageXpress TIFF metadata declares anisotropic pixel size "
                f"({y_um} um x {x_um} um) for {self.dataset_root}"
            )
        return float(x_um)

    def component_value_set(
        self,
    ) -> MetadataComponentValueSet:
        """Return the channel labels declared by ImageXpress HTD metadata."""

        htd_content = self._read_htd_content()
        channel_mapping: dict[str, str | None] = {}
        wave_pattern = re.compile(r'"WaveName(\d+)", "([^"]*)"')
        for wave_num, wave_name in wave_pattern.findall(htd_content):
            if wave_name:
                channel_mapping[wave_num] = wave_name
        return MetadataComponentValueSet.from_partial(
            ((Microscopy.Channel, channel_mapping or None),)
        )
