"""Microscope format metadata and plane export mixin for SyntheticMicroscopyGenerator."""

from __future__ import annotations

from dataclasses import replace
from datetime import datetime
from pathlib import Path
from typing import Any
import uuid

import numpy as np
import tifffile

from arraypipe.dataset_sources.interfaces import ImageMetadataHandler
from arraypipe.dataset_sources.source import DatasetSource
from arraypipe.io.virtual_workspace_metadata import AtomicMetadataWriter
from arraypipe.io.virtual_workspace_metadata_schema import get_metadata_path
from arraypipe.source.plane_address import PlaneAddress
from arraypipe.source.source_metadata_records import source_metadata_dict
from arraypipe.source.source_projection import SourcePlaneProjection
from arraypipe.source.source_projection_set import (
    SourceProjectionMetadataSerializer,
    SourceProjectionSet,
)
from arraypipe.source.source_voxel_spacing import SourceVoxelSpacing
from polystore.constants import Backend
from polystore.virtual_workspace import SourcePixelRef

from openhcs.demo.synthetic_plate_formats import SyntheticPlateGeneratorHost
from openhcs.domains.microscopy.axes import Microscopy


class SyntheticMicroscopyFormatExportMixin(SyntheticPlateGeneratorHost):
    """Plate layout, HTD/Index.xml metadata, and TIFF plane serialization."""

    wells: list[str]
    wavelengths: int
    z_step_size: float
    image_size: tuple[int, int]
    tile_size: tuple[int, int]
    step_x: int
    step_y: int
    stage_error_px: int
    include_all_components: bool
    imagexpress_bioformats_compatible: bool
    skip_files: set[str]
    source_handler: DatasetSource
    parser: Any
    _source_planes: list[SourcePlaneProjection]
    _random: np.random.RandomState

    def _generate_imagexpress_htd_file(self, plate_name: str) -> Path:
        """Generate HTD file for ImageXpress plates."""
        htd_filename = f"{plate_name}.HTD"

        # Generate the main HTD file in the plate dir
        htd_path = self.output_dir / htd_filename

        # Basic HTD file content matching the format of real HTD files
        htd_content = f""""HTSInfoFile", Version 1.0
"Description", "Synthetic microscopy data for testing"
"PlateType", 6
"TimePoints", 1
"ZSeries", {"TRUE" if self.z_stack_levels > 1 else "FALSE"}
"ZSteps", {self.z_stack_levels}
"ZProjection", FALSE
"XWells", 4
"YWells", 3"""

        # Add wells selection (only the wells we're using are TRUE)
        for y in range(3):  # 3 rows (A, B, C)
            row_wells = []
            for x in range(4):  # 4 columns (1, 2, 3, 4)
                well = f"{chr(65+y)}{x+1:02d}"  # A01, A02, etc.
                row_wells.append("TRUE" if well in self.wells else "FALSE")
            htd_content += f"\n\"WellsSelection{y+1}\", {', '.join(row_wells)}"

        # Add sites information
        htd_content += '\n"Sites", TRUE'
        htd_content += f'\n"XSites", {self.grid_size[1]}'
        htd_content += f'\n"YSites", {self.grid_size[0]}'

        # Add site selection rows (all set to FALSE except the ones we're using)
        for y in range(self.grid_size[0]):
            row = []
            for x in range(self.grid_size[1]):
                row.append("TRUE")  # All sites are used in our synthetic data
            htd_content += f"\n\"SiteSelection{y+1}\", {', '.join(row)}"

        # Add wavelength information
        htd_content += '\n"Waves", TRUE'
        htd_content += f'\n"NWavelengths", {self.wavelengths}'
        htd_content += '\n"PixelSizeUM", 0.65'

        # Add wavelength names and collection flags
        for w in range(self.wavelengths):
            htd_content += f'\n"WaveName{w+1}", "W{w+1}"'
            htd_content += f'\n"WaveCollect{w+1}", 1'

        # Add unique identifier and end file marker
        htd_content += f"\n\"UniquePlateIdentifier\", \"{plate_name}-{datetime.now().strftime('%Y%m%d-%H%M%S')}\""
        htd_content += '\n"EndFile"'

        # Write HTD file in plate root directory
        with open(htd_path, "w") as f:
            f.write(htd_content)

        # For ImageXpress, also create a copy in the TimePoint directory
        timepoint_htd_path = self.timepoint_dir / htd_filename
        with open(timepoint_htd_path, "w") as f:
            f.write(htd_content)

        return htd_path

    @staticmethod
    def generate_opera_phenix_field_pattern(
        grid_rows: int, grid_cols: int
    ) -> dict[int, tuple[int, int]]:
        """
        Generate Opera Phenix center-first snake pattern for field IDs.

        Real Opera Phenix microscopes acquire fields starting from the center,
        then follow a snake/boustrophedon pattern skipping the center position.

        For 3x3 grid:
        2  3  4
        6  1  5
        7  8  9

        Args:
            grid_rows: Number of rows in the grid
            grid_cols: Number of columns in the grid

        Returns:
            dict: Mapping of field_id -> (row_idx, col_idx) in grid coordinates
        """
        # Calculate center position
        center_row = grid_rows // 2
        center_col = grid_cols // 2

        # Field 1 is always at center
        field_pattern = {1: (center_row, center_col)}

        field_id = 2

        # Snake pattern: even rows go left-to-right, odd rows go right-to-left
        for row in range(grid_rows):
            if row % 2 == 0:
                # Even row: left to right
                for col in range(grid_cols):
                    if (row, col) != (center_row, center_col):  # Skip center
                        field_pattern[field_id] = (row, col)
                        field_id += 1
            else:
                # Odd row: right to left
                for col in range(grid_cols - 1, -1, -1):
                    if (row, col) != (center_row, center_col):  # Skip center
                        field_pattern[field_id] = (row, col)
                        field_id += 1

        return field_pattern

    def generate_opera_phenix_index_xml(self, plate_name: str) -> Path:
        """Generate Index.xml file for Opera Phenix format."""
        # Create the Index.xml file in the Images directory
        index_xml_path = self.images_dir / "Index.xml"

        # Create a unique ID for the measurement
        unique_id = str(uuid.uuid4())

        # Extract row and column numbers from wells
        # Convert well names like 'A01' to row and column indices
        well_indices = []
        for well in self.wells:
            row_name, column_name = self.parser.extract_component_coordinates(well)
            row = ord(row_name) - ord("A") + 1
            col = int(column_name)
            well_indices.append((well, row, col))

        # Calculate pixel size in meters (for ImageResolutionX/Y)
        # Default is 0.65 µm, but we'll use a more realistic value for Opera Phenix
        pixel_size_meters = 1.1867525298988041e-06  # ~1.19 µm

        # Calculate Z-step size in meters
        z_step_size_meters = self.z_step_size * 1e-6  # Convert from µm to m

        # Start building the XML content
        xml_content = f"""<?xml version="1.0" encoding="utf-8"?>
<EvaluationInputData xmlns:xsd="http://www.w3.org/2001/XMLSchema" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" Version="1" xmlns="http://www.perkinelmer.com/PEHH/HarmonyV6">
  <User>Synthetic</User>
  <InstrumentType>Phenix</InstrumentType>
  <Plates>
    <Plate>
      <PlateID>{plate_name}</PlateID>
      <MeasurementID>{unique_id}</MeasurementID>
      <MeasurementStartTime>{datetime.now().isoformat()}-04:00</MeasurementStartTime>
      <n>{plate_name}</n>
      <PlateTypeName>96well</PlateTypeName>
      <PlateRows>8</PlateRows>
      <PlateColumns>12</PlateColumns>"""

        # Add wells
        for _well, row, col in well_indices:
            xml_content += f'\n      <Well id="{row:02d}{col:02d}" />'

        xml_content += "\n    </Plate>\n  </Plates>\n  <Wells>"

        # Add well details
        for _well, row, col in well_indices:
            xml_content += f"\n    <Well>\n      <id>{row:02d}{col:02d}</id>\n      <Row>{row}</Row>\n      <Col>{col}</Col>"

            # Add images for each site and channel
            for site in range(1, self.grid_size[0] * self.grid_size[1] + 1):
                for channel in range(1, self.wavelengths + 1):
                    for z in range(1, self.z_stack_levels + 1):
                        xml_content += f'\n      <Image id="{row:02d}{col:02d}K1F{site}P{z}R{channel}" />'

            xml_content += "\n    </Well>"

        # Add image details section
        xml_content += """
  </Wells>
  <Images>
    <Map>
      <Entry ChannelID="1">
        <ChannelName>HOECHST 33342</ChannelName>
        <ImageType>Signal</ImageType>
        <AcquisitionType>NonConfocal</AcquisitionType>
        <IlluminationType>Epifluorescence</IlluminationType>
        <ChannelType>Fluorescence</ChannelType>
        <ImageResolutionX Unit="m">{}</ImageResolutionX>
        <ImageResolutionY Unit="m">{}</ImageResolutionY>
        <ImageSizeX>{}</ImageSizeX>
        <ImageSizeY>{}</ImageSizeY>
        <BinningX>2</BinningX>
        <BinningY>2</BinningY>
        <MaxIntensity>65536</MaxIntensity>
        <CameraType>AndorZylaCam</CameraType>
        <MainExcitationWavelength Unit="nm">375</MainExcitationWavelength>
        <MainEmissionWavelength Unit="nm">456</MainEmissionWavelength>
        <ObjectiveMagnification Unit="">10</ObjectiveMagnification>
        <ObjectiveNA Unit="">0.3</ObjectiveNA>
        <ExposureTime Unit="s">0.03</ExposureTime>
        <OrientationMatrix>[[1.009457,0,0,34.3],[0,-1.009457,0,-15.1],[0,0,1.33,-6.014]]</OrientationMatrix>
        <CropArea>[[0,0],[2160,2160],[2160,2160]]</CropArea>
      </Entry>""".format(
            pixel_size_meters, pixel_size_meters, self.image_size[0], self.image_size[1]
        )

        # Add entries for each channel
        channel_names = ["Calcein", "Alexa 647", "FITC", "TRITC", "Cy5"]
        excitation_wavelengths = [488, 647, 488, 561, 647]
        emission_wavelengths = [525, 665, 525, 590, 665]
        exposure_times = [0.05, 0.1, 0.05, 0.08, 0.1]

        for channel in range(2, self.wavelengths + 1):
            channel_idx = min(
                channel - 2, len(channel_names) - 1
            )  # Ensure we don't go out of bounds
            xml_content += f"""
      <Entry ChannelID="{channel}">
        <ChannelName>{channel_names[channel_idx]}</ChannelName>
        <ImageType>Signal</ImageType>
        <AcquisitionType>NonConfocal</AcquisitionType>
        <IlluminationType>Epifluorescence</IlluminationType>
        <ChannelType>Fluorescence</ChannelType>
        <ImageResolutionX Unit="m">{pixel_size_meters}</ImageResolutionX>
        <ImageResolutionY Unit="m">{pixel_size_meters}</ImageResolutionY>
        <ImageSizeX>{self.image_size[0]}</ImageSizeX>
        <ImageSizeY>{self.image_size[1]}</ImageSizeY>
        <BinningX>2</BinningX>
        <BinningY>2</BinningY>
        <MaxIntensity>65536</MaxIntensity>
        <CameraType>AndorZylaCam</CameraType>
        <MainExcitationWavelength Unit="nm">{excitation_wavelengths[channel_idx]}</MainExcitationWavelength>
        <MainEmissionWavelength Unit="nm">{emission_wavelengths[channel_idx]}</MainEmissionWavelength>
        <ObjectiveMagnification Unit="">10</ObjectiveMagnification>
        <ObjectiveNA Unit="">0.3</ObjectiveNA>
        <ExposureTime Unit="s">{exposure_times[channel_idx]}</ExposureTime>
        <OrientationMatrix>[[1.009457,0,0,34.3],[0,-1.009457,0,-15.1],[0,0,1.33,-6.014]]</OrientationMatrix>
        <CropArea>[[0,0],[2160,2160],[2160,2160]]</CropArea>
      </Entry>"""

        # Add image information section
        xml_content += f"""
    </Map>
    <PixelSizeCalibration>
      <PixelSize Unit="µm">{pixel_size_meters * 1e6:.4f}</PixelSize>
      <MagnificationRatio>1.0</MagnificationRatio>
    </PixelSizeCalibration>"""

        # Generate Opera Phenix center-first snake pattern for field IDs
        field_pattern = self.generate_opera_phenix_field_pattern(
            self.grid_size[0], self.grid_size[1]
        )

        # Add detailed image information for each image
        for well, row, col in well_indices:
            for site in range(1, self.grid_size[0] * self.grid_size[1] + 1):
                # Get grid position for this field ID using Opera Phenix pattern
                site_row, site_col = field_pattern[site]

                # Calculate position in meters (typical Opera Phenix values)
                pos_x = 0.000576762 + site_col * 0.001  # X: left to right
                pos_y = (
                    0.000576762 + (self.grid_size[0] - 1 - site_row) * 0.001
                )  # Y: inverted (higher = top)

                for z in range(1, self.z_stack_levels + 1):
                    # Calculate Z position based on Z level
                    pos_z = 0.0001 + (z - 1) * z_step_size_meters
                    abs_pos_z = (
                        0.135809004 + (z - 1) * z_step_size_meters
                    )  # Arbitrary base Z position

                    for channel in range(1, self.wavelengths + 1):
                        # Create image ID
                        image_id = f"{row:02d}{col:02d}K1F{site}P{z}R{channel}"

                        # Create URL (filename)
                        url = self.parser.construct_acquisition_filename(
                            self._plane_components(well, site, channel, z)
                        )

                        # Add image element
                        xml_content += f"""
    <Image Version="1">
      <id>{image_id}</id>
      <State>Ok</State>
      <URL>{url}</URL>
      <Row>{row}</Row>
      <Col>{col}</Col>
      <FieldID>{site}</FieldID>
      <PlaneID>{z}</PlaneID>
      <TimepointID>1</TimepointID>
      <SequenceID>1</SequenceID>
      <GroupID>1</GroupID>
      <ChannelID>{channel}</ChannelID>
      <FlimID>1</FlimID>
      <PositionX Unit="m">{pos_x}</PositionX>
      <PositionY Unit="m">{pos_y}</PositionY>
      <PositionZ Unit="m">{pos_z}</PositionZ>
      <AbsPositionZ Unit="m">{abs_pos_z}</AbsPositionZ>
      <MeasurementTimeOffset Unit="s">0</MeasurementTimeOffset>
      <AbsTime>{datetime.now().isoformat()}-04:00</AbsTime>
    </Image>"""

        # Close the XML
        xml_content += """
  </Images>
</EvaluationInputData>"""

        # Write the XML file
        with open(index_xml_path, "w", encoding="utf-8") as f:
            f.write(xml_content)

        return index_xml_path

    def _calculate_image_size(
        self,
        grid_size: tuple[int, int],
        tile_size: tuple[int, int],
        overlap_percent: int,
        stage_error_px: int,
    ) -> tuple[int, int]:
        """Calculate the appropriate image size based on grid dimensions, tile size, and overlap."""
        step_x = int(tile_size[0] * (1 - overlap_percent / 100))
        step_y = int(tile_size[1] * (1 - overlap_percent / 100))
        min_width = step_x * (grid_size[1] - 1) + tile_size[0]
        min_height = step_y * (grid_size[0] - 1) + tile_size[1]
        margin = stage_error_px * 2
        width = min_width + margin
        height = min_height + margin
        return (width, height)

    def _site_position(self, row: int, col: int) -> tuple[int, int]:
        """Position a tile, preserving an exact grid when stage jitter is zero."""
        x = col * self.step_x
        y = row * self.step_y
        if self.stage_error_px > 0:
            x += int(self._random.randint(-self.stage_error_px, self.stage_error_px))
            y += int(self._random.randint(-self.stage_error_px, self.stage_error_px))
        return (
            max(0, min(x, self.image_size[0] - self.tile_size[0])),
            max(0, min(y, self.image_size[1] - self.tile_size[1])),
        )

    def _plane_components(
        self, well: str, site: int, channel: int, z_index: int
    ) -> Any:
        """Bind the complete acquisition address before physical spelling."""
        return self.parser.bind_declared_values(
            (
                (Microscopy.Well, well),
                (Microscopy.Site, site),
                (Microscopy.Channel, channel),
                (Microscopy.ZIndex, z_index),
                (Microscopy.Timepoint, 1),
            )
        )

    def _write_plane(
        self,
        tile: Any,
        target_dir: Path,
        well: str,
        site: int,
        channel: int,
        z_index: int,
    ) -> None:
        components = self._plane_components(well, site, channel, z_index)
        # The parser owns normalization (e.g. A01 input -> Opera R01C01).
        canonical_name = self.parser.construct_filename(components)
        parsed = self.parser.parse_filename(canonical_name)
        if parsed is None:
            raise ValueError(f"Declared parser cannot reopen {canonical_name!r}")
        address = PlaneAddress.from_component_values(parsed.declared_values())
        filename = self.parser.construct_acquisition_filename(
            components,
            include_all_components=self.include_all_components,
            plate_name=(
                self.output_dir.name
                if self.imagexpress_bioformats_compatible
                else None
            ),
            include_site=self.grid_size[0] * self.grid_size[1] > 1,
            include_channel=self.wavelengths > 1,
        )
        if filename in self.skip_files:
            print(f"  Skipped tile: {filename} (simulating missing image)")
            return
        filepath = target_dir / filename
        tifffile.imwrite(filepath, tile, compression=None)
        self._source_planes.append(
            SourcePlaneProjection(
                address=address,
                ref=SourcePixelRef(
                    backend=Backend.DISK.value,
                    backend_address=filepath.relative_to(self.output_dir).as_posix(),
                ),
            )
        )
        print(f"  Saved tile: {filepath}")

    def generate_openhcs_metadata(self, sub_dir: str = "images") -> Path:
        """
        Generate OpenHCS metadata file for the synthetic dataset.

        Calibration is decoded by the declared acquisition metadata owner, not
        supplied independently of the generated HTD/XML.
        """
        print("\nGenerating OpenHCS metadata...")

        # Serialize one typed authority: only planes actually written by this run.
        metadata_handler = self.source_handler.metadata_handler
        if not isinstance(metadata_handler, ImageMetadataHandler):
            raise TypeError(
                f"Expected ImageMetadataHandler, got {type(metadata_handler).__name__}"
            )
        spacing = metadata_handler.at(self.output_dir).source_voxel_spacing()
        pixel_size = SourceVoxelSpacing.require_physical_pixel_size((spacing,))
        calibrated_planes = []
        for plane in self._source_planes:
            source_metadata = source_metadata_dict(plane.source_metadata)
            spacing.merge_into(source_metadata, path=plane.ref.backend_address)
            calibrated_planes.append(replace(plane, source_metadata=source_metadata))
        projections = SourceProjectionSet(tuple(calibrated_planes))
        metadata = SourceProjectionMetadataSerializer(
            self.parser,
            image_extension=self.parser.DEFAULT_EXTENSION,
            path_prefix=sub_dir,
        ).metadata_dict(
            projections,
            source_handler_name=self.source_handler.source_name,
            source_filename_parser_name=type(self.parser).__name__,
            grid_dimensions=list(self.grid_size),
            pixel_size=pixel_size,
            available_backends={
                Backend.DISK.value: True,
                Backend.VIRTUAL_WORKSPACE.value: True,
            },
            main=True,
        )
        metadata_path = get_metadata_path(self.output_dir)
        AtomicMetadataWriter().replace_subdirectory_metadata(
            metadata_path, sub_dir, metadata
        )

        print(f"✓ Generated OpenHCS metadata: {metadata_path}")
        print(f"  - {len(projections.projections)} source planes")

        return metadata_path
