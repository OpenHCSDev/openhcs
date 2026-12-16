from abc import ABC, abstractmethod
from datetime import datetime
from pathlib import Path
from typing import ClassVar
import uuid

from metaclass_registry import AutoRegisterMeta
from openhcs.microscopes.microscopy_filename_parser import MicroscopyFilenameParser


class SyntheticPlateGeneratorHost(ABC):
    """Nominal generator contract consumed by synthetic plate output formats."""

    output_dir: Path
    timepoint_dir: Path
    images_dir: Path
    grid_size: tuple[int, int]
    image_size: tuple[int, int]
    wavelengths: int
    z_stack_levels: int
    z_step_size: float
    wells: list[str]
    parser: MicroscopyFilenameParser

    @abstractmethod
    def _site_position(self, row: int, col: int) -> tuple[int, int]: ...
    @abstractmethod
    def _plane_components(
        self, well: str, site: int, channel: int, z_level: int
    ) -> dict: ...
    @staticmethod
    @abstractmethod
    def generate_opera_phenix_field_pattern(
        grid_rows: int, grid_cols: int
    ) -> dict[int, tuple[int, int]]: ...


class SyntheticPlateFormat(ABC, metaclass=AutoRegisterMeta):
    """Nominal microscope output layout for synthetic plate generation."""

    __registry__: ClassVar[dict[str, type["SyntheticPlateFormat"]]] = {}
    __registry_key__ = "format_name"
    __skip_if_no_key__ = True

    format_name: ClassVar[str | None] = None

    @classmethod
    def resolve(cls, format_name: str) -> type["SyntheticPlateFormat"]:
        try:
            return cls.__registry__[format_name]
        except KeyError as exc:
            raise ValueError(
                f"Unsupported synthetic microscopy format: {format_name!r}. "
                f"Expected one of {sorted(cls.__registry__)}."
            ) from exc

    @classmethod
    @abstractmethod
    def prepare_output_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        """Create format-specific plate directories on ``generator``."""

    @classmethod
    @abstractmethod
    def generate_metadata(
        cls, generator: SyntheticPlateGeneratorHost, plate_name: str
    ) -> Path:
        """Write format-specific plate metadata file."""

    @classmethod
    @abstractmethod
    def build_site_positions(
        cls, generator: SyntheticPlateGeneratorHost
    ) -> dict[int, tuple[int, int]]:
        """Return tile pixel origin coordinates indexed by 1-based site number."""

    @classmethod
    @abstractmethod
    def prepare_z_stack_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        """Prepare per-Z-level directories when multiple Z levels are generated."""

    @classmethod
    @abstractmethod
    def z_level_target_dir(
        cls, generator: SyntheticPlateGeneratorHost, z_level: int
    ) -> Path:
        """Return the directory where tiles for 1-based ``z_level`` are written."""


class ImageXpressSyntheticFormat(SyntheticPlateFormat):
    """ImageXpress synthetic plate layout."""

    format_name = "ImageXpress"

    @classmethod
    def prepare_output_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        generator.timepoint_dir = generator.output_dir / "TimePoint_1"
        generator.timepoint_dir.mkdir(parents=True, exist_ok=True)

    @classmethod
    def generate_metadata(
        cls, generator: SyntheticPlateGeneratorHost, plate_name: str
    ) -> Path:
        """Generate HTD file for ImageXpress plates."""
        htd_filename = f"{plate_name}.HTD"
        htd_path = generator.output_dir / htd_filename
        lines = [
            '"HTSInfoFile", Version 1.0',
            '    "Description", "Synthetic microscopy data for testing"',
            '    "PlateType", 6',
            '    "TimePoints", 1',
            f'    "ZSeries", {"TRUE" if generator.z_stack_levels > 1 else "FALSE"}',
            f'    "ZSteps", {generator.z_stack_levels}',
            '    "ZProjection", FALSE',
            '    "XWells", 4',
            '    "YWells", 3',
        ]
        for y in range(3):
            row_wells = [
                "TRUE" if f"{chr(65 + y)}{x + 1:02d}" in generator.wells else "FALSE"
                for x in range(4)
            ]
            lines.append(f'"WellsSelection{y + 1}", {", ".join(row_wells)}')
        lines.extend(
            (
                '"Sites", TRUE',
                f'"XSites", {generator.grid_size[1]}',
                f'"YSites", {generator.grid_size[0]}',
            )
        )
        site_row = ", ".join(["TRUE"] * generator.grid_size[1])
        for y in range(generator.grid_size[0]):
            lines.append(f'"SiteSelection{y + 1}", {site_row}')
        lines.extend(
            (
                '"Waves", TRUE',
                f'"NWavelengths", {generator.wavelengths}',
                '"PixelSizeUM", 0.65',
            )
        )
        for w in range(generator.wavelengths):
            lines.append(f'"WaveName{w + 1}", "W{w + 1}"')
            lines.append(f'"WaveCollect{w + 1}", 1')
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        lines.append(f'"UniquePlateIdentifier", "{plate_name}-{stamp}"')
        lines.append('"EndFile"')
        htd_content = "\n".join(lines)
        htd_path.write_text(htd_content, encoding="utf-8")
        (generator.timepoint_dir / htd_filename).write_text(
            htd_content, encoding="utf-8"
        )
        return htd_path

    @classmethod
    def build_site_positions(
        cls, generator: SyntheticPlateGeneratorHost
    ) -> dict[int, tuple[int, int]]:
        site_positions: dict[int, tuple[int, int]] = {}
        site_index = 1
        for row in range(generator.grid_size[0]):
            for col in range(generator.grid_size[1]):
                site_positions[site_index] = generator._site_position(row, col)
                site_index += 1
        return site_positions

    @classmethod
    def prepare_z_stack_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        for z in range(generator.z_stack_levels):
            z_level = z + 1
            zstep_dir = generator.timepoint_dir / f"ZStep_{z_level}"
            zstep_dir.mkdir(exist_ok=True)
            print(f"Created ZStep folder: {zstep_dir}")

    @classmethod
    def z_level_target_dir(
        cls, generator: SyntheticPlateGeneratorHost, z_level: int
    ) -> Path:
        return generator.timepoint_dir / f"ZStep_{z_level}"


class OperaPhenixSyntheticFormat(SyntheticPlateFormat):
    """Opera Phenix synthetic plate layout."""

    format_name = "OperaPhenix"

    @classmethod
    def prepare_output_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        generator.images_dir = generator.output_dir / "Images"
        generator.images_dir.mkdir(parents=True, exist_ok=True)
        generator.timepoint_dir = generator.images_dir

    @classmethod
    def generate_metadata(
        cls, generator: SyntheticPlateGeneratorHost, plate_name: str
    ) -> Path:
        """Generate Index.xml file for Opera Phenix format."""
        index_xml_path = generator.images_dir / "Index.xml"
        unique_id = str(uuid.uuid4())
        well_indices = [
            (well, ord(row_name) - ord("A") + 1, int(column_name))
            for well in generator.wells
            for row_name, column_name in (
                generator.parser.extract_component_coordinates(well),
            )
        ]
        pixel_size_meters = 1.1867525298988041e-06
        z_step_size_meters = generator.z_step_size * 1e-6
        site_count = generator.grid_size[0] * generator.grid_size[1]
        parts = [
            f"""<?xml version="1.0" encoding="utf-8"?>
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
        ]
        for _well, row, col in well_indices:
            parts.append(f'\n      <Well id="{row:02d}{col:02d}" />')
        parts.append("\n    </Plate>\n  </Plates>\n  <Wells>")
        for _well, row, col in well_indices:
            parts.append(
                f"\n    <Well>\n      <id>{row:02d}{col:02d}</id>"
                f"\n      <Row>{row}</Row>\n      <Col>{col}</Col>"
            )
            for site in range(1, site_count + 1):
                for channel in range(1, generator.wavelengths + 1):
                    for z in range(1, generator.z_stack_levels + 1):
                        parts.append(
                            f'\n      <Image id="{row:02d}{col:02d}K1F{site}P{z}R{channel}" />'
                        )
            parts.append("\n    </Well>")
        parts.append("\n      </Wells>\n      <Images>\n        <Map>")
        channel_specs = (
            ("HOECHST 33342", 375, 456, 0.03),
            ("Calcein", 488, 525, 0.05),
            ("Alexa 647", 647, 665, 0.1),
            ("FITC", 488, 525, 0.05),
            ("TRITC", 561, 590, 0.08),
            ("Cy5", 647, 665, 0.1),
        )
        for channel in range(1, generator.wavelengths + 1):
            ch_name, exc, em, exp = channel_specs[min(channel - 1, len(channel_specs) - 1)]
            parts.append(
                f"""
          <Entry ChannelID="{channel}">
            <ChannelName>{ch_name}</ChannelName>
            <ImageType>Signal</ImageType>
            <AcquisitionType>NonConfocal</AcquisitionType>
            <IlluminationType>Epifluorescence</IlluminationType>
            <ChannelType>Fluorescence</ChannelType>
            <ImageResolutionX Unit="m">{pixel_size_meters}</ImageResolutionX>
            <ImageResolutionY Unit="m">{pixel_size_meters}</ImageResolutionY>
            <ImageSizeX>{generator.image_size[0]}</ImageSizeX>
            <ImageSizeY>{generator.image_size[1]}</ImageSizeY>
            <BinningX>2</BinningX>
            <BinningY>2</BinningY>
            <MaxIntensity>65536</MaxIntensity>
            <CameraType>AndorZylaCam</CameraType>
            <MainExcitationWavelength Unit="nm">{exc}</MainExcitationWavelength>
            <MainEmissionWavelength Unit="nm">{em}</MainEmissionWavelength>
            <ObjectiveMagnification Unit="">10</ObjectiveMagnification>
            <ObjectiveNA Unit="">0.3</ObjectiveNA>
            <ExposureTime Unit="s">{exp}</ExposureTime>
            <OrientationMatrix>[[1.009457,0,0,34.3],[0,-1.009457,0,-15.1],[0,0,1.33,-6.014]]</OrientationMatrix>
            <CropArea>[[0,0],[2160,2160],[2160,2160]]</CropArea>
          </Entry>"""
            )
        parts.append(
            f"""
        </Map>
        <PixelSizeCalibration>
          <PixelSize Unit="µm">{pixel_size_meters * 1e6:.4f}</PixelSize>
          <MagnificationRatio>1.0</MagnificationRatio>
        </PixelSizeCalibration>"""
        )
        field_pattern = generator.generate_opera_phenix_field_pattern(
            generator.grid_size[0], generator.grid_size[1]
        )
        for well, row, col in well_indices:
            for site in range(1, site_count + 1):
                site_row, site_col = field_pattern[site]
                pos_x = 0.000576762 + site_col * 0.001
                pos_y = 0.000576762 + (generator.grid_size[0] - 1 - site_row) * 0.001
                for z in range(1, generator.z_stack_levels + 1):
                    pos_z = 0.0001 + (z - 1) * z_step_size_meters
                    abs_pos_z = 0.135809004 + (z - 1) * z_step_size_meters
                    for channel in range(1, generator.wavelengths + 1):
                        image_id = f"{row:02d}{col:02d}K1F{site}P{z}R{channel}"
                        url = generator.parser.construct_acquisition_filename(
                            generator._plane_components(well, site, channel, z)
                        )
                        parts.append(
                            f"""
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
                        )
        parts.append("\n      </Images>\n    </EvaluationInputData>")
        index_xml_path.write_text("".join(parts), encoding="utf-8")
        return index_xml_path

    @classmethod
    def build_site_positions(
        cls, generator: SyntheticPlateGeneratorHost
    ) -> dict[int, tuple[int, int]]:
        field_pattern = generator.generate_opera_phenix_field_pattern(
            generator.grid_size[0], generator.grid_size[1]
        )
        return {
            site_index: generator._site_position(*field_pattern[site_index])
            for site_index in range(
                1, generator.grid_size[0] * generator.grid_size[1] + 1
            )
        }

    @classmethod
    def prepare_z_stack_dirs(cls, generator: SyntheticPlateGeneratorHost) -> None:
        del generator
        print(
            "Opera Phenix format: all Z-stack images will be placed directly in the Images folder"
        )

    @classmethod
    def z_level_target_dir(
        cls, generator: SyntheticPlateGeneratorHost, z_level: int
    ) -> Path:
        del z_level
        return generator.timepoint_dir
