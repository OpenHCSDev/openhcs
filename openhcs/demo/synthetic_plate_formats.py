from abc import ABC, abstractmethod
from pathlib import Path
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta


class SyntheticPlateGeneratorHost(ABC):
    """Nominal generator contract consumed by synthetic plate output formats."""

    output_dir: Path
    timepoint_dir: Path
    images_dir: Path
    grid_size: tuple[int, int]
    z_stack_levels: int

    @abstractmethod
    def _generate_imagexpress_htd_file(self, plate_name: str) -> Path: ...
    @abstractmethod
    def _site_position(self, row: int, col: int) -> tuple[int, int]: ...
    @abstractmethod
    def generate_opera_phenix_index_xml(self, plate_name: str) -> Path: ...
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
        return generator._generate_imagexpress_htd_file(plate_name)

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
        return generator.generate_opera_phenix_index_xml(plate_name)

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
