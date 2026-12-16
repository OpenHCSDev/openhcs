"""Production authority for bounded synthetic plate generation profiles."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class SyntheticPlateFormat(str, Enum):
    """Synthetic plate filename/metadata formats supported by the generator."""

    IMAGE_XPRESS = "ImageXpress"
    OPERA_PHENIX = "OperaPhenix"


@dataclass(frozen=True, slots=True)
class SyntheticPlateGenerationParameters:
    """Concrete parameters accepted by the synthetic microscopy generator."""

    grid_rows: int = 2
    grid_cols: int = 2
    tile_width: int = 128
    tile_height: int = 128
    overlap_percent: int = 10
    stage_error_px: int = 2
    wavelengths: int = 2
    z_stack_levels: int = 1
    num_cells: int = 80
    shared_cell_fraction: float = 0.95
    partition_values: tuple[str, ...] = ("A01",)
    format: SyntheticPlateFormat = SyntheticPlateFormat.IMAGE_XPRESS
    openhcs_format: bool = False
    include_all_components: bool = True
    random_seed: int | None = 1
    sample_file_limit: int = 20


@dataclass(frozen=True, slots=True)
class SyntheticPlateGenerationProfile:
    """Supported synthetic generation profile shared by agent and transport."""

    default_request: SyntheticPlateGenerationParameters
    supported_formats: tuple[SyntheticPlateFormat, ...]
    max_grid_rows: int = 8
    max_grid_cols: int = 8
    max_tile_width: int = 2048
    max_tile_height: int = 2048
    max_overlap_percent: int = 80
    max_stage_error_px: int = 128
    max_wavelengths: int = 8
    max_z_stack_levels: int = 16
    max_partition_values: int = 96
    max_num_cells: int = 10_000
    max_sample_file_limit: int = 10_000

    @classmethod
    def default(cls) -> SyntheticPlateGenerationProfile:
        return cls(
            default_request=SyntheticPlateGenerationParameters(),
            supported_formats=tuple(SyntheticPlateFormat),
        )

    def format_from_value(
        self,
        value: SyntheticPlateFormat | str,
    ) -> SyntheticPlateFormat:
        synthetic_format = SyntheticPlateFormat(value)
        if synthetic_format not in self.supported_formats:
            raise ValueError(
                f"Unsupported synthetic plate format: {synthetic_format.value!r}."
            )
        return synthetic_format

    def validate(self, request: SyntheticPlateGenerationParameters) -> None:
        for name, value, minimum, maximum in (
            ("grid_rows", request.grid_rows, 1, self.max_grid_rows),
            ("grid_cols", request.grid_cols, 1, self.max_grid_cols),
            ("tile_width", request.tile_width, 1, self.max_tile_width),
            ("tile_height", request.tile_height, 1, self.max_tile_height),
            ("overlap_percent", request.overlap_percent, 0, self.max_overlap_percent),
            ("stage_error_px", request.stage_error_px, 0, self.max_stage_error_px),
            ("wavelengths", request.wavelengths, 1, self.max_wavelengths),
            ("z_stack_levels", request.z_stack_levels, 1, self.max_z_stack_levels),
            ("num_cells", request.num_cells, 0, self.max_num_cells),
            ("shared_cell_fraction", request.shared_cell_fraction, 0.0, 1.0),
            ("sample_file_limit", request.sample_file_limit, 0, self.max_sample_file_limit),
        ):
            self._bounded_number(name, value, minimum=minimum, maximum=maximum)
        if not request.partition_values:
            raise ValueError("partition_values must contain at least one value.")
        if len(request.partition_values) > self.max_partition_values:
            raise ValueError(
                f"partition_values must not contain more than {self.max_partition_values} entries."
            )
        for partition_value in request.partition_values:
            if not partition_value:
                raise ValueError("partition_values must not contain empty values.")
        self.format_from_value(request.format)

    @staticmethod
    def _bounded_number(
        name: str,
        value: int | float,
        *,
        minimum: int | float,
        maximum: int | float,
    ) -> None:
        if isinstance(value, bool) or not (minimum <= value <= maximum):
            raise ValueError(f"{name} must be between {minimum} and {maximum}.")


SYNTHETIC_PLATE_GENERATION_PROFILE = SyntheticPlateGenerationProfile.default()
