from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from enum import StrEnum
from math import isfinite

from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.axes.axis_declarations import AxisFamily, StackAxis
from openhcs.core.source.common_runtime_value import CommonRuntimeValue
from openhcs.core.source.source_metadata import (
    SourceMetadataMapping,
    SourceMetadataValue,
)

SOURCE_VOXEL_SPACING_FIELD = "OpenHCSSourceVoxelSpacingZYX"


SOURCE_VOXEL_SPACING_UNIT_FIELD = "OpenHCSSourceVoxelSpacingUnit"


class SourceVoxelSpacingUnit(StrEnum):
    """Coordinate units own their projection into physical scalar calibration."""

    native_unit: str

    MICROMETERS = (
        "micrometers",
        lambda spacing: spacing.isotropic_xy_spacing,
        "micrometer",
        lambda spacing: spacing.values_zyx,
    )
    RELATIVE = "relative", lambda spacing: None, "dimensionless", lambda spacing: None
    PIXELS = "pixels", lambda spacing: None, "pixel", lambda spacing: None

    def __new__(
        cls,
        name: str,
        physical_projection: Callable[[SourceVoxelSpacing], float | None],
        native_unit: str,
        physical_coordinates: Callable[[SourceVoxelSpacing], tuple[float, ...] | None],
    ):
        member = str.__new__(cls, name)
        member._value_ = name
        member._physical_projection = physical_projection
        member.native_unit = native_unit
        member._physical_coordinates = physical_coordinates
        return member

    def physical_pixel_size(self, spacing: SourceVoxelSpacing) -> float | None:
        return self._physical_projection(spacing)

    def physical_coordinates(self, spacing: SourceVoxelSpacing) -> tuple[float, ...] | None:
        """Project coordinates only when this declaration establishes physical units."""
        return self._physical_coordinates(spacing)


@dataclass(frozen=True)
class SourceVoxelSpacing:
    """Source-pixel coordinates, ordered like arrays, with explicit unit semantics.

    Configured values are micrometers. CellProfiler NamesAndTypes coordinates are
    dimensionless ratios normalized by Y, not absolute physical calibration.
    """

    values_zyx: tuple[float, ...] = ()
    """Positive y/x or z/y/x spacing values; an empty tuple means unspecified spacing."""

    unit: SourceVoxelSpacingUnit = SourceVoxelSpacingUnit.MICROMETERS
    """Units of the configured spacing values.

    MICROMETERS specifies physical micrometers per pixel. Physical scalar
    measurements require equal X and Y spacing and consistent calibration across
    their image sources; Z spacing may differ. RELATIVE specifies dimensionless
    coordinate ratios, including CellProfiler spacing normalized by Y. Relative
    spacing and legacy spacing metadata without recorded units do not provide
    physical scalar calibration. An empty values tuple leaves spacing unspecified.
    PIXELS explicitly measures source-pixel coordinates; it does not establish
    physical calibration or authorize physical coordinate exports.
    """

    def __post_init__(self) -> None:
        normalized = tuple(float(value) for value in self.values_zyx)
        if any(not isfinite(value) or value <= 0 for value in normalized):
            raise ValueError("SourceVoxelSpacing values must be finite and positive.")
        if len(normalized) not in (0, 2, 3):
            raise ValueError(
                "SourceVoxelSpacing requires 2-D or 3-D spacing, got "
                f"{len(normalized)} values."
            )
        object.__setattr__(self, "values_zyx", normalized)

    @classmethod
    def coerce(
        cls, value: SourceVoxelSpacing | Sequence[float]
    ) -> SourceVoxelSpacing:
        """Retain nominal spacing or validate authored coordinate values."""
        return value if isinstance(value, cls) else cls(tuple(value))

    @classmethod
    def unit_pixels(cls, ndim: int = 2) -> SourceVoxelSpacing:
        """Return unit pixel spacing for ``ndim`` spatial axes."""
        return cls((1.0,) * ndim, unit=SourceVoxelSpacingUnit.PIXELS)

    @property
    def has_values(self) -> bool:
        return bool(self.values_zyx)

    @classmethod
    def from_source_metadata(
        cls,
        metadata: SourceMetadataMapping | None,
    ) -> SourceVoxelSpacing:
        if metadata is not None:
            present_metadata = metadata
            value = present_metadata.get(SOURCE_VOXEL_SPACING_FIELD)
            if value is None:
                return cls()
            if isinstance(value, Mapping):
                values = tuple(
                    float(value[axis])
                    for axis in ("z", "y", "x")
                    if axis in value and value[axis] is not None
                )
            else:
                values = tuple(
                    float(part) for part in str(value).split(",") if part.strip()
                )
            unit = SourceVoxelSpacingUnit(
                present_metadata.get(
                    SOURCE_VOXEL_SPACING_UNIT_FIELD,
                    SourceVoxelSpacingUnit.RELATIVE.value,
                )
            )
            return cls(values, unit=unit)
        return cls()

    @property
    def isotropic_xy_spacing(self) -> float | None:
        if not self.has_values:
            return None
        y, x = self.values_zyx[-2:]
        return x if x == y else None

    @classmethod
    def common_physical_pixel_size(
        cls, spacings: Iterable[SourceVoxelSpacing]
    ) -> float | None:
        """Project a uniformly calibrated source set; Z need not equal X/Y."""
        values = tuple(
            spacing.unit.physical_pixel_size(spacing) for spacing in spacings
        )
        unique = set(values)
        return values[0] if len(unique) == 1 and None not in unique else None

    @classmethod
    def common(cls, spacings: Iterable[SourceVoxelSpacing]) -> SourceVoxelSpacing:
        """Return a shared declared frame; absent/conflicting sources imply none.

        Numeric metadata compatibility values never establish a source frame.
        Individual payload declarations remain authoritative when frames differ.
        """

        spacing = CommonRuntimeValue.from_values(spacings).single
        return cls() if spacing is None else spacing

    @classmethod
    def metadata_pixel_size(cls, spacings: Iterable[SourceVoxelSpacing]) -> float:
        """Numeric legacy metadata view; physical artifacts validate coordinates.

        The existing uncalibrated compatibility value remains 1.0 where no
        uniform physical scalar exists. It does not establish micrometer units.
        """
        value = cls.common_physical_pixel_size(spacings)
        return 1.0 if value is None else value

    @classmethod
    def require_physical_pixel_size(
        cls, spacings: Iterable[SourceVoxelSpacing]
    ) -> float:
        value = cls.common_physical_pixel_size(spacings)
        if value is None:
            raise ValueError(
                "Physical scalar pixel size requires micrometer calibration, "
                "isotropic X/Y spacing, and agreement across every source. "
                "Relative coordinates and mixed or conflicting calibrations "
                "cannot provide this artifact."
            )
        return value

    def require_physical_coordinates(self) -> tuple[float, ...]:
        """Admit physical exports without treating pixel or relative units as micrometers."""
        coordinates = self.unit.physical_coordinates(self)
        if not coordinates:
            raise ValueError(
                "Physical coordinate export requires explicit micrometer spacing; "
                "pixel and relative analysis coordinates cannot provide it."
            )
        return coordinates

    def as_source_metadata_value(self) -> str:
        return ",".join(f"{value:.17g}" for value in self.values_zyx)

    def merge_into(
        self,
        target: dict[str, SourceMetadataValue],
        *,
        path: str,
    ) -> None:
        if not self.has_values:
            return
        existing = SourceVoxelSpacing.from_source_metadata(target)
        if existing.has_values and existing != self:
            raise RuntimeError(
                f"Conflicting source voxel spacing while parsing source candidate "
                f"{path!r}: {existing.values_zyx!r} != {self.values_zyx!r}."
            )
        target[SOURCE_VOXEL_SPACING_FIELD] = self.as_source_metadata_value()
        target[SOURCE_VOXEL_SPACING_UNIT_FIELD] = self.unit.value

    def with_missing_from(
        self,
        fallback: SourceVoxelSpacing,
    ) -> SourceVoxelSpacing:
        if self.has_values:
            return self
        return fallback

    def spacing_for_ndim(self, ndim: int) -> tuple[float, ...]:
        if ndim <= 0:
            raise ValueError("SourceVoxelSpacing ndim must be positive.")
        if not self.has_values:
            return (1.0,) * ndim
        if ndim > len(self.values_zyx):
            raise ValueError(
                f"Cannot project {len(self.values_zyx)}-D source voxel spacing "
                f"onto {ndim}-D data."
            )
        return self.values_zyx[-ndim:]

    def layer_coordinate_kwargs(
        self, axis_labels: Sequence[str]
    ) -> dict[str, tuple[float, ...] | tuple[str, ...]]:
        """Project source calibration onto semantic layer axes and payload bands."""
        labels = tuple(axis_labels)
        if (
            len(labels) < 2
            or labels[-2:] != ("y", "x")
            or len(set(labels)) != len(labels)
        ):
            raise ValueError(
                "Source calibration requires unique semantic axes ending in Y/X."
            )
        scale = [1.0] * len(labels)
        units = ["dimensionless"] * len(labels)
        scale[-2:] = self.spacing_for_ndim(2)
        units[-2:] = (self.native_coordinate_unit,) * 2
        stack_labels = tuple(
            axis.name
            for axis in AxisFamily.active().with_role(StackAxis)
            if axis.name in labels
        )
        if len(self.values_zyx) == 3 and stack_labels:
            z_axis = labels.index(stack_labels[0])
            scale[z_axis] = self.spacing_for_ndim(3)[0]
            units[z_axis] = self.native_coordinate_unit
        return {"scale": tuple(scale), "units": tuple(units)}

    @property
    def native_coordinate_unit(self) -> str:
        """Unknown calibration is pixels, never an inferred physical unit."""
        return self.unit.native_unit if self.has_values else "pixel"


@dataclass(kw_only=True)
class SourceVoxelSpacingFields:
    """Source-image voxel spacing carried by runtime payload metadata."""

    source_voxel_spacing: SourceVoxelSpacing = field(
        default_factory=SourceVoxelSpacing,
        metadata={ViewerWireField.IMAGE_METADATA: True},
    )

    def normalize_source_voxel_spacing_fields(self) -> None:
        self.source_voxel_spacing = SourceVoxelSpacing.coerce(self.source_voxel_spacing)
