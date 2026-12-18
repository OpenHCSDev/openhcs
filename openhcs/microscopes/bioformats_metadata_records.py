from __future__ import annotations

import dataclasses
import filecmp
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar, Mapping

from arraypipe.source.source_binding_workspace import PlaneStoreUnavailableError
from arraypipe.util.source_path_identity import absolute_source_path
from arraypipe.source.source_plane_dataset import SourcePlaneDataset
from arraypipe.source.source_projection_set import SourceDatasetDiagnostic
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing
from openhcs.domains.microscopy.geometry import GridIndexFields


BIOFORMATS_MANIFEST_FILENAME = "bioformats_spw.json"


class BioFormatsContainerOpenError(PlaneStoreUnavailableError):
    """Raised when Bio-Formats identifies but cannot open one container."""


@dataclass(frozen=True, kw_only=True)
class ImageIdImageNameMixin:
    """Shared image_id, image_name, source_files declarations."""

    __slots__ = ()

    image_id: str
    image_name: str | None
    source_files: tuple[Path, ...]
    series_index: int


@dataclass(frozen=True, slots=True, kw_only=True)
class BioFormatsPackedRgbSeriesExclusion(
    ImageIdImageNameMixin,
    SourceDatasetDiagnostic,
):
    """Exact packed-RGB reader series excluded from scalar-plane projection."""

    rgb_channel_count: int

    def __post_init__(self) -> None:
        source_files = tuple(
            sorted(
                {absolute_source_path(path) for path in self.source_files},
                key=str,
            )
        )
        if not source_files:
            raise ValueError("Packed-RGB exclusion requires reader-declared files.")
        image_id = str(self.image_id).strip()
        if not image_id:
            raise ValueError("Packed-RGB exclusion requires an OME Image.ID.")
        if isinstance(self.series_index, bool) or self.series_index < 0:
            raise TypeError(
                "Packed-RGB exclusion series_index must be a nonnegative integer."
            )
        if isinstance(self.rgb_channel_count, bool) or self.rgb_channel_count <= 1:
            raise TypeError("Packed-RGB exclusion rgb_channel_count must exceed one.")
        object.__setattr__(self, "source_files", source_files)
        object.__setattr__(self, "image_id", image_id)

    @property
    def message(self) -> str:
        """Return actionable user-facing exclusion guidance."""

        label = (
            self.image_id
            if self.image_name is None
            else f"{self.image_id} ({self.image_name})"
        )
        return (
            f"Bio-Formats series {self.series_index} {label} declares "
            f"{self.rgb_channel_count} packed RGB channels and was excluded from "
            "OpenHCS scalar source planes. View or extract that series with an "
            "RGB-capable tool; do not treat its packed channels as microscopy "
            "channel planes."
        )

    diagnostic_type: ClassVar[str] = "bioformats_packed_rgb_series_exclusion"

    def metadata_payload(self) -> Mapping[str, object]:
        """Serialize exact exclusion identity from declared fields."""

        payload: dict[str, object] = {"diagnostic_type": self.diagnostic_type}
        for f in dataclasses.fields(self):
            value = getattr(self, f.name)
            if isinstance(value, (list, tuple)) and value and isinstance(value[0], Path):
                payload[f.name] = [str(v) for v in value]
            else:
                payload[f.name] = value
        return payload


class BioFormatsNoScalarSourceError(PlaneStoreUnavailableError):
    """Raised when a store exposes only typed non-scalar source exclusions."""

    def __init__(
        self,
        exclusions: tuple[BioFormatsPackedRgbSeriesExclusion, ...],
    ) -> None:
        exclusions = tuple(exclusions)
        if not exclusions:
            raise ValueError("BioFormatsNoScalarSourceError requires typed exclusions.")
        self.exclusions = exclusions
        super().__init__(
            "Bio-Formats container exposes no scalar source planes. "
            + " ".join(exclusion.message for exclusion in exclusions)
        )


@dataclass(frozen=True, slots=True)
class BioFormatsPlane:
    """One exact OME C/Z/T coordinate and Bio-Formats plane index."""

    c: int
    z: int
    t: int
    index: int


@dataclass(frozen=True, slots=True)
class BioFormatsPixels:
    """Declared scalar axes for one OME Image/Pixels record."""

    size_c: int
    size_z: int
    size_t: int
    planes: tuple[BioFormatsPlane, ...]


@dataclass(frozen=True, slots=True, kw_only=True)
class BioFormatsImage(ImageIdImageNameMixin):
    """One reader series linked to an OME Image identity."""

    source_path: Path
    pixels: BioFormatsPixels
    channel_names: tuple[str | None, ...]
    source_voxel_spacing: SourceVoxelSpacing
    reader: str = "bioformats"

    @property
    def pixel_size(self) -> float:
        """Derive the existing numeric dataset view from the physical authority."""
        return SourceVoxelSpacing.metadata_pixel_size((self.source_voxel_spacing,))

    def __post_init__(self) -> None:
        if not self.image_id:
            raise ValueError("OME Image.ID cannot be empty.")
        if not self.source_files:
            raise ValueError("Bio-Formats image requires reader-declared used files.")
        expected = self.pixels.size_c * self.pixels.size_z * self.pixels.size_t
        if len(self.pixels.planes) != expected:
            raise ValueError(
                f"OME Image {self.image_id!r} lacks complete exact C/Z/T planes."
            )
        coordinates = {(plane.c, plane.z, plane.t) for plane in self.pixels.planes}
        reader_planes = {plane.index for plane in self.pixels.planes}
        if len(coordinates) != expected or len(reader_planes) != expected:
            raise ValueError(
                f"OME Image {self.image_id!r} has duplicate C/Z/T or reader planes."
            )
        if len(self.channel_names) != self.pixels.size_c:
            raise ValueError(
                f"OME Image {self.image_id!r} channel labels do not match SizeC."
            )


@dataclass(frozen=True, slots=True)
class BioFormatsWellSample:
    """Exact OME WellSample link to one OME Image."""

    sample_id: str
    image_id: str
    index: int


@dataclass(frozen=True, slots=True, kw_only=True)
class BioFormatsWell(GridIndexFields):
    """Exact OME Well coordinates and samples."""

    well_id: str
    samples: tuple[BioFormatsWellSample, ...]


@dataclass(frozen=True, slots=True)
class BioFormatsPlate:
    """One explicitly identified OME Plate."""

    plate_id: str
    name: str | None
    wells: tuple[BioFormatsWell, ...]


@dataclass(frozen=True, slots=True)
class BioFormatsContainerClaim:
    """Successful reader ownership used to classify failed nested entry points."""

    entrypoint: Path
    container_paths: frozenset[Path]

    @classmethod
    def from_dataset(
        cls,
        entrypoint: Path,
        dataset: SourcePlaneDataset,
    ) -> BioFormatsContainerClaim:
        """Project one successful dataset onto its physical container claim."""

        return cls(
            entrypoint=absolute_source_path(entrypoint),
            container_paths=frozenset(
                path
                for candidate in dataset.candidates
                for path in candidate.store_identity.container_paths
            ),
        )

    def proves_redundant_failed_entrypoint(self, candidate: Path) -> bool:
        """Return whether this claim proves a failed nested descriptor is redundant."""

        candidate = absolute_source_path(candidate)
        if (
            self.entrypoint.name != candidate.name
            or self.entrypoint.parent not in candidate.parents
            or not any(
                candidate.parent in path.parents for path in self.container_paths
            )
        ):
            return False
        try:
            return (
                self.entrypoint.stat().st_size == candidate.stat().st_size
                and filecmp.cmp(self.entrypoint, candidate, shallow=False)
            )
        except OSError as exc:
            raise PlaneStoreUnavailableError(
                f"Could not compare container entry points {self.entrypoint} and "
                f"{candidate}."
            ) from exc
