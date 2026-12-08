"""BioFormats store metadata models, plate/well records, and container claims."""

from __future__ import annotations

import dataclasses
import filecmp
from dataclasses import dataclass
from pathlib import Path
from typing import Any, ClassVar, Mapping

from polystore.bioformats_storage import BioFormatsPlaneRef
from polystore.virtual_workspace import SourcePixelRef

from openhcs.constants.constants import Backend
from openhcs.core.dataset_sources.plane_stores import (
    PlaneStoreAmbiguityError,
    PlaneStoreUnavailableError,
)
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from openhcs.core.source.source_matching import with_source_component_metadata
from openhcs.core.source.source_path_identity import absolute_source_path
from openhcs.core.source.source_plane_dataset import SourcePlaneDataset
from openhcs.core.source.source_projection_set import SourceDatasetDiagnostic
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.bioformats_well_key import BIOFORMATS_WELL_KEYS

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

    def metadata_payload(self) -> Mapping[str, Any]:
        """Serialize exact exclusion identity from declared fields."""

        payload: dict[str, Any] = {"diagnostic_type": self.diagnostic_type}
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


@dataclass(frozen=True, slots=True)
class BioFormatsWell:
    """Exact OME Well coordinates and samples."""

    well_id: str
    row: int
    column: int
    samples: tuple[BioFormatsWellSample, ...]


@dataclass(frozen=True, slots=True)
class BioFormatsPlate:
    """One explicitly identified OME Plate."""

    plate_id: str
    name: str | None
    wells: tuple[BioFormatsWell, ...]


@dataclass(frozen=True, slots=True)
class BioFormatsStoreMetadata:
    """Reader metadata for one physical Bio-Formats container."""

    root: Path
    images: tuple[BioFormatsImage, ...]
    plates: tuple[BioFormatsPlate, ...] = ()
    declared_dataset_id: str | None = None
    excluded_series: tuple[BioFormatsPackedRgbSeriesExclusion, ...] = ()

    def source_dataset(self) -> SourcePlaneDataset:
        """Emit exact generic source planes without filename interpretation."""

        if not self.images:
            if self.excluded_series:
                raise BioFormatsNoScalarSourceError(self.excluded_series)
            raise PlaneStoreUnavailableError(
                "Bio-Formats metadata contains no OME Images."
            )
        if len(self.plates) > 1:
            plate_ids = tuple(plate.plate_id for plate in self.plates)
            raise PlaneStoreAmbiguityError(
                "One Bio-Formats container declares multiple OME Plate.ID values "
                f"{plate_ids!r}. OpenHCS requires one embedded dataset identity per "
                "submitted plate root; extract or select one plate into each root "
                "before initialization. Source bindings select planes only after "
                "dataset identity is established."
            )
        image_by_id: dict[str, BioFormatsImage] = {}
        for image in self.images:
            if image.image_id in image_by_id:
                raise PlaneStoreUnavailableError(
                    f"Duplicate OME Image.ID {image.image_id!r}."
                )
            image_by_id[image.image_id] = image

        if self.plates:
            plate = self.plates[0]
            dataset_identity = SourceDatasetIdentity(plate.plate_id)
            sample_groups = self._plate_sample_groups(plate, image_by_id)
        else:
            dataset_identity = (
                SourceDatasetIdentity(self.declared_dataset_id)
                if self.declared_dataset_id is not None
                else SourceDatasetIdentity.for_root(self.root)
            )
            sample_groups = tuple(
                (
                    image,
                    image.image_id,
                    OpenHCSPlaneAddress.component_token(
                        _relative_path(self.root, image.source_path)
                    ),
                    str(image.series_index + 1),
                    _relative_path(self.root, image.source_path),
                    image.image_name,
                )
                for image in self.images
            )

        candidates = tuple(
            candidate
            for image, sample_id, well, site, well_label, site_label in sample_groups
            for candidate in self._image_candidates(
                image,
                dataset_identity=dataset_identity,
                sample_id=sample_id,
                well=well,
                site=site,
                well_label=well_label,
                site_label=site_label,
            )
        )
        pixel_sizes = {image.pixel_size for image in self.images}
        if len(pixel_sizes) != 1:
            raise PlaneStoreUnavailableError(
                f"Bio-Formats stores declare conflicting pixel sizes: {pixel_sizes!r}."
            )
        return SourcePlaneDataset(
            root=self.root,
            identity=dataset_identity,
            candidates=candidates,
            pixel_size=pixel_sizes.pop(),
            diagnostics=self.excluded_series,
        )

    def _plate_sample_groups(
        self,
        plate: BioFormatsPlate,
        image_by_id: Mapping[str, BioFormatsImage],
    ) -> tuple[tuple[BioFormatsImage, str, str, str, str, str | None], ...]:
        groups: list[tuple[BioFormatsImage, str, str, str, str, str | None]] = []
        well_ids: set[str] = set()
        sample_ids: set[str] = set()
        referenced_images: set[str] = set()
        excluded_by_image_id = {
            exclusion.image_id: exclusion for exclusion in self.excluded_series
        }
        for well in plate.wells:
            if well.well_id in well_ids:
                raise PlaneStoreUnavailableError(
                    f"Duplicate OME Well.ID {well.well_id!r}."
                )
            well_ids.add(well.well_id)
            well_key = BIOFORMATS_WELL_KEYS.key_from_one_based(
                well.row + 1,
                well.column + 1,
            )
            for sample in well.samples:
                if sample.sample_id in sample_ids:
                    raise PlaneStoreUnavailableError(
                        f"Duplicate OME WellSample.ID {sample.sample_id!r}."
                    )
                if sample.image_id in referenced_images:
                    raise PlaneStoreUnavailableError(
                        f"OME Image.ID {sample.image_id!r} has multiple WellSamples."
                    )
                try:
                    image = image_by_id[sample.image_id]
                except KeyError as exc:
                    exclusion = excluded_by_image_id.get(sample.image_id)
                    if exclusion is not None:
                        raise PlaneStoreUnavailableError(
                            "OME WellSample "
                            f"{sample.sample_id!r} references a packed-RGB image that "
                            "cannot be excluded as ancillary. "
                            f"{exclusion.message}"
                        ) from exc
                    raise PlaneStoreUnavailableError(
                        f"OME WellSample references missing Image.ID {sample.image_id!r}."
                    ) from exc
                sample_ids.add(sample.sample_id)
                referenced_images.add(sample.image_id)
                groups.append(
                    (
                        image,
                        sample.sample_id,
                        well_key,
                        str(sample.index + 1),
                        well_key,
                        None,
                    )
                )
        unreferenced = set(image_by_id).difference(referenced_images)
        if unreferenced:
            raise PlaneStoreAmbiguityError(
                "OME Plate leaves scalar Images without WellSamples: "
                f"{sorted(unreferenced)!r}. Their well/site identity is undefined; "
                "repair the embedded OME links or submit those images as a separate "
                "non-plate dataset."
            )
        return tuple(groups)

    def _image_candidates(
        self,
        image: BioFormatsImage,
        *,
        dataset_identity: SourceDatasetIdentity,
        sample_id: str,
        well: str,
        site: str,
        well_label: str | None,
        site_label: str | None,
    ) -> tuple[SourceCandidate, ...]:
        container_paths = tuple(
            sorted(
                {
                    absolute_source_path(image.source_path),
                    *(absolute_source_path(path) for path in image.source_files),
                },
                key=str,
            )
        )
        source_path = absolute_source_path(image.source_path)
        backend_source = _relative_path(self.root, source_path)
        filter_paths = tuple(
            value
            for path in container_paths
            for value in _physical_path_identities(self.root, path)
        )
        candidates = []
        for plane in image.pixels.planes:
            address = OpenHCSPlaneAddress(
                (
                    (Microscopy.Well, well),
                    (Microscopy.Site, site),
                    (Microscopy.Channel, str(plane.c)),
                    (Microscopy.ZIndex, str(plane.z)),
                    (Microscopy.Timepoint, str(plane.t)),
                )
            )
            metadata: dict[str, object] = {
                "ome_image_id": image.image_id,
                "ome_sample_id": sample_id,
            }
            image.source_voxel_spacing.merge_into(metadata, path=backend_source)
            if self.plates:
                metadata["ome_plate_id"] = self.plates[0].plate_id
            for component, value in address.component_values().items():
                metadata = with_source_component_metadata(metadata, component, value)
            if image.reader == "npy":
                source_ref = SourcePixelRef(
                    backend=Backend.DISK.value,
                    backend_address=_relative_path(self.root, source_path),
                    source_axis_indices=(plane.t - 1, plane.z - 1, plane.c - 1),
                )
                source_axis_shape = (
                    image.pixels.size_t,
                    image.pixels.size_z,
                    image.pixels.size_c,
                )
            else:
                source_ref = SourcePixelRef(
                    backend=Backend.BIOFORMATS.value,
                    backend_address=BioFormatsPlaneRef(
                        source_path=backend_source,
                        series_index=image.series_index,
                        plane_index=plane.index,
                    ).to_backend_address(),
                )
                source_axis_shape = ()
            candidates.append(
                SourceCandidate(
                    source_ref=source_ref,
                    relative_path=_relative_path(self.root, source_path),
                    metadata=metadata,
                    source_axis_shape=source_axis_shape,
                    source_filter_paths=filter_paths,
                    component_labels={
                        Microscopy.Well.name: well_label,
                        Microscopy.Site.name: site_label,
                        Microscopy.Channel.name: image.channel_names[plane.c - 1],
                        Microscopy.ZIndex.name: None,
                        Microscopy.Timepoint.name: None,
                    },
                    declared_address=address,
                    dataset_identity=dataset_identity,
                    store_identity=SourcePlaneStoreIdentity(
                        container_paths=container_paths,
                        sample_group_id=sample_id,
                        image_id=image.image_id,
                        series_id=f"{image.image_id}:series:{image.series_index}",
                        plane_id=(f"{image.image_id}:c{plane.c}:z{plane.z}:t{plane.t}"),
                    ),
                )
            )
        return tuple(candidates)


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


def _physical_path_identities(root: Path, source_path: Path) -> tuple[str, ...]:
    return tuple(
        dict.fromkeys(
            (
                _relative_path(root, source_path),
                str(absolute_source_path(source_path)),
            )
        )
    )


def _relative_path(root: Path, path: Path) -> str:
    root_path = absolute_source_path(root)
    collection_root = root_path.parent if root.is_file() else root_path
    return absolute_source_path(path).relative_to(collection_root).as_posix()
