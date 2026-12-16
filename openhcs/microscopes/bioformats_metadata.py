"""BioFormats store metadata models, plate/well records, and container claims."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Mapping

from arraypipe.dataset_sources.plane_stores import (
    PlaneStoreAmbiguityError,
    PlaneStoreUnavailableError,
)
from arraypipe.source.plane_address import PlaneAddress
from arraypipe.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from arraypipe.source.source_matching import with_source_component_metadata
from arraypipe.source.source_path_identity import absolute_source_path
from arraypipe.source.source_plane_dataset import SourcePlaneDataset
from polystore.bioformats_storage import BioFormatsPlaneRef
from polystore.virtual_workspace import SourcePixelRef

from polystore.constants import Backend
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.domains.microscopy.geometry import GridIndexFields
from openhcs.microscopes.bioformats_metadata_records import (
    BioFormatsImage,
    BioFormatsNoScalarSourceError,
    BioFormatsPackedRgbSeriesExclusion,
    BioFormatsPlate,
)


@dataclass(frozen=True, slots=True, kw_only=True)
class BioFormatsWellKey(GridIndexFields):
    """One 1-based plate well coordinate projected to its OpenHCS well key."""

    def __post_init__(self) -> None:
        if self.row < 1:
            raise ValueError(f"Well row must be 1-based, got {self.row}.")
        if self.column < 1:
            raise ValueError(f"Well column must be 1-based, got {self.column}.")

    @property
    def row_label(self) -> str:
        letters = []
        current = self.row
        while current:
            current, remainder = divmod(current - 1, 26)
            letters.append(chr(ord("A") + remainder))
        return "".join(reversed(letters))

    @property
    def key(self) -> str:
        return f"{self.row_label}{self.column:02d}"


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
                    PlaneAddress.component_token(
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
            well_key = BioFormatsWellKey(
                row=well.row + 1,
                column=well.column + 1,
            ).key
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
            address = PlaneAddress(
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
