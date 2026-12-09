"""Bio-Formats store reader emitting generic addressable source planes."""

from __future__ import annotations

import json
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping

import numpy as np
from polystore.virtual_workspace import SourcePixelRef

from openhcs.constants.constants import Backend
from openhcs.core.payload.image_file_serialization import ImageFileFormat
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from openhcs.core.source.source_matching import (
    with_source_component_metadata,
)
from openhcs.core.source.source_plane_dataset import SourcePlaneDataset
from openhcs.core.dataset_sources.plane_stores import (
    PlaneStoreUnavailableError,
    SourcePlaneStoreAdapter,
)
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.microscopes.bioformats_java_extractors import _absolute_path
from openhcs.microscopes.bioformats_metadata import (
    BioFormatsStoreMetadata,
    _physical_path_identities,
    _relative_path,
)
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.bioformats_metadata_records import (
    BIOFORMATS_MANIFEST_FILENAME,
    BioFormatsImage,
    BioFormatsPixels,
    BioFormatsPlane,
    BioFormatsPlate,
    BioFormatsWell,
    BioFormatsWellSample,
)



class BioFormatsManifestAdapter(SourcePlaneStoreAdapter):
    """Deterministic explicit store declaration used by focused fixtures."""

    registry_key = "manifest"

    @classmethod
    def claims_collection(cls, root: Path) -> bool:
        return _manifest_path(root).is_file()

    def discover_stores(self, root: Path) -> tuple[SourcePlaneDataset, ...]:
        manifest_path = _manifest_path(root)
        if not manifest_path.is_file():
            return ()
        payload = json.loads(manifest_path.read_text(encoding="utf-8"))
        return (_metadata_from_mapping(root, payload).source_dataset(),)


class ImageFileStoreAdapter(SourcePlaneStoreAdapter):
    """Registered ordinary image files exposed as exact scalar planes."""

    registry_key = "image_file"

    def retain_candidate(
        self,
        candidate: SourceCandidate,
        *,
        competing_candidates: tuple[SourceCandidate, ...],
    ) -> bool:
        """Keep a file only when no richer store proves that it contains it."""

        identity = candidate.store_identity
        if identity is None:
            raise ValueError("Image-file candidates require exact store identity.")
        return not any(
            identity.is_strictly_subsumed_by(competing_identity)
            for competing_candidate in competing_candidates
            for competing_identity in (competing_candidate.store_identity,)
            if competing_identity is not None
        )

    def discover_stores(self, root: Path) -> tuple[SourcePlaneDataset, ...]:
        datasets = []
        identity = SourceDatasetIdentity.for_root(root)
        for source_path in self.selected_source_paths(root):
            if not ImageFileFormat.is_image_path(source_path):
                continue
            image_format = ImageFileFormat.require_path(source_path)
            if image_format.requires_plane_store_decoder(source_path):
                continue
            shape = tuple(
                int(size) for size in np.shape(image_format.read(source_path))
            )
            if len(shape) != 2:
                raise PlaneStoreUnavailableError(
                    f"Ordinary image {source_path} must expose one scalar 2D plane; "
                    f"its declared shape is {shape!r}."
                )
            relative_path = _relative_path(root, source_path)
            sample_id = OpenHCSPlaneAddress.component_token(relative_path)
            address = OpenHCSPlaneAddress(
                (
                    (Microscopy.Well, sample_id),
                    (Microscopy.Site, "1"),
                    (Microscopy.Channel, "1"),
                    (Microscopy.ZIndex, "1"),
                    (Microscopy.Timepoint, "1"),
                )
            )
            metadata: dict[str, object] = {}
            for component, value in address.component_values().items():
                metadata = with_source_component_metadata(metadata, component, value)
            candidate = SourceCandidate(
                source_ref=SourcePixelRef(
                    backend=Backend.DISK.value,
                    backend_address=relative_path,
                ),
                relative_path=relative_path,
                metadata=metadata,
                source_filter_paths=_physical_path_identities(root, source_path),
                component_labels={
                    Microscopy.Well.name: relative_path,
                    Microscopy.Site.name: None,
                    Microscopy.Channel.name: None,
                    Microscopy.ZIndex.name: None,
                    Microscopy.Timepoint.name: None,
                },
                declared_address=address,
                dataset_identity=identity,
                store_identity=SourcePlaneStoreIdentity(
                    container_paths=(source_path,),
                    sample_group_id=relative_path,
                    image_id=relative_path,
                    series_id=f"{relative_path}:series:0",
                    plane_id=f"{relative_path}:plane:0",
                ),
            )
            datasets.append(
                SourcePlaneDataset(
                    root=root,
                    identity=identity,
                    candidates=(candidate,),
                    pixel_size=1.0,
                )
            )
        return tuple(datasets)


@dataclass(frozen=True)
class _BioFormatsMetadataPayload:
    plates: Sequence[Mapping[str, Any]]
    images: Sequence[Mapping[str, Any]]
    dataset_id: str | None = None

    @classmethod
    def from_mapping(cls, payload: Mapping[str, Any]) -> _BioFormatsMetadataPayload:
        raw_dataset_id = payload.get("dataset_id")
        return cls(
            plates=payload["plates"],
            images=payload["images"],
            dataset_id=None if raw_dataset_id is None else str(raw_dataset_id),
        )


def _metadata_from_mapping(
    root: Path,
    payload: Mapping[str, Any],
) -> BioFormatsStoreMetadata:
    decoded_payload = _BioFormatsMetadataPayload.from_mapping(payload)
    plates = tuple(
        BioFormatsPlate(
            plate_id=str(plate["plate_id"]),
            name=(
                None
                if "name" not in plate or plate["name"] is None
                else str(plate["name"])
            ),
            wells=tuple(
                BioFormatsWell(
                    well_id=str(well["well_id"]),
                    row=int(well["row"]),
                    column=int(well["column"]),
                    samples=tuple(
                        BioFormatsWellSample(
                            sample_id=str(sample["sample_id"]),
                            image_id=str(sample["image_id"]),
                            index=int(sample["index"]),
                        )
                        for sample in well["samples"]
                    ),
                )
                for well in plate["wells"]
            ),
        )
        for plate in decoded_payload.plates
    )
    images = tuple(_image_from_mapping(root, image) for image in decoded_payload.images)
    return BioFormatsStoreMetadata(
        root=root,
        plates=plates,
        images=images,
        declared_dataset_id=decoded_payload.dataset_id,
    )


@dataclass(frozen=True)
class _BioFormatsImagePayload:
    source_path: str | Path
    pixels: Mapping[str, Any]
    pixel_size: float | int
    image_id: str | int
    series_index: int | str
    channel_names: Sequence[str | None]
    source_files: Sequence[str | Path] | None = None
    image_name: str | None = None
    reader: str | None = None

    def to_bioformats_image(self, root: Path) -> BioFormatsImage:
        source_path = _absolute_path(root, str(self.source_path))
        source_file_values = (
            self.source_files
            if self.source_files is not None
            else (self.source_path,)
        )
        source_files = tuple(
            _absolute_path(root, str(value)) for value in source_file_values
        )
        pixels = self.pixels
        pixel_size = float(self.pixel_size)
        return BioFormatsImage(
            image_id=str(self.image_id),
            image_name=None if self.image_name is None else str(self.image_name),
            source_path=source_path,
            source_files=source_files,
            series_index=int(self.series_index),
            reader=str(self.reader if self.reader is not None else "bioformats"),
            channel_names=tuple(
                None if value is None else str(value)
                for value in self.channel_names
            ),
            source_voxel_spacing=SourceVoxelSpacing((pixel_size, pixel_size)),
            pixels=BioFormatsPixels(
                size_c=int(pixels["size_c"]),
                size_z=int(pixels["size_z"]),
                size_t=int(pixels["size_t"]),
                planes=tuple(
                    BioFormatsPlane(
                        c=int(plane["c"]),
                        z=int(plane["z"]),
                        t=int(plane["t"]),
                        index=int(plane["index"]),
                    )
                    for plane in pixels["planes"]
                ),
            ),
        )


def _image_from_mapping(
    root: Path,
    payload: Mapping[str, Any],
) -> BioFormatsImage:
    return _BioFormatsImagePayload(
        source_path=payload["source_path"],
        pixels=payload["pixels"],
        pixel_size=payload["pixel_size"],
        image_id=payload["image_id"],
        series_index=payload["series_index"],
        channel_names=payload["channel_names"],
        source_files=payload.get("source_files"),
        image_name=payload.get("image_name"),
        reader=payload.get("reader"),
    ).to_bioformats_image(root)


def _manifest_path(root: Path) -> Path:
    return (
        root.parent / BIOFORMATS_MANIFEST_FILENAME
        if root.is_file()
        else root / BIOFORMATS_MANIFEST_FILENAME
    )
