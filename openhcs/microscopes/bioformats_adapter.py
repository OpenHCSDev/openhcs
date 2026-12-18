"""Bio-Formats store reader emitting generic addressable source planes."""

from __future__ import annotations

import json
from pathlib import Path
from collections.abc import Sequence
from typing import Mapping, cast

import numpy as np
from arraypipe.source.source_binding_workspace import (
    PlaneStoreUnavailableError,
    SourcePlaneStoreAdapter,
)
from arraypipe.payload.image_file_serialization import ImageFileFormat
from arraypipe.source.plane_address import PlaneAddress
from arraypipe.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from arraypipe.dataset_sources.source_matching import with_source_component_metadata
from arraypipe.source.source_plane_dataset import SourcePlaneDataset
from arraypipe.dataset_sources.source_voxel_spacing import SourceVoxelSpacing
from polystore.virtual_workspace import SourcePixelRef

from polystore.constants import Backend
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
            sample_id = PlaneAddress.component_token(relative_path)
            address = PlaneAddress(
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


def _metadata_from_mapping(
    root: Path,
    payload: Mapping[str, object],
) -> BioFormatsStoreMetadata:
    raw_dataset_id = payload.get("dataset_id")
    raw_plates = cast(Sequence[Mapping[str, object]], payload["plates"])
    raw_images = cast(Sequence[Mapping[str, object]], payload["images"])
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
                    row=int(cast(int | str, well["row"])),
                    column=int(cast(int | str, well["column"])),
                    samples=tuple(
                        BioFormatsWellSample(
                            sample_id=str(sample["sample_id"]),
                            image_id=str(sample["image_id"]),
                            index=int(cast(int | str, sample["index"])),
                        )
                        for sample in cast(Sequence[Mapping[str, object]], well["samples"])
                    ),
                )
                for well in cast(Sequence[Mapping[str, object]], plate["wells"])
            ),
        )
        for plate in raw_plates
    )
    images = tuple(_image_from_mapping(root, image) for image in raw_images)
    return BioFormatsStoreMetadata(
        root=root,
        plates=plates,
        images=images,
        declared_dataset_id=None if raw_dataset_id is None else str(raw_dataset_id),
    )


def _image_from_mapping(
    root: Path,
    payload: Mapping[str, object],
) -> BioFormatsImage:
    source_path_raw = payload["source_path"]
    source_path = _absolute_path(root, str(source_path_raw))
    raw_source_files = cast(Sequence[object] | None, payload.get("source_files"))
    source_file_values: Sequence[object] = (
        (source_path_raw,) if raw_source_files is None else raw_source_files
    )
    pixels = cast(Mapping[str, object], payload["pixels"])
    pixel_size = float(cast(float | int | str, payload["pixel_size"]))
    image_name = payload.get("image_name")
    reader = payload.get("reader")
    return BioFormatsImage(
        image_id=str(payload["image_id"]),
        image_name=None if image_name is None else str(image_name),
        source_path=source_path,
        source_files=tuple(
            _absolute_path(root, str(value)) for value in source_file_values
        ),
        series_index=int(cast(int | str, payload["series_index"])),
        reader=str(reader if reader is not None else "bioformats"),
        channel_names=tuple(
            None if value is None else str(value)
            for value in cast(Sequence[object], payload["channel_names"])
        ),
        source_voxel_spacing=SourceVoxelSpacing((pixel_size, pixel_size)),
        pixels=BioFormatsPixels(
            size_c=int(cast(int | str, pixels["size_c"])),
            size_z=int(cast(int | str, pixels["size_z"])),
            size_t=int(cast(int | str, pixels["size_t"])),
            planes=tuple(
                BioFormatsPlane(
                    c=int(cast(int | str, plane["c"])),
                    z=int(cast(int | str, plane["z"])),
                    t=int(cast(int | str, plane["t"])),
                    index=int(cast(int | str, plane["index"])),
                )
                for plane in cast(Sequence[Mapping[str, object]], pixels["planes"])
            ),
        ),
    )


def _manifest_path(root: Path) -> Path:
    return (
        root.parent / BIOFORMATS_MANIFEST_FILENAME
        if root.is_file()
        else root / BIOFORMATS_MANIFEST_FILENAME
    )
