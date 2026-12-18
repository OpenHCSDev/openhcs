"""Bio-Formats store reader emitting generic addressable source planes."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Mapping
from python_introspect import dataclass_from_mapping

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
    BioFormatsPlate,
    BioFormatsWell,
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


from openhcs.core.boundary_coercion import (
    coerce_float,
    coerce_int,
    coerce_mapping,
    coerce_sequence_or_empty,
    coerce_opt_str,
    coerce_str,
)


def _metadata_from_mapping(
    root: Path,
    payload: Mapping[str, object],
) -> BioFormatsStoreMetadata:
    return BioFormatsStoreMetadata(
        root=root,
        declared_dataset_id=coerce_opt_str(payload.get("dataset_id")),
        plates=tuple(
            _plate_from_mapping(coerce_mapping(raw_plate))
            for raw_plate in coerce_sequence_or_empty(payload.get("plates"))
        ),
        images=tuple(
            _image_from_mapping(root, coerce_mapping(raw_image))
            for raw_image in coerce_sequence_or_empty(payload.get("images"))
        ),
    )


def _plate_from_mapping(raw: Mapping[str, object]) -> BioFormatsPlate:
    return BioFormatsPlate(
        plate_id=coerce_str(raw.get("plate_id")),
        name=coerce_opt_str(raw.get("name")),
        wells=tuple(
            dataclass_from_mapping(BioFormatsWell, coerce_mapping(well))
            for well in coerce_sequence_or_empty(raw.get("wells"))
        ),
    )


def _image_from_mapping(root: Path, raw: Mapping[str, object]) -> BioFormatsImage:
    source_path = _absolute_path(root, coerce_str(raw.get("source_path")))
    declared_files = tuple(
        _absolute_path(root, coerce_str(item))
        for item in coerce_sequence_or_empty(raw.get("source_files"))
    )
    pixel_size = coerce_float(raw["pixel_size"])
    return BioFormatsImage(
        image_id=coerce_str(raw.get("image_id")),
        image_name=coerce_opt_str(raw.get("image_name")),
        source_path=source_path,
        source_files=declared_files or (source_path,),
        series_index=coerce_int(raw["series_index"]),
        reader=coerce_str(raw.get("reader", "bioformats")),
        channel_names=tuple(
            coerce_opt_str(ch) for ch in coerce_sequence_or_empty(raw.get("channel_names"))
        ),
        source_voxel_spacing=SourceVoxelSpacing((pixel_size, pixel_size)),
        pixels=dataclass_from_mapping(BioFormatsPixels, coerce_mapping(raw["pixels"])),
    )


def _manifest_path(root: Path) -> Path:
    return (
        root.parent / BIOFORMATS_MANIFEST_FILENAME
        if root.is_file()
        else root / BIOFORMATS_MANIFEST_FILENAME
    )
