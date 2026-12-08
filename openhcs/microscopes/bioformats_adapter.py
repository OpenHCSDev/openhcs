"""Bio-Formats store reader emitting generic addressable source planes."""

from __future__ import annotations

import json
from collections.abc import Sequence
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Any, Mapping

import numpy as np
from polystore.ome_zarr_storage import OmeZarrArrayRef
from polystore.virtual_workspace import SourcePixelRef
from polystore.zarr_batch import ZarrStoredBatchSemantics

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
from openhcs.core.source.source_path_identity import absolute_source_path
from openhcs.core.source.source_plane_dataset import SourcePlaneDataset
from openhcs.core.dataset_sources.plane_stores import (
    PlaneStoreUnavailableError,
    SourcePlaneStoreAdapter,
)
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.microscopes.bioformats_java_adapter import _absolute_path
from openhcs.microscopes.bioformats_metadata import (
    BIOFORMATS_MANIFEST_FILENAME,
    BioFormatsImage,
    BioFormatsPixels,
    BioFormatsPlane,
    BioFormatsPlate,
    BioFormatsStoreMetadata,
    BioFormatsWell,
    BioFormatsWellSample,
    _physical_path_identities,
    _relative_path,
)
from openhcs.domains.microscopy.axes import Microscopy

from ome_zarr.format import Format
from polystore.ome_zarr_metadata import OmeZarrLocation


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


class OmeZarrStoreAdapter(SourcePlaneStoreAdapter):
    """OME-NGFF store decoder using embedded plate and multiscale metadata."""

    registry_key = Backend.OME_ZARR.value

    @classmethod
    def declares_store(cls, path: Path) -> bool:
        """Return whether ``path`` is an explicit top-level NGFF image or plate."""
        if not path.is_dir():
            return False
        from polystore.ome_zarr_metadata import OmeZarrLocation

        location = OmeZarrLocation(path, mode="r")
        return location.exists() and location.is_dataset

    def discover_stores(self, root: Path) -> tuple[SourcePlaneDataset, ...]:
        from polystore.ome_zarr_metadata import OmeZarrLocation

        return tuple(
            self._discover_store(root, location)
            for location in OmeZarrLocation.discover(root)
            if self.source_bindings.discovery_path_matches(root, Path(location.path))
        )

    def _discover_store(
        self,
        collection_root: Path,
        location: OmeZarrLocation,
    ) -> SourcePlaneDataset:
        attrs = location.root_attrs
        if "plate" in attrs:
            return self._plate_dataset(
                collection_root,
                location,
                attrs["plate"],
            )
        return self._nonplate_dataset(
            collection_root,
            location,
            attrs["multiscales"],
        )

    def _plate_dataset(
        self,
        collection_root: Path,
        location: OmeZarrLocation,
        plate_payload: object,
    ) -> SourcePlaneDataset:
        plate = _required_mapping(plate_payload, "NGFF plate")
        plate_name = _required_text(plate, "name", "NGFF plate")
        identity = SourceDatasetIdentity(plate_name)
        rows = tuple(
            _required_text(
                _required_mapping(row, "NGFF plate row"),
                "name",
                "NGFF plate row",
            )
            for row in _required_sequence(plate, "rows", "NGFF plate")
        )
        columns = tuple(
            _required_text(
                _required_mapping(column, "NGFF plate column"),
                "name",
                "NGFF plate column",
            )
            for column in _required_sequence(plate, "columns", "NGFF plate")
        )
        candidates: list[SourceCandidate] = []
        pixel_sizes: set[float] = set()
        for well_payload in _required_sequence(plate, "wells", "NGFF plate"):
            well_record = _required_mapping(well_payload, "NGFF plate well")
            row_index = _required_index(well_record, "rowIndex", len(rows))
            column_index = _required_index(well_record, "columnIndex", len(columns))
            well_path = _required_text(well_record, "path", "NGFF plate well")
            expected_path = f"{rows[row_index]}/{columns[column_index]}"
            if well_path != expected_path:
                raise PlaneStoreUnavailableError(
                    f"NGFF well path {well_path!r} conflicts with row/column identity "
                    f"{expected_path!r}."
                )
            well_location = location.create(well_path)
            well_attrs = well_location.root_attrs
            well = _required_mapping(well_attrs["well"], "NGFF well")
            images = _required_sequence(well, "images", "NGFF well")
            well_key = f"{rows[row_index]}{columns[column_index]}"
            for image_index, image_payload in enumerate(images):
                image = _required_mapping(image_payload, "NGFF well image")
                image_path = _required_text(image, "path", "NGFF well image")
                image_candidates, pixel_size = _ngff_image_candidates(
                    collection_root=collection_root,
                    store_root=Path(location.path),
                    image_location=well_location.create(image_path),
                    image_prefix=f"{well_path}/{image_path}",
                    dataset_identity=identity,
                    well=well_key,
                    image_index=image_index,
                    image_count=len(images),
                )
                candidates.extend(image_candidates)
                pixel_sizes.add(pixel_size)
        if len(pixel_sizes) != 1:
            raise PlaneStoreUnavailableError(
                f"NGFF images declare conflicting pixel sizes: {pixel_sizes!r}."
            )
        return SourcePlaneDataset(
            root=collection_root,
            identity=identity,
            candidates=tuple(candidates),
            pixel_size=pixel_sizes.pop(),
        )

    def _nonplate_dataset(
        self,
        collection_root: Path,
        location: OmeZarrLocation,
        multiscales_payload: object,
    ) -> SourcePlaneDataset:
        multiscales = _required_sequence_value(
            multiscales_payload,
            "NGFF multiscales",
        )
        if len(multiscales) != 1:
            raise PlaneStoreUnavailableError(
                "Non-plate NGFF stores require one explicit multiscale image."
            )
        multiscale = _required_mapping(multiscales[0], "NGFF multiscale")
        _required_text(multiscale, "name", "NGFF multiscale")
        identity = SourceDatasetIdentity.for_root(collection_root)
        candidates, pixel_size = _ngff_image_candidates(
            collection_root=collection_root,
            store_root=Path(location.path),
            image_location=location,
            image_prefix="",
            dataset_identity=identity,
            well=OpenHCSPlaneAddress.component_token(
                _relative_path(collection_root, Path(location.path))
            ),
            image_index=0,
            image_count=1,
        )
        return SourcePlaneDataset(
            root=collection_root,
            identity=identity,
            candidates=candidates,
            pixel_size=pixel_size,
        )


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


def _ngff_image_candidates(
    *,
    collection_root: Path,
    store_root: Path,
    image_location: OmeZarrLocation,
    image_prefix: str,
    dataset_identity: SourceDatasetIdentity,
    well: str,
    image_index: int,
    image_count: int,
) -> tuple[tuple[SourceCandidate, ...], float]:
    from ome_zarr.axes import Axes

    attrs = image_location.root_attrs
    multiscales = _required_sequence(attrs, "multiscales", "NGFF image")
    if len(multiscales) != 1:
        raise PlaneStoreUnavailableError(
            "NGFF image requires exactly one multiscale declaration."
        )
    multiscale = _required_mapping(multiscales[0], "NGFF multiscale")
    image_id = _required_text(multiscale, "name", "NGFF multiscale")
    datasets = _required_sequence(multiscale, "datasets", "NGFF multiscale")
    if len(datasets) != 1:
        raise PlaneStoreUnavailableError(
            "NGFF source projection requires exactly one declared resolution."
        )
    dataset = _required_mapping(datasets[0], "NGFF multiscale dataset")
    dataset_path = _required_text(dataset, "path", "NGFF multiscale dataset")
    array_path = "/".join(
        part for part in (image_prefix.strip("/"), dataset_path) if part
    )
    axes_payload = _required_sequence(multiscale, "axes", "NGFF multiscale")
    axes = tuple(
        _required_text(
            _required_mapping(axis, "NGFF axis"),
            "name",
            "NGFF axis",
        )
        for axis in axes_payload
    )
    array = image_location.array(dataset_path, axes=axes)
    stored_batch_semantics = ZarrStoredBatchSemantics.from_attrs(dict(array.attrs))
    shape = tuple(int(size) for size in array.shape)
    try:
        Axes(
            [dict(_required_mapping(axis, "NGFF axis")) for axis in axes_payload],
            fmt=image_location.fmt,
        )
    except ValueError as exc:
        raise PlaneStoreUnavailableError(
            f"Invalid NGFF axes for image {image_id!r}: {exc}"
        ) from exc
    if len(axes) != len(shape) or len(set(axes)) != len(axes):
        raise PlaneStoreUnavailableError(
            "NGFF axes must be unique and match the array rank."
        )
    if axes[-2:] != ("y", "x"):
        raise PlaneStoreUnavailableError(
            "NGFF source arrays must declare trailing y/x spatial axes."
        )
    leading_axes = axes[:-2]
    source_axis_shape = shape[:-2]
    channel_count = shape[axes.index("c")] if "c" in axes else 1
    channel_labels = _ngff_channel_labels(attrs, channel_count)
    pixel_size = _ngff_pixel_size(dataset, len(axes), image_location.fmt)
    container_paths = (absolute_source_path(store_root),)
    filter_paths = _physical_path_identities(collection_root, store_root)
    candidates: list[SourceCandidate] = []
    for source_axis_indices in product(*(range(size) for size in source_axis_shape)):
        coordinates = {
            axis: stored_batch_semantics.array_axis_value(
                axis,
                source_axis_indices[index],
                str(source_axis_indices[index] + 1),
            )
            for index, axis in enumerate(leading_axes)
        }
        site = stored_batch_semantics.image_axis_value(
            "field",
            str(coordinates.pop("field", image_index + 1 if image_count > 1 else 1)),
        )
        channel = coordinates.pop("c", 1)
        channel_index = (
            source_axis_indices[leading_axes.index("c")] if "c" in leading_axes else 0
        )
        z_index = coordinates.pop("z", 1)
        timepoint = coordinates.pop("t", 1)
        if coordinates:
            raise PlaneStoreUnavailableError(
                "NGFF image declares unsupported nonspatial axes "
                f"{tuple(coordinates)!r}."
            )
        address = OpenHCSPlaneAddress(
            (
                (Microscopy.Well, well),
                (Microscopy.Site, str(site)),
                (Microscopy.Channel, str(channel)),
                (Microscopy.ZIndex, str(z_index)),
                (Microscopy.Timepoint, str(timepoint)),
            )
        )
        metadata: dict[str, object] = {
            "ngff_dataset_id": dataset_identity.value,
            "ngff_image_id": image_id,
        }
        for component, value in address.component_values().items():
            metadata = with_source_component_metadata(metadata, component, value)
        field_image_id = f"{image_id}:field:{site}"
        candidates.append(
            SourceCandidate(
                source_ref=SourcePixelRef(
                    backend=Backend.OME_ZARR.value,
                    backend_address=OmeZarrArrayRef(
                        store_path=store_root,
                        array_path=array_path,
                    ).to_backend_address(),
                    source_axis_indices=source_axis_indices,
                ),
                relative_path=_relative_path(collection_root, store_root),
                metadata=metadata,
                source_axis_shape=source_axis_shape,
                source_filter_paths=filter_paths,
                component_labels={
                    Microscopy.Well.name: well,
                    Microscopy.Site.name: None,
                    Microscopy.Channel.name: channel_labels[channel_index],
                    Microscopy.ZIndex.name: None,
                    Microscopy.Timepoint.name: None,
                },
                declared_address=address,
                dataset_identity=dataset_identity,
                store_identity=SourcePlaneStoreIdentity(
                    container_paths=container_paths,
                    sample_group_id=field_image_id,
                    image_id=field_image_id,
                    series_id=f"{array_path}:field:{site}",
                    plane_id=(
                        f"{array_path}:"
                        + ":".join(str(index) for index in source_axis_indices)
                    ),
                ),
            )
        )
    return tuple(candidates), pixel_size


def _ngff_channel_labels(
    attrs: Mapping[str, object],
    channel_count: int,
) -> tuple[str | None, ...]:
    if "omero" not in attrs:
        return (None,) * channel_count
    omero = _required_mapping(attrs["omero"], "NGFF omero")
    channels = _required_sequence(omero, "channels", "NGFF omero")
    if len(channels) != channel_count:
        raise PlaneStoreUnavailableError(
            "NGFF omero channel labels do not match the c-axis extent."
        )
    return tuple(
        _required_text(
            _required_mapping(channel, "NGFF omero channel"),
            "label",
            "NGFF omero channel",
        )
        for channel in channels
    )


def _ngff_pixel_size(
    dataset: Mapping[str, object], axis_count: int, fmt: Format
) -> float:
    transforms = [
        dict(_required_mapping(transform, "NGFF coordinate transform"))
        for transform in _required_sequence(
            dataset,
            "coordinateTransformations",
            "NGFF multiscale dataset",
        )
    ]
    try:
        fmt.validate_coordinate_transformations(axis_count, 1, [transforms])
    except (AssertionError, ValueError) as exc:
        raise PlaneStoreUnavailableError(
            f"Invalid NGFF coordinate transformations: {exc}"
        ) from exc
    scale = _required_sequence(transforms[0], "scale", "NGFF coordinate transform")
    pixel_size = float(scale[-1])
    if float(scale[-2]) != pixel_size:
        raise PlaneStoreUnavailableError(
            "NGFF source projection requires equal y/x pixel sizes."
        )
    if pixel_size <= 0:
        raise PlaneStoreUnavailableError("NGFF pixel size must be positive.")
    return pixel_size


def _required_mapping(value: object, context: str) -> Mapping[str, object]:
    if not isinstance(value, Mapping):
        raise PlaneStoreUnavailableError(f"{context} must be a mapping.")
    return value


def _required_sequence(
    payload: Mapping[str, object],
    field: str,
    context: str,
) -> tuple[object, ...]:
    if field not in payload:
        raise PlaneStoreUnavailableError(f"{context} missing {field}.")
    return _required_sequence_value(payload[field], f"{context}.{field}")


def _required_sequence_value(value: object, context: str) -> tuple[object, ...]:
    if not isinstance(value, (list, tuple)):
        raise PlaneStoreUnavailableError(f"{context} must be a sequence.")
    return tuple(value)


def _required_text(
    payload: Mapping[str, object],
    field: str,
    context: str,
) -> str:
    if field not in payload or not isinstance(payload[field], str):
        raise PlaneStoreUnavailableError(f"{context} missing text {field}.")
    value = str(payload[field]).strip()
    if not value:
        raise PlaneStoreUnavailableError(f"{context}.{field} cannot be empty.")
    return value


def _required_index(
    payload: Mapping[str, object],
    field: str,
    extent: int,
) -> int:
    if (
        field not in payload
        or not isinstance(payload[field], int)
        or isinstance(
            payload[field],
            bool,
        )
    ):
        raise PlaneStoreUnavailableError(f"NGFF well missing integer {field}.")
    value = int(payload[field])
    if value < 0 or value >= extent:
        raise PlaneStoreUnavailableError(
            f"NGFF well {field}={value} exceeds extent {extent}."
        )
    return value


def _manifest_path(root: Path) -> Path:
    return (
        root.parent / BIOFORMATS_MANIFEST_FILENAME
        if root.is_file()
        else root / BIOFORMATS_MANIFEST_FILENAME
    )
