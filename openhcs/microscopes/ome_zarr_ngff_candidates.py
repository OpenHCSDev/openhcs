from __future__ import annotations

from itertools import product
from pathlib import Path
from typing import Mapping

from ome_zarr.format import Format
from polystore.ome_zarr_metadata import OmeZarrLocation
from polystore.ome_zarr_storage import OmeZarrArrayRef
from polystore.virtual_workspace import SourcePixelRef
from polystore.zarr_batch import ZarrStoredBatchSemantics

from openhcs.constants.constants import Backend
from openhcs.core.dataset_sources.plane_stores import PlaneStoreUnavailableError
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from openhcs.core.source.source_matching import with_source_component_metadata
from openhcs.core.source.source_path_identity import absolute_source_path
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.microscopes.bioformats_metadata import (
    _physical_path_identities,
    _relative_path,
)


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
