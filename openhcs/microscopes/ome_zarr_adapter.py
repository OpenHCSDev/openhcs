from __future__ import annotations

from pathlib import Path
from typing import Mapping

from arraypipe.dataset_sources.plane_stores import (
    PlaneStoreUnavailableError,
    SourcePlaneStoreAdapter,
)
from arraypipe.source.plane_address import PlaneAddress
from arraypipe.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
)
from arraypipe.source.source_plane_dataset import SourcePlaneDataset
from polystore.ome_zarr_metadata import OmeZarrLocation

from openhcs.constants.constants import Backend
from openhcs.microscopes.bioformats_metadata import _relative_path
from openhcs.microscopes.ome_zarr_ngff_candidates import (
    _ngff_image_candidates,
    _required_mapping,
    _required_sequence,
    _required_sequence_value,
    _required_text,
)


class OmeZarrStoreAdapter(SourcePlaneStoreAdapter):
    """OME-NGFF store decoder using embedded plate and multiscale metadata."""

    registry_key = Backend.OME_ZARR.value

    @classmethod
    def declares_store(cls, path: Path) -> bool:
        """Return whether ``path`` is an explicit top-level NGFF image or plate."""
        if not path.is_dir():
            return False

        location = OmeZarrLocation(path, mode="r")
        return location.exists() and location.is_dataset

    @classmethod
    def owned_store_roots(cls, root: Path) -> tuple[Path, ...]:
        return tuple(Path(location.path) for location in OmeZarrLocation.discover(root))

    def discover_stores(self, root: Path) -> tuple[SourcePlaneDataset, ...]:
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
            well=PlaneAddress.component_token(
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
