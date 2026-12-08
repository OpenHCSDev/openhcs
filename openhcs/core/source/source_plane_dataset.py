from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
from typing import cast


from openhcs.core.axes.axis_declarations import AxisFamily, PartitionAxis, TileAxis
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_candidate import (
    SourceCandidate,
    SourceDatasetIdentity,
    SourcePlaneStoreIdentity,
)
from openhcs.core.source.source_path_identity import absolute_source_path
from openhcs.core.source.source_projection_set import SourceDatasetDiagnostic


class SourceDatasetConflictError(ValueError):
    """Raised when store declarations cannot form one exact source dataset."""


@dataclass(frozen=True)
class SourcePlaneDataset:
    """One explicitly identified dataset composed of exact store-emitted planes."""

    root: Path
    identity: SourceDatasetIdentity
    candidates: tuple[SourceCandidate, ...]
    pixel_size: float
    diagnostics: tuple[SourceDatasetDiagnostic, ...] = ()

    def __post_init__(self) -> None:
        root = absolute_source_path(self.root)
        if not self.candidates:
            raise ValueError("SourcePlaneDataset requires at least one source plane.")
        if self.pixel_size <= 0:
            raise ValueError("SourcePlaneDataset.pixel_size must be positive.")
        diagnostics = tuple(self.diagnostics)
        for candidate in self.candidates:
            if candidate.dataset_identity != self.identity:
                raise SourceDatasetConflictError(
                    "Every source plane must declare the enclosing dataset identity."
                )
            candidate.for_candidate_post_init()
        object.__setattr__(self, "root", root)
        object.__setattr__(self, "candidates", self._validated_candidates())
        object.__setattr__(self, "diagnostics", diagnostics)

    @classmethod
    def aggregate(
        cls,
        datasets: tuple[SourcePlaneDataset, ...],
    ) -> SourcePlaneDataset:
        """Aggregate stores that declare one identical dataset identity."""

        if not datasets:
            raise ValueError("SourcePlaneDataset.aggregate requires datasets.")
        roots = {dataset.root for dataset in datasets}
        if len(roots) != 1:
            raise SourceDatasetConflictError(
                "Source stores cannot aggregate across different collection roots."
            )
        root = roots.pop()
        collection_identity = SourceDatasetIdentity.for_root(root)
        declared_identities = {
            dataset.identity
            for dataset in datasets
            if dataset.identity != collection_identity
        }
        if len(declared_identities) > 1:
            raise SourceDatasetConflictError(
                "Source stores declare conflicting embedded dataset identities: "
                f"{sorted(identity.value for identity in declared_identities)!r}."
            )
        identity = (
            next(iter(declared_identities))
            if declared_identities
            else collection_identity
        )
        pixel_sizes = {dataset.pixel_size for dataset in datasets}
        if len(pixel_sizes) != 1:
            raise SourceDatasetConflictError(
                f"Source stores declare conflicting pixel sizes: {sorted(pixel_sizes)!r}."
            )
        return cls(
            root=root,
            identity=identity,
            candidates=tuple(
                (
                    candidate
                    if candidate.dataset_identity == identity
                    else replace(candidate, dataset_identity=identity)
                )
                for dataset in datasets
                for candidate in dataset.candidates
            ),
            pixel_size=pixel_sizes.pop(),
            diagnostics=tuple(
                diagnostic for dataset in datasets for diagnostic in dataset.diagnostics
            ),
        )

    def _validated_candidates(self) -> tuple[SourceCandidate, ...]:
        candidates: list[SourceCandidate] = []
        exact_planes: dict[tuple[tuple[Path, ...], str], SourceCandidate] = {}
        addresses: dict[OpenHCSPlaneAddress, SourceCandidate] = {}
        sample_groups: dict[object, object] = {}
        images: dict[object, object] = {}
        series: dict[object, object] = {}
        planes: dict[object, object] = {}
        for candidate in self.candidates:
            store_identity = cast(SourcePlaneStoreIdentity, candidate.store_identity)
            address = cast(OpenHCSPlaneAddress, candidate.declared_address)
            existing_plane = exact_planes.get(store_identity.plane_key)
            if existing_plane is not None:
                if existing_plane.identity_key() == candidate.identity_key():
                    continue
                raise SourceDatasetConflictError(
                    f"Conflicting source plane identity {store_identity.plane_id!r}."
                )
            existing_address = addresses.get(address)
            if existing_address is not None:
                raise SourceDatasetConflictError(
                    f"Duplicate source plane address {address!r}."
                )
            self._record_identity(
                sample_groups,
                store_identity.sample_group_key,
                tuple(
                    address.value_for(axis)
                    for axis in (
                        *AxisFamily.active().with_role(PartitionAxis),
                        *AxisFamily.active().with_role(TileAxis),
                    )
                ),
                "sample group",
            )
            self._record_identity(
                images,
                store_identity.image_key,
                store_identity.sample_group_key,
                "image",
            )
            self._record_identity(
                series,
                store_identity.series_key,
                store_identity.image_key,
                "series",
            )
            self._record_identity(
                planes,
                store_identity.plane_key,
                (store_identity.series_key, address),
                "plane",
            )
            exact_planes[store_identity.plane_key] = candidate
            addresses[address] = candidate
            candidates.append(candidate)
        return tuple(candidates)

    @staticmethod
    def _record_identity(
        identities: dict[object, object],
        key: object,
        value: object,
        kind: str,
    ) -> None:
        existing = identities.get(key)
        if existing is not None and existing != value:
            raise SourceDatasetConflictError(
                f"Conflicting source {kind} identity {key!r}."
            )
        identities[key] = value
