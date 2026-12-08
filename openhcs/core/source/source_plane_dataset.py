from __future__ import annotations

from dataclasses import dataclass, field, replace
from itertools import product
from pathlib import Path
from types import MappingProxyType
from typing import Mapping, cast

from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.axes.axis_declarations import AxisFamily, PartitionAxis, TileAxis
from openhcs.core.payload.runtime_array_values import array_geometry
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_matching import with_source_component_metadata
from openhcs.core.source.source_metadata import (
    SourceAxisProjection,
    SourceMetadataFields,
    SourceMetadataMapping,
)
from openhcs.core.source.source_path_identity import (
    absolute_source_path,
    source_path_posix,
)
from openhcs.core.source.source_projection import (
    SourceDatasetDiagnostic,
    require_source_pixel_ref,
)
from openhcs.domains.microscopy.axes import Microscopy


class SourceDatasetConflictError(ValueError):
    """Raised when store declarations cannot form one exact source dataset."""


@dataclass(frozen=True)
class SourceDatasetIdentity:
    """Explicit metadata identity shared by every store in one source dataset."""

    value: str

    def __post_init__(self) -> None:
        value = str(self.value).strip()
        if not value:
            raise ValueError("SourceDatasetIdentity.value cannot be empty.")
        object.__setattr__(self, "value", value)

    @classmethod
    def for_root(cls, root: str | Path) -> SourceDatasetIdentity:
        """Return the exact collection identity for one submitted source root."""

        return cls(absolute_source_path(root).as_uri())


@dataclass(frozen=True)
class SourcePlaneStoreIdentity:
    """Exact store-local identities for one declared source plane."""

    container_paths: tuple[Path, ...]
    sample_group_id: str
    image_id: str
    series_id: str
    plane_id: str

    def __post_init__(self) -> None:
        container_paths = tuple(
            sorted(
                {absolute_source_path(path) for path in self.container_paths},
                key=str,
            )
        )
        if not container_paths:
            raise ValueError(
                "SourcePlaneStoreIdentity.container_paths cannot be empty."
            )
        object.__setattr__(self, "container_paths", container_paths)
        for field_name in (
            "sample_group_id",
            "image_id",
            "series_id",
            "plane_id",
        ):
            value = str(object.__getattribute__(self, field_name)).strip()
            if not value:
                raise ValueError(
                    f"SourcePlaneStoreIdentity.{field_name} cannot be empty."
                )
            object.__setattr__(self, field_name, value)

    def is_strictly_subsumed_by(
        self,
        other: SourcePlaneStoreIdentity,
    ) -> bool:
        """Return whether another store proves ownership of every container path."""

        return set(self.container_paths) < set(other.container_paths)

    @property
    def sample_group_key(self) -> tuple[tuple[Path, ...], str]:
        return (self.container_paths, self.sample_group_id)

    @property
    def image_key(self) -> tuple[tuple[Path, ...], str]:
        return (self.container_paths, self.image_id)

    @property
    def series_key(self) -> tuple[tuple[Path, ...], str]:
        return (self.container_paths, self.series_id)

    @property
    def plane_key(self) -> tuple[tuple[Path, ...], str]:
        return (self.container_paths, self.plane_id)


@dataclass(frozen=True)
class SourceCandidate:
    """One store-emitted source plane and its exact execution identity."""

    source_ref: SourcePixelRef
    relative_path: str
    metadata: SourceMetadataMapping
    source_axis_shape: tuple[int, ...] = ()
    source_filter_paths: tuple[str, ...] = ()
    component_labels: Mapping[str, str | None] = field(default_factory=dict)
    declared_address: OpenHCSPlaneAddress | None = None
    dataset_identity: SourceDatasetIdentity | None = None
    store_identity: SourcePlaneStoreIdentity | None = None

    def __post_init__(self) -> None:
        require_source_pixel_ref(
            self.source_ref,
            "SourceCandidate.source_ref must be SourcePixelRef.",
        )
        relative_path = source_path_posix(str(self.relative_path))
        if not relative_path:
            raise ValueError("SourceCandidate.relative_path cannot be empty.")
        source_axis_shape = tuple(self.source_axis_shape)
        for size in source_axis_shape:
            if not isinstance(size, int) or isinstance(size, bool) or size <= 0:
                raise TypeError(
                    "SourceCandidate.source_axis_shape must contain positive integers."
                )
        if len(self.source_ref.source_axis_indices) != len(source_axis_shape):
            raise ValueError(
                "SourceCandidate source-axis indices and shape must have equal "
                "cardinality."
            )
        for index, size in zip(
            self.source_ref.source_axis_indices,
            source_axis_shape,
            strict=True,
        ):
            if index >= size:
                raise ValueError(
                    f"SourceCandidate source-axis index {index} exceeds size {size}."
                )
        source_filter_paths = tuple(
            dict.fromkeys(
                source_path_posix(str(path)) for path in self.source_filter_paths
            )
        )
        if any(not path for path in source_filter_paths):
            raise ValueError(
                "SourceCandidate.source_filter_paths cannot contain empties."
            )
        if self.declared_address is not None and not isinstance(
            self.declared_address,
            OpenHCSPlaneAddress,
        ):
            raise TypeError(
                "SourceCandidate.declared_address must be OpenHCSPlaneAddress or None."
            )
        if self.dataset_identity is not None and not isinstance(
            self.dataset_identity,
            SourceDatasetIdentity,
        ):
            raise TypeError(
                "SourceCandidate.dataset_identity must be SourceDatasetIdentity or None."
            )
        if self.store_identity is not None and not isinstance(
            self.store_identity,
            SourcePlaneStoreIdentity,
        ):
            raise TypeError(
                "SourceCandidate.store_identity must be SourcePlaneStoreIdentity or None."
            )
        object.__setattr__(self, "relative_path", relative_path)
        object.__setattr__(self, "metadata", MappingProxyType(dict(self.metadata)))
        object.__setattr__(self, "source_axis_shape", source_axis_shape)
        object.__setattr__(self, "source_filter_paths", source_filter_paths)
        object.__setattr__(
            self,
            "component_labels",
            MappingProxyType(dict(self.component_labels)),
        )

    def source_filter_path_identities(self) -> tuple[str, ...]:
        """Return exact path spellings available to source filters."""

        return self.source_filter_paths or (self.relative_path,)

    def component_labels_for_address(
        self,
        address: OpenHCSPlaneAddress,
    ) -> Mapping[str, str | None]:
        """Retain store labels only for coordinates preserved by projection."""

        labels = dict(self.component_labels)
        if self.declared_address is None:
            return MappingProxyType(labels)
        projected_values = address.component_values()
        for component, source_value in self.declared_address.component_values().items():
            if source_value != projected_values[component]:
                labels[component.name] = None
        return MappingProxyType(labels)

    def identity_key(self) -> tuple[object, ...]:
        """Return the complete stable identity of this source candidate."""

        return (
            self.source_ref.backend,
            self.source_ref.backend_address,
            self.source_ref.source_axis_indices,
            self.source_axis_shape,
            self.relative_path,
            self.source_filter_paths,
            tuple(self.component_labels.items()),
            self.declared_address,
            self.dataset_identity,
            self.store_identity,
            SourceMetadataFields.identity_items(self.metadata),
        )

    def for_candidate_declared_crop_candidates(self) -> bool:
        """Handle candidate presence for _declared_crop_candidates."""
        return self.declared_address is not None and self.declared_address.value_for(Microscopy.ZIndex) == '1' and (self.declared_address.value_for(Microscopy.Timepoint) == '1')

    def for_candidate_expanded_binding_candidates(self, binding, owner, filemanager, source_root: Path) -> tuple[SourceCandidate, ...]:
        """Handle candidate presence for SourceBindingWorkspaceProjector._expanded_binding_candidates."""
        if self.declared_address is not None:
            return (self,)
        return binding.source_set_role.expand_unaddressed_candidate(
            self, binding, owner, filemanager, source_root
        )

    def _expand_source_stack_axes(self, binding, owner, filemanager, source_root: Path) -> tuple[SourceCandidate, ...]:
        components = owner.source_bindings.source_stack_components
        if not components:
            return (self,)
        address = filemanager.resolve_address(self.source_ref.backend_address, self.source_ref.backend, base_path=source_root)
        payload = filemanager.load(address, self.source_ref.backend)
        shape = array_geometry(payload).shape
        if len(shape) < len(components) + 2:
            raise ValueError(f'Source {self.relative_path!r} shape {shape!r} cannot expose {len(components)} declared source stack axes.')
        binding.source_channel_axis_for_shape(shape, source_axis_count=len(components))
        source_axis_shape = tuple(shape[:len(components)])
        expanded: list[SourceCandidate] = []
        for source_axis_indices in product(*(range(size) for size in source_axis_shape)):
            metadata = dict(self.metadata)
            for component, index in zip(components, source_axis_indices, strict=True):
                metadata = with_source_component_metadata(metadata, component, str(index + 1))
            expanded.append(replace(self, source_ref=replace(self.source_ref, source_axis_indices=source_axis_indices), metadata=metadata, source_axis_shape=source_axis_shape))
        return tuple(expanded)

    def for_candidate_get_image_files(self, parser):
        """Handle candidate presence for BioFormatsMetadataHandler.get_image_files."""
        if self.declared_address is not None:
            yield parser.construct_filename(parser.bind_declared_values(self.declared_address.parsed_component_values()))

    def for_candidate_post_init(self) -> None:
        """Handle candidate presence for SourcePlaneDataset.__post_init__."""
        if self.declared_address is None or self.store_identity is None:
            raise ValueError('Store-emitted source planes require exact address and store identity.')

    @classmethod
    def coerce_tuple(cls, raw: object) -> tuple[SourceCandidate, ...]:
        """Validate a sequence of store-emitted source candidates."""
        candidates = tuple(raw)
        if any(not isinstance(item, cls) for item in candidates):
            raise TypeError(
                "SourceInventory.candidates must contain SourceCandidate values."
            )
        return candidates

    def for_candidate_source_set_projections(self, binding, well, projection_index, source_set):
        """Handle candidate presence for SourceBindingWorkspaceProjector._source_set_projections."""
        if self.declared_address is not None and (not binding.component_identity):
            address = self.declared_address
        else:
            address = OpenHCSPlaneAddress(((axis, axis.handle_for_candidate_source_set_projections(well, projection_index, source_set, self, SourceAxisProjection)) for axis in AxisFamily.active().axes))
        return address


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
