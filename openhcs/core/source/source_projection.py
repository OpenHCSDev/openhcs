"""Typed source projection authority for OpenHCS workspaces."""

from __future__ import annotations

import re
from abc import ABC, abstractmethod
from collections.abc import Iterable
from dataclasses import dataclass, field, fields, replace
from itertools import product
from pathlib import Path, PurePosixPath
from types import MappingProxyType
from functools import lru_cache
from typing import Any, ClassVar, Mapping, cast, get_type_hints
from urllib.parse import quote

from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.artifacts.kinds import ArtifactType, ImageArtifactType
from openhcs.core.components.component_values import AxisValues
from openhcs.core.payload.runtime_array_values import array_geometry
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_bindings import (
    SOURCE_BINDING_ALIAS_METADATA_FIELD,
    BroadcastSource,
    PrimaryPlaneRole,
    SourceArtifactRole,
)
from openhcs.core.source.source_matching import source_component_metadata_raw_value, source_component_metadata_values, source_metadata_component, source_metadata_values_equal, with_declared_source_metadata, with_source_component_metadata
from openhcs.core.source.source_metadata import (
    ResolvedSourceMetadataRecord,
    SourceAxisProjection,
    SourceMetadataFields,
    source_metadata_dict,
    source_metadata_scalar,
)
from python_introspect import to_jsonable
from openhcs.core.source.source_path_identity import absolute_source_path, source_path_posix
from openhcs.core.axes.axis_declarations import AxisFamily, PartitionAxis, StackAxis, TileAxis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.source.source_bindings import SourceProjectionRole
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.domains.microscopy.axes import Microscopy


class SourceDatasetConflictError(ValueError):
    """Raised when store declarations cannot form one exact source dataset."""


class SourceDatasetDiagnostic(ABC):
    """Nominal root for typed store diagnostics retained with a source dataset."""

    @abstractmethod
    def metadata_payload(self) -> Mapping[str, Any]:
        """Return this diagnostic's leaf-owned canonical metadata payload."""


@dataclass(frozen=True, init=False)
class OpenHCSPlaneAddress:
    """Canonical OpenHCS logical address for one image plane."""

    _components: AxisValues[str]

    def __init__(
        self,
        component_values: Iterable[tuple[type[Axis], object]],
    ) -> None:
        components = AxisValues(component_values)
        normalized_values: list[tuple[type[Axis], str]] = []
        for component, value in components.items():
            if value is None or value == "":
                raise ValueError(
                    f"{component.name} cannot be empty in an OpenHCS plane address."
                )
            normalized_values.append((component, component.normalize_value(value)))
        object.__setattr__(
            self, "_components", AxisValues(normalized_values)
        )

    def component_values(self) -> AxisValues[str]:
        """Return address values keyed by declared axis."""

        return self._components

    def value_for(self, component: type[Axis]) -> str:
        """Return one logical coordinate through its nominal declaration."""

        return self._components.value_for(component)

    def with_value(
        self,
        component: type[Axis],
        value: object,
    ) -> OpenHCSPlaneAddress:
        """Return an address with one declared coordinate replaced."""

        self._components.value_for(component)
        return type(self)(
            (
                declared_component,
                value if declared_component is component else current_value,
            )
            for declared_component, current_value in self._components.items()
        )

    def __hash__(self) -> int:
        return hash(self._components.declared_values())

    def as_component_metadata(self) -> dict[str, str]:
        """Return parser-compatible component metadata."""

        return dict(self.component_values().wire_mapping())

    def parsed_component_values(
        self,
    ) -> tuple[tuple[type[Axis], str | int], ...]:
        """Project canonical identities onto parsed filename scalar values."""

        return tuple(
            (component, _coordinate_value(value))
            for component, value in self.component_values().items()
        )

    @staticmethod
    def component_token(value: object) -> str:
        """Encode one exact identity as a filename-safe component token."""

        encoded = "".join(
            (
                chr(byte)
                if (
                    48 <= byte <= 57
                    or 65 <= byte <= 90
                    or 97 <= byte <= 122
                    or byte in (45, 46)
                )
                else f"%{byte:02X}"
            )
            for byte in str(value).encode("utf-8")
        )
        if not encoded:
            raise ValueError("Source component tokens cannot be empty.")
        return encoded

    @classmethod
    def from_component_values(
        cls,
        component_values: Iterable[tuple[type[Axis], object]],
    ) -> OpenHCSPlaneAddress:
        """Create an address from nominal OpenHCS component values."""

        return cls(component_values)

    @classmethod
    def from_complete_source_metadata(
        cls,
        metadata: SourceMetadataMapping | None,
    ) -> OpenHCSPlaneAddress | None:
        """Return one address only when every declared component is scalar."""

        if metadata is None:
            return None
        component_values = tuple(
            (
                component,
                source_component_metadata_raw_value(metadata, component),
            )
            for component in AxisFamily.active().axes
        )
        if any(value is None for _component, value in component_values):
            return None
        return cls(component_values)

    def filename(self, extension: str = ".tif") -> str:
        """Spell this address as an OpenHCS plane filename.

        The partition value leads; each variable axis follows in declaration
        order as its declared filename token.
        """

        family = AxisFamily.active()
        return (
            self.value_for(family.partition_axis())
            + "".join(
                f"_{axis.filename_token(self.value_for(axis))}"
                for axis in family.variable_axes()
            )
            + extension
        )

    @classmethod
    def from_filename(cls, filename: str) -> OpenHCSPlaneFilename | None:
        family = AxisFamily.active()
        match = _plane_filename_pattern(family).match(Path(str(filename)).name)
        if match is None:
            return None
        ordered_axes = (family.partition_axis(), *family.variable_axes())
        return OpenHCSPlaneFilename(
            address=cls.from_component_values(
                (
                    (axis, _coordinate_value(match.group(f"axis{index}")))
                    for index, axis in enumerate(ordered_axes)
                )
            ),
            extension=match.group("extension"),
        )


@dataclass(frozen=True)
class OpenHCSPlaneFilename:
    """Parsed canonical OpenHCS plane address and its file extension."""

    address: OpenHCSPlaneAddress
    extension: str

    def __post_init__(self) -> None:
        extension = str(self.extension).strip()
        if not extension:
            raise ValueError("OpenHCS plane filename extension cannot be empty")
        if not extension.startswith("."):
            extension = f".{extension}"
        object.__setattr__(self, "extension", extension)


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

    @property
    def container_key(self) -> tuple[Path, ...]:
        return self.container_paths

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
        if not isinstance(self.source_ref, SourcePixelRef):
            raise TypeError("SourceCandidate.source_ref must be SourcePixelRef.")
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
        if binding.source_set_role is BroadcastSource:
            return (self,)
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

    def for_candidate_source_set_projections(self, binding, well, projection_index, source_set):
        """Handle candidate presence for SourceBindingWorkspaceProjector._source_set_projections."""
        if self.declared_address is not None and (not binding.component_identity):
            address = self.declared_address
        else:
            address = OpenHCSPlaneAddress(((axis, well if issubclass(axis, PartitionAxis) else SourceAxisProjection.project_bound(axis, set_metadata=source_set.metadata, set_index=source_set.index, candidate_metadata=self.metadata, candidate_index=projection_index)) for axis in AxisFamily.active().axes))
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
        if not isinstance(self.identity, SourceDatasetIdentity):
            raise TypeError(
                "SourcePlaneDataset.identity must be SourceDatasetIdentity."
            )
        if not self.candidates:
            raise ValueError("SourcePlaneDataset requires at least one source plane.")
        if self.pixel_size <= 0:
            raise ValueError("SourcePlaneDataset.pixel_size must be positive.")
        diagnostics = tuple(self.diagnostics)
        if any(
            False
            for diagnostic in diagnostics
        ):
            raise TypeError(
                "SourcePlaneDataset.diagnostics must contain "
                "SourceDatasetDiagnostic values."
            )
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


class SourceProjection:
    """Nominal root for typed source projections."""

    projection_role: ClassVar[type[SourceProjectionRole]]
    address: OpenHCSPlaneAddress | None
    ref: SourcePixelRef
    source_alias: str | None
    artifact_kind: type[ArtifactType]
    source_metadata: SourceMetadataMapping
    component_labels: Mapping[str, str | None]
    image_metadata: ClassVar[ImagePayloadMetadata | None] = None
    execution_scope: ClassVar[RuntimeExecutionAxisScope | None] = None

    def artifact_result_directory(
        self, virtual_path: str, backend: str
    ) -> Path | None:
        """Return a declared artifact destination, if this role owns one."""
        return None

    @property
    def identity_key(self) -> tuple[object, ...]:
        """Return the projection identity enforced within one source set."""

        return (self.projection_role, self.address)

    def component_value(self, component: type[Axis]) -> str | None:
        """Return one scalar projection coordinate when the projection has one."""

        if self.address is None:
            return None
        return self.address.value_for(component)

    def source_component_values(
        self,
    ) -> tuple[tuple[type[Axis], str], ...]:
        """Return scalar coordinates represented by this projection."""

        if self.address is None:
            return ()
        return self.address.component_values().declared_values()

    def serialized_address(self) -> dict[str, str] | None:
        """Project the optional scalar address to the metadata boundary."""

        if self.address is None:
            return None
        return self.address.as_component_metadata()

    def serialized_execution_scope(self) -> Mapping[str, Any] | None:
        """Return runtime scope metadata when the nominal leaf owns one."""

        return None

    @property
    def requires_explicit_persisted_path(self) -> bool:
        """Return whether a canonical filename cannot represent this projection."""

        return False

    @property
    def payload_composition_alias(self) -> str | None:
        """Return the alias that contributes a source-binding payload axis."""

        return None

    def virtual_workspace_path(
        self,
        normalized_path: str,
        *,
        execution_anchor: bool,
    ) -> str:
        """Return this projection's path within the virtual workspace."""

        del execution_anchor
        return normalized_path

    def extend_source_metadata(
        self,
        metadata: dict[str, SourceMetadataValue],
    ) -> None:
        """Add projection-specific fields to serialized source metadata."""

    def extend_serialized_payload(self, payload: dict[str, Any]) -> None:
        """Add projection-specific fields to the nominal wire payload."""

    def matches_binding(self, binding: NamedSourceBinding) -> bool:
        """Return whether this projection represents one exact source binding."""

        return (
            self.projection_role is binding.projection_role
            and self.source_alias == binding.alias
            and self.artifact_kind is binding.artifact_kind
        )

    def belongs_to_execution_axis(self, axis_id: str) -> bool:
        """Retain an unscoped source or its exact declared execution axis."""

        return self.execution_scope is None or self.execution_scope.axis_id == axis_id

    def for_projection_normalize_projection(self) -> None:
        """Handle projection presence for _normalize_projection."""
        if self.address is not None and (not isinstance(self.address, OpenHCSPlaneAddress)):
            raise TypeError('Source projection address must be OpenHCSPlaneAddress.')
        if self.address is None and (self.projection_role is not SourceArtifactRole or self.execution_scope is None):
            raise TypeError('Only a source artifact with an execution scope may omit its scalar plane address.')
        if not isinstance(self.ref, SourcePixelRef):
            raise TypeError('Source projection ref must be SourcePixelRef.')
        object.__setattr__(self, 'source_metadata', ResolvedSourceMetadataRecord.normalized_mapping(self.source_metadata))
        object.__setattr__(self, 'component_labels', MappingProxyType({str(key): None if value is None else str(value) for key, value in self.component_labels.items()}))

    def for_projection_payload_composition_mode(self):
        """Handle projection presence for VirtualWorkspaceSourceProjection.payload_composition_mode."""
        if self.payload_composition_alias is not None:
            yield self.payload_composition_alias

    def for_projection_require_projected_image_window(self, image) -> None:
        """Handle projection presence for ViewerStreamingSource.require_projected_image_window."""
        if self.image_metadata is None:
            raise ValueError('Explicit image projection requires a metadata-bearing source.')
        metadata = self.image_metadata
        shape = tuple(image.data.shape)
        if len(shape) != 3 or metadata.plane_axis.unstacked or shape[0] != metadata.source_plane_metadata_count or (metadata.source_spatial_domain.origin_yx != (0, 0)) or (tuple(shape[-2:]) != metadata.source_spatial_domain.source_shape_yx):
            raise ValueError('Loaded image window conflicts with its explicit source binding.')

    def for_projection_source_metadata(self, metadata) -> None:
        """Handle projection presence for SourceProjectionMetadataSerializer._source_metadata."""
        if self.source_alias is not None:
            metadata.setdefault(SOURCE_BINDING_ALIAS_METADATA_FIELD, str(self.source_alias))

    def for_projection_source_projection_payload(self, payload: dict[str, Any]) -> None:
        """Handle projection presence for SourceProjectionMetadataSerializer._source_projection_payload."""
        if self.source_alias is not None:
            payload['source_alias'] = self.source_alias


def declared_optional_payload_field(cls, payload_type: type) -> str:
    """Derive the one declared field carrying ``payload_type | None``.

    Class-level derivation: the wire field is owned by the projection's
    dataclass declaration, so it is computed once per (class, payload type)
    and reused by serialization and ingest for every record.
    """

    annotations = get_type_hints(cls)
    matches = tuple(
        declared.name
        for declared in fields(cls)
        if annotations[declared.name] == payload_type | None
    )
    if len(matches) != 1:
        raise ValueError(
            f"{cls.__name__} requires exactly one declared field carrying "
            f"optional {payload_type.__name__}."
        )
    return matches[0]


declared_optional_payload_field = lru_cache(maxsize=None)(
    declared_optional_payload_field
)


@dataclass(frozen=True)
class SourcePlaneProjection(SourceProjection):
    """One canonical primary plane mapped to one source pixel reference."""

    projection_role: ClassVar[type[SourceProjectionRole]] = PrimaryPlaneRole
    artifact_kind: ClassVar[type[ArtifactType]] = ImageArtifactType

    address: OpenHCSPlaneAddress
    ref: SourcePixelRef
    source_alias: str | None = None
    source_metadata: SourceMetadataMapping = field(
        default_factory=lambda: MappingProxyType({})
    )
    component_labels: Mapping[str, str | None] = field(
        default_factory=lambda: MappingProxyType({})
    )
    image_metadata: ImagePayloadMetadata | None = None

    def __post_init__(self) -> None:
        _normalize_projection(self)

    @classmethod
    def image_metadata_wire_field(cls) -> str:
        """Derive the optional full-metadata field from its nominal declaration."""

        return declared_optional_payload_field(cls, ImagePayloadMetadata)

    def extend_serialized_payload(self, payload: dict[str, Any]) -> None:
        if self.image_metadata is not None:
            payload[self.image_metadata_wire_field()] = to_jsonable(self.image_metadata)

    def persisted_image_metadata(self) -> ImagePayloadMetadata | None:
        return self.image_metadata

    @property
    def payload_composition_alias(self) -> str | None:
        """Return this plane's alias for source-binding bundle composition."""

        return self.source_alias


@dataclass(frozen=True)
class SourceArtifactProjection(SourceProjection):
    """One typed source artifact attached to a source-set execution address."""

    projection_role: ClassVar[type[SourceProjectionRole]] = SourceArtifactRole

    address: OpenHCSPlaneAddress | None
    ref: SourcePixelRef
    source_alias: str
    artifact_kind: type[ArtifactType]
    source_metadata: SourceMetadataMapping = field(
        default_factory=lambda: MappingProxyType({})
    )
    component_labels: Mapping[str, str | None] = field(
        default_factory=lambda: MappingProxyType({})
    )
    image_metadata: ImagePayloadMetadata | None = None
    execution_scope: RuntimeExecutionAxisScope | None = None

    def artifact_result_directory(
        self, virtual_path: str, backend: str
    ) -> Path | None:
        """Use the persisted virtual path, not the source pixel reference address."""
        if self.ref.backend != backend:
            return None
        return Path(virtual_path).parent

    def __post_init__(self) -> None:
        normalized_alias = str(self.source_alias).strip()
        if not normalized_alias:
            raise ValueError("SourceArtifactProjection.source_alias cannot be empty.")
        object.__setattr__(self, "source_alias", normalized_alias)
        object.__setattr__(
            self,
            "artifact_kind",
            ArtifactType.coerce(self.artifact_kind),
        )
        _normalize_projection(self)

    @classmethod
    def scalar_address_for_image_metadata(
        cls,
        metadata: ImagePayloadMetadata,
    ) -> OpenHCSPlaneAddress | None:
        """Return a plane address only when the whole artifact is scalar."""

        if metadata.persists_whole_image():
            return None
        return OpenHCSPlaneAddress.from_complete_source_metadata(
            metadata.source_component_metadata
        )

    @property
    def identity_key(self) -> tuple[object, ...]:
        """Distinguish colocated source artifacts by their declared alias."""

        identity = (
            *super(SourceArtifactProjection, self).identity_key,
            self.source_alias,
        )
        if self.address is not None:
            return identity
        return (*identity, self.execution_scope, self.ref)

    def image_plane_cohort_key(
        self, image_set_policy: SourceImageSetIdentityPolicy
    ) -> tuple[object, ...] | None:
        """Derive an exact scalar stack cohort, or retain this whole image export."""
        stack_axes = AxisFamily.active().with_role(StackAxis)
        if (
            not stack_axes
            or image_set_policy.is_identity_component(stack_axes[0])
            or self.address is None
        ):
            return None
        return (
            self.source_alias,
            self.artifact_kind,
            self.execution_scope,
            tuple(
                (component, value)
                for component, value in self.source_component_values()
                if component is not stack_axes[0]
            ),
        )

    def component_value(self, component: type[Axis]) -> str | None:
        """Return scalar address or runtime-scope identity for one component."""

        value = SourceProjection.component_value(self, component)
        if value is not None or self.execution_scope is None:
            return value
        return self.execution_scope.value_text_for_component(component)

    def source_component_values(
        self,
    ) -> tuple[tuple[type[Axis], str], ...]:
        """Return scalar address or runtime execution-scope coordinates."""

        values = SourceProjection.source_component_values(self)
        if values or self.execution_scope is None:
            return values
        return self.execution_scope.source_component_values

    def serialized_execution_scope(self) -> Mapping[str, Any] | None:
        """Project the exact runtime scope for aggregate persisted artifacts."""

        if self.execution_scope is None:
            return None
        payload = to_jsonable(self.execution_scope)
        if not isinstance(payload, Mapping):
            raise TypeError(
                "Source artifact execution scope must serialize as a mapping."
            )
        return payload

    @property
    def requires_explicit_persisted_path(self) -> bool:
        """Aggregate artifacts cannot synthesize a scalar plane filename."""

        return self.address is None

    def virtual_workspace_path(
        self,
        normalized_path: str,
        *,
        execution_anchor: bool,
    ) -> str:
        """Namespace non-anchor artifacts beneath their source alias."""

        if execution_anchor:
            return normalized_path
        alias = quote(self.source_alias, safe="-_.")
        return str(Path("_source") / alias / normalized_path)

    def extend_source_metadata(
        self,
        metadata: dict[str, SourceMetadataValue],
    ) -> None:
        """Declare this source artifact's nominal kind in metadata."""

        metadata.setdefault("source_artifact_type", self.artifact_kind.value)

    def extend_serialized_payload(self, payload: dict[str, Any]) -> None:
        """Declare this source artifact's nominal kind in its wire payload."""

        payload["artifact_kind"] = self.artifact_kind.value
        if self.image_metadata is not None:
            payload[SourcePlaneProjection.image_metadata_wire_field()] = to_jsonable(
                self.image_metadata
            )

    def persisted_image_metadata(self) -> ImagePayloadMetadata | None:
        """Return pixel metadata when this artifact is independently loadable."""

        return self.image_metadata


@dataclass(frozen=True)
class SourceProjectionSet:
    """Validated source projection set for one OpenHCS source workspace."""

    projections: tuple[SourceProjection, ...]
    diagnostics: tuple[SourceDatasetDiagnostic, ...] = ()

    def __post_init__(self) -> None:
        projections = tuple(self.projections)
        if not projections:
            raise ValueError("SourceProjectionSet requires at least one projection.")
        if any(
            False for projection in projections
        ):
            raise TypeError(
                "SourceProjectionSet.projections must contain SourceProjection values."
            )
        diagnostics = tuple(self.diagnostics)
        if any(
            False
            for diagnostic in diagnostics
        ):
            raise TypeError(
                "SourceProjectionSet.diagnostics must contain "
                "SourceDatasetDiagnostic values."
            )
        seen: set[tuple[object, ...]] = set()
        for projection in projections:
            identity = projection.identity_key
            if identity in seen:
                raise ValueError(
                    f"Duplicate source projection address: {projection.address}"
                )
            seen.add(identity)
        object.__setattr__(self, "projections", projections)
        object.__setattr__(self, "diagnostics", diagnostics)

    @property
    def plane_projections(self) -> tuple[SourcePlaneProjection, ...]:
        """Return projections that define primary image-plane semantics."""

        return cast(
            tuple[SourcePlaneProjection, ...],
            tuple(
                projection
                for projection in self.projections
                if projection.projection_role is PrimaryPlaneRole
            ),
        )

    @property
    def artifact_projections(self) -> tuple[SourceArtifactProjection, ...]:
        """Return projections that define typed source artifacts."""

        return cast(
            tuple[SourceArtifactProjection, ...],
            tuple(
                projection
                for projection in self.projections
                if projection.projection_role is SourceArtifactRole
            ),
        )

    def image_export_groups(
        self,
        image_set_policy: SourceImageSetIdentityPolicy,
    ) -> tuple[
        tuple[SourceArtifactProjection, ...],
        tuple[tuple[SourceArtifactProjection, ...], ...],
    ]:
        """Partition whole exports and ordered stack-plane cohorts from one set.

        Producer, execution scope and all other source coordinates remain
        distinct. Coordinates alone never declare a pixel axis.
        """
        whole_images = []
        groups: dict[tuple[object, ...], list[SourceArtifactProjection]] = {}
        for projection in self.artifact_projections:
            key = projection.image_plane_cohort_key(image_set_policy)
            if key is None:
                whole_images.append(projection)
            else:
                groups.setdefault(key, []).append(projection)
        ordered_groups = []
        for group in groups.values():
            stack_axis = AxisFamily.active().one(StackAxis)
            stack_values = tuple(
                projection.component_value(stack_axis) for projection in group
            )
            if any(value is None or not value.isdecimal() for value in stack_values):
                raise ValueError(
                    f"Exported {stack_axis.name} planes require integral source "
                    "coordinates."
                )
            ordered = tuple(
                projection
                for _, projection in sorted(
                    zip((int(value) for value in stack_values), group, strict=True),
                    key=lambda item: item[0],
                )
            )
            first_value = int(ordered[0].component_value(stack_axis))
            if tuple(
                int(projection.component_value(stack_axis)) for projection in ordered
            ) != tuple(range(first_value, first_value + len(ordered))):
                raise ValueError(
                    f"Exported {stack_axis.name} planes must be unique and contiguous."
                )
            ordered_groups.append(ordered)
        return tuple(whole_images), tuple(ordered_groups)

    @property
    def execution_anchor_projections(self) -> tuple[SourceProjection, ...]:
        """Return primary planes, or typed artifacts for artifact-only source sets."""

        return self.plane_projections or self.artifact_projections

    def metadata_dict(
        self,
        *,
        parser: Any,
        microscope_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: list[int],
        pixel_size: float,
        available_backends: Mapping[str, bool] | None = None,
        main: bool | None = None,
        results_dir: str | None = None,
        image_extension: str = ".tif",
    ) -> dict[str, Any]:
        """Serialize the projection set to one OpenHCS subdirectory metadata dict."""

        serializer = SourceProjectionMetadataSerializer(
            parser=parser,
            image_extension=image_extension,
        )
        return serializer.metadata_dict(
            self,
            microscope_handler_name=microscope_handler_name,
            source_filename_parser_name=source_filename_parser_name,
            grid_dimensions=grid_dimensions,
            pixel_size=pixel_size,
            available_backends=available_backends,
            main=main,
            results_dir=results_dir,
        )


@dataclass(frozen=True)
class SourceProjectionMetadataSerializer:
    """Serialize projection identity into OpenHCS metadata-compatible fields."""

    WORKSPACE_MAPPING_FIELD: ClassVar[str] = "workspace_mapping"
    SOURCE_METADATA_FIELD: ClassVar[str] = "source_metadata"
    SOURCE_PROJECTION_FIELD: ClassVar[str] = "source_projection"
    IMAGE_METADATA_FIELD: ClassVar[str] = "image_metadata"
    MICROSCOPE_HANDLER_NAME_FIELD: ClassVar[str] = "microscope_handler_name"
    SOURCE_FILENAME_PARSER_NAME_FIELD: ClassVar[str] = "source_filename_parser_name"
    GRID_DIMENSIONS_FIELD: ClassVar[str] = "grid_dimensions"
    PIXEL_SIZE_FIELD: ClassVar[str] = "pixel_size"
    IMAGE_FILES_FIELD: ClassVar[str] = "image_files"
    AVAILABLE_BACKENDS_FIELD: ClassVar[str] = "available_backends"
    MAIN_FIELD: ClassVar[str] = "main"
    RESULTS_DIR_FIELD: ClassVar[str] = "results_dir"
    SOURCE_DIAGNOSTICS_FIELD: ClassVar[str] = "source_diagnostics"

    parser: Any
    image_extension: str = ".tif"
    path_prefix: str | None = None

    def metadata_dict(
        self,
        projection_set: SourceProjectionSet,
        *,
        microscope_handler_name: str,
        source_filename_parser_name: str,
        grid_dimensions: list[int],
        pixel_size: float,
        available_backends: Mapping[str, bool] | None = None,
        main: bool | None = None,
        results_dir: str | None = None,
        projection_paths: tuple[tuple[SourceProjection, str], ...] | None = None,
    ) -> dict[str, Any]:
        """Return an OpenHCS subdirectory metadata dictionary."""

        if projection_paths is None:
            projection_paths = self.projection_paths(projection_set)
        execution_anchors = projection_set.execution_anchor_projections
        metadata: dict[str, Any] = {
            self.MICROSCOPE_HANDLER_NAME_FIELD: microscope_handler_name,
            self.SOURCE_FILENAME_PARSER_NAME_FIELD: source_filename_parser_name,
            self.GRID_DIMENSIONS_FIELD: list(grid_dimensions),
            self.PIXEL_SIZE_FIELD: pixel_size,
            self.IMAGE_FILES_FIELD: [
                path
                for projection, path in projection_paths
                if projection in execution_anchors
            ],
            **self.component_metadata(projection_set),
            self.AVAILABLE_BACKENDS_FIELD: dict(
                available_backends
                if available_backends is not None
                else self._available_backends(projection_set)
            ),
            **self.projection_fields(projection_paths),
        }
        if main is not None:
            metadata[self.MAIN_FIELD] = main
        if results_dir is not None:
            metadata[self.RESULTS_DIR_FIELD] = results_dir
        if projection_set.diagnostics:
            metadata[self.SOURCE_DIAGNOSTICS_FIELD] = [
                dict(diagnostic.metadata_payload())
                for diagnostic in projection_set.diagnostics
            ]
        return metadata

    def component_metadata(
        self,
        projection_set: SourceProjectionSet,
        *,
        labels: Mapping[type[Axis], Mapping[str, str | None] | None] | None = None,
    ) -> dict[str, dict[str, str | None]]:
        """Project inventory keys from typed addresses; labels cannot add keys."""
        metadata = {}
        for component in AxisFamily.active().axes:
            values = self._component_values(projection_set, component)
            component_labels = (labels or {}).get(component) or {}
            metadata[
                component.metadata_collection_field
            ] = {
                value: label if label is not None else component_labels.get(value)
                for value, label in values.items()
            }
        return metadata

    @classmethod
    def projection_fields(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> dict[str, Any]:
        """Serialize the coherent path-keyed projection fields as one unit."""

        return {
            **cls.workspace_fields(projection_paths),
            cls.SOURCE_PROJECTION_FIELD: cls.projection_records(projection_paths),
        }

    @classmethod
    def projection_records(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> list[dict[str, Any]]:
        """Encode producer records independently of normalized workspace views."""
        return [
            cls._source_projection_payload(projection, path)
            for projection, path in projection_paths
        ]

    @classmethod
    def workspace_fields(
        cls,
        projection_paths: tuple[tuple[SourceProjection, str], ...],
    ) -> dict[str, Any]:
        """Derive normalized workspace views without encoding image records."""
        return {
            cls.WORKSPACE_MAPPING_FIELD: {
                path: projection.ref.to_workspace_mapping()
                for projection, path in projection_paths
            },
            cls.SOURCE_METADATA_FIELD: {
                path: cls._source_metadata(projection)
                for projection, path in projection_paths
            },
        }

    def projection_paths(
        self,
        projection_set: SourceProjectionSet,
    ) -> tuple[tuple[SourceProjection, str], ...]:
        """Return canonical workspace paths for one complete projection set."""

        execution_anchors = projection_set.execution_anchor_projections
        projection_paths = tuple(
            (
                projection,
                self.virtual_path(
                    projection,
                    execution_anchor=projection in execution_anchors,
                ),
            )
            for projection in projection_set.projections
        )
        paths = tuple(path for _projection, path in projection_paths)
        if len(paths) != len(set(paths)):
            raise ValueError(
                "Source projection addresses must produce unique virtual workspace "
                f"paths: {paths!r}."
            )
        return projection_paths

    def virtual_path(
        self,
        projection: SourceProjection,
        *,
        execution_anchor: bool,
    ) -> str:
        """Render and validate one canonical typed source virtual path."""

        address = projection.address
        if projection.requires_explicit_persisted_path:
            raise ValueError(
                "Aggregate source artifacts require an explicit persisted path."
            )
        if address is None:  # pragma: no cover - nominal contract above
            raise RuntimeError("Scalar projection has no address.")
        path = self.parser.construct_filename(
            self.parser.bind_declared_values(
                (
                    (component, _parser_component(value))
                    for component, value in address.component_values().items()
                ),
                extension=self.image_extension,
            )
        )
        parsed = self.parser.parse_filename(path)
        if parsed is None:
            raise ValueError(
                f"Generated virtual filename is not parser-readable: {path!r}"
            )
        parsed_address = OpenHCSPlaneAddress.from_component_values(
            parsed.declared_values()
        )
        if parsed_address != address:
            raise ValueError(
                "Generated virtual filename parsed to a different address: "
                f"{path!r} -> {parsed_address!r}, expected {address!r}."
            )
        virtual_path = projection.virtual_workspace_path(
            path,
            execution_anchor=execution_anchor,
        )
        if self.path_prefix is None:
            return virtual_path
        return str(PurePosixPath(self.path_prefix) / virtual_path)

    def _component_values(
        self,
        projection_set: SourceProjectionSet,
        component: type[Axis],
    ) -> dict[str, str | None]:
        values: dict[str, str | None] = {}
        for projection in projection_set.projections:
            key = projection.component_value(component)
            if key is None:
                continue
            label = projection.component_labels.get(component.name)
            previous = values.get(key)
            if previous is not None and label is not None and previous != label:
                raise ValueError(
                    f"Conflicting label for {component.name}={key!r}: "
                    f"{previous!r} vs {label!r}."
                )
            values[key] = label if label is not None else previous
        return values

    def _available_backends(
        self,
        projection_set: SourceProjectionSet,
    ) -> dict[str, bool]:
        return {
            projection.ref.backend: True for projection in projection_set.projections
        }

    @classmethod
    def _source_metadata(
        cls,
        projection: SourceProjection,
    ) -> dict[str, SourceMetadataValue]:
        metadata = source_metadata_dict(projection.source_metadata)
        source_component_fields = {
            field: value
            for field, value in SourceMetadataFields.scalar_items(metadata)
            if (
                (component := source_metadata_component(field)) is not None
                and field != component.name
            )
        }
        if source_component_fields:
            metadata = with_declared_source_metadata(
                metadata,
                source_component_fields,
                path=projection.ref.backend_address,
            )
        declared_metadata = dict(SourceMetadataFields.declared_items(metadata))
        for component, value in projection.source_component_values():
            normalized_value = metadata.get(component.name)
            conflicts_with_address = (
                normalized_value is not None
                and not isinstance(normalized_value, Mapping)
                and not source_metadata_values_equal(
                    source_metadata_scalar(normalized_value),
                    value,
                )
            )
            provenance_values = source_component_metadata_values(
                declared_metadata,
                component,
            )
            if conflicts_with_address and not any(
                source_metadata_values_equal(source_value, normalized_value)
                for source_value in provenance_values
            ):
                raise ValueError(
                    f"Source metadata {component.name}={normalized_value!r} conflicts "
                    f"with canonical {component.name}={value!r}."
                )
            metadata = with_source_component_metadata(metadata, component, value)
        projection.for_projection_source_metadata(metadata)
        projection.extend_source_metadata(metadata)
        return metadata

    @classmethod
    def _source_projection_payload(
        cls,
        projection: SourceProjection,
        path: str,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "virtual_path": path,
            "address": projection.serialized_address(),
            "ref": projection.ref.to_workspace_mapping(),
            "projection_role": projection.projection_role.name,
        }
        projection.for_projection_source_projection_payload(payload)
        if projection.source_metadata:
            payload["source_metadata"] = source_metadata_dict(
                projection.source_metadata
            )
        if projection.component_labels:
            payload["component_labels"] = dict(projection.component_labels)
        execution_scope = projection.serialized_execution_scope()
        if execution_scope is not None:
            payload["execution_scope"] = execution_scope
        projection.extend_serialized_payload(payload)
        return payload


def _parser_component(value: str) -> str | int:
    """Preserve semantic numeric axes while letting parsers own formatting."""

    return int(value) if value.isdecimal() else value


def _coordinate_value(value: str) -> str | int:
    return int(value) if value.isdecimal() else value


@lru_cache(maxsize=8)
def _plane_filename_pattern(family: type[AxisFamily]) -> re.Pattern[str]:
    """Plane filename grammar derived from the family's declared tokens."""

    variable_axes = family.variable_axes()
    tokens = "".join(
        f"_{re.escape(axis.filename_prefix or '')}"
        f"(?P<axis{index}>[^_{'.' if index == len(variable_axes) else ''}]+)"
        for index, axis in enumerate(variable_axes, start=1)
    )
    return re.compile(
        rf"^(?P<axis0>[^_]+){tokens}(?:_[^.]*)?(?P<extension>(?:\.\w+)+)$"
    )


def _normalize_projection(projection: SourceProjection) -> None:
    """Normalize fields shared by every nominal source projection."""

    projection.for_projection_normalize_projection()


