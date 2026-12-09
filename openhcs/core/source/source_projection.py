"""Typed source projection authority for OpenHCS workspaces."""

from __future__ import annotations

from dataclasses import dataclass, field, fields
from pathlib import Path
from types import MappingProxyType
from functools import lru_cache
from typing import Any, ClassVar, Mapping, get_type_hints
from urllib.parse import quote

from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.artifacts.kinds import ArtifactType, ImageArtifactType
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_binding_roles import (
    PrimaryPlaneRole,
    SourceArtifactRole,
    SourceProjectionRole,
)
from openhcs.core.source.source_bindings import SOURCE_BINDING_ALIAS_METADATA_FIELD
from python_introspect import to_jsonable
from openhcs.core.axes.axis_declarations import AxisFamily, StackAxis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.core.source.source_metadata_records import ResolvedSourceMetadataRecord


def require_source_pixel_ref(value: object, message: str) -> SourcePixelRef:
    """Validate a source pixel reference at the Polystore virtual-workspace boundary."""
    if not isinstance(value, SourcePixelRef):
        raise TypeError(message)
    return value


from openhcs.core.registry import KeyedAutoRegistry


class SourceProjection(KeyedAutoRegistry, registry_key="projection_role"):
    """Nominal root for typed source projections."""

    address: OpenHCSPlaneAddress | None
    ref: SourcePixelRef
    source_alias: str | None
    artifact_kind: type[ArtifactType]
    source_metadata: SourceMetadataMapping
    component_labels: Mapping[str, str | None]
    image_metadata: ClassVar[ImagePayloadMetadata | None] = None
    execution_scope: ClassVar[RuntimeExecutionAxisScope | None] = None

    @classmethod
    def for_role(
        cls, projection_role: type[SourceProjectionRole]
    ) -> type[SourceProjection]:
        """Return the concrete projection class registered for ``projection_role``."""
        try:
            return cls.__registry__[projection_role]
        except KeyError as exc:
            raise RuntimeError(
                f"No SourceProjection class registered for {projection_role.__name__}."
            ) from exc

    @classmethod
    def from_workspace_record(
        cls,
        *,
        record: Mapping[str, object],
        ref: SourcePixelRef,
        source_metadata: SourceMetadataMapping,
        component_labels: Mapping[str, str | None],
        image_metadata: ImagePayloadMetadata | None,
        decoder: Any,
    ) -> SourceProjection:
        """Decode one virtual-workspace projection record into this leaf type."""
        raise NotImplementedError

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
        require_source_pixel_ref(
            self.ref,
            "Source projection ref must be SourcePixelRef.",
        )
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
        metadata.plane_axis.require_projected_image_window(metadata, shape)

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


@dataclass(frozen=True, kw_only=True)
class SourceMediaProjectionFields:
    """Shared source reference, metadata, component labels, and image metadata."""

    ref: SourcePixelRef
    source_metadata: SourceMetadataMapping = field(
        default_factory=lambda: MappingProxyType({})
    )
    component_labels: Mapping[str, str | None] = field(
        default_factory=lambda: MappingProxyType({})
    )
    image_metadata: ImagePayloadMetadata | None = None

    def persisted_image_metadata(self) -> ImagePayloadMetadata | None:
        return self.image_metadata


@dataclass(frozen=True, kw_only=True)
class SourcePlaneProjection(SourceMediaProjectionFields, SourceProjection):
    """One canonical primary plane mapped to one source pixel reference."""

    projection_role: ClassVar[type[SourceProjectionRole]] = PrimaryPlaneRole
    artifact_kind: ClassVar[type[ArtifactType]] = ImageArtifactType

    address: OpenHCSPlaneAddress
    source_alias: str | None = None

    def __post_init__(self) -> None:
        _normalize_projection(self)

    @classmethod
    def image_metadata_wire_field(cls) -> str:
        """Derive the optional full-metadata field from its nominal declaration."""

        return declared_optional_payload_field(cls, ImagePayloadMetadata)

    def extend_serialized_payload(self, payload: dict[str, Any]) -> None:
        if self.image_metadata is not None:
            payload[self.image_metadata_wire_field()] = to_jsonable(self.image_metadata)

    @classmethod
    def from_workspace_record(
        cls,
        *,
        record: Mapping[str, object],
        ref: SourcePixelRef,
        source_metadata: SourceMetadataMapping,
        component_labels: Mapping[str, str | None],
        image_metadata: ImagePayloadMetadata | None,
        decoder: Any,
    ) -> SourcePlaneProjection:
        return cls(
            address=decoder._required_address(record),
            ref=ref,
            source_alias=decoder._optional_text(record, "source_alias"),
            source_metadata=source_metadata,
            component_labels=component_labels,
            image_metadata=image_metadata,
        )

    @property
    def payload_composition_alias(self) -> str | None:
        """Return this plane's alias for source-binding bundle composition."""

        return self.source_alias


@dataclass(frozen=True, kw_only=True)
class SourceArtifactProjection(SourceMediaProjectionFields, SourceProjection):
    """One typed source artifact attached to a source-set execution address."""

    projection_role: ClassVar[type[SourceProjectionRole]] = SourceArtifactRole

    address: OpenHCSPlaneAddress | None
    source_alias: str
    artifact_kind: type[ArtifactType]
    execution_scope: RuntimeExecutionAxisScope | None = None

    @classmethod
    def from_workspace_record(
        cls,
        *,
        record: Mapping[str, object],
        ref: SourcePixelRef,
        source_metadata: SourceMetadataMapping,
        component_labels: Mapping[str, str | None],
        image_metadata: ImagePayloadMetadata | None,
        decoder: Any,
    ) -> SourceArtifactProjection:
        return cls(
            address=decoder._optional_address(record),
            ref=ref,
            source_alias=decoder._required_text(record, "source_alias"),
            artifact_kind=ArtifactType.coerce(
                decoder._required_text(record, "artifact_kind")
            ),
            source_metadata=source_metadata,
            component_labels=component_labels,
            image_metadata=image_metadata,
            execution_scope=decoder._optional_execution_scope(record),
        )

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
        source_metadata = metadata.source_component_metadata
        if source_metadata is None:
            return None
        return OpenHCSPlaneAddress.from_complete_source_metadata(source_metadata)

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

    def require_address(self, message: str):
        """Return this projection's scalar address or raise ``ValueError(message)``."""
        if self.address is None:
            raise ValueError(message)
        return self.address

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


def _normalize_projection(projection: SourceProjection) -> None:
    """Normalize fields shared by every nominal source projection."""

    projection.for_projection_normalize_projection()


