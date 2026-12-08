"""Typed source projection authority for OpenHCS workspaces."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field, fields
from pathlib import Path, PurePosixPath
from types import MappingProxyType
from functools import lru_cache
from typing import Any, ClassVar, Mapping, cast, get_type_hints
from urllib.parse import quote

from polystore.virtual_workspace import SourcePixelRef

from openhcs.core.artifacts.kinds import ArtifactType, ImageArtifactType
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_bindings import (
    SOURCE_BINDING_ALIAS_METADATA_FIELD,
    PrimaryPlaneRole,
    SourceArtifactRole,
)
from openhcs.core.source.source_matching import (
    source_component_metadata_values,
    source_metadata_component,
    source_metadata_values_equal,
    with_declared_source_metadata,
    with_source_component_metadata,
)
from openhcs.core.source.source_metadata import (
    ResolvedSourceMetadataRecord,
    SourceMetadataFields,
    source_metadata_dict,
    source_metadata_scalar,
)
from python_introspect import to_jsonable
from openhcs.core.axes.axis_declarations import AxisFamily, StackAxis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.source.source_bindings import SourceProjectionRole
from openhcs.core.source.source_metadata import SourceMetadataMapping


class SourceDatasetDiagnostic(ABC):
    """Nominal root for typed store diagnostics retained with a source dataset."""

    @abstractmethod
    def metadata_payload(self) -> Mapping[str, Any]:
        """Return this diagnostic's leaf-owned canonical metadata payload."""


def require_source_pixel_ref(value: object, message: str) -> SourcePixelRef:
    """Validate a source pixel reference at the Polystore virtual-workspace boundary."""
    if not isinstance(value, SourcePixelRef):
        raise TypeError(message)
    return value


from openhcs._registry import KeyedAutoRegistry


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

        address = projection.require_address(
            "Aggregate source artifacts require an explicit persisted path."
        )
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


def _normalize_projection(projection: SourceProjection) -> None:
    """Normalize fields shared by every nominal source projection."""

    projection.for_projection_normalize_projection()


