"""Project generic source-binding declarations into OpenHCS workspaces."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path
from types import MappingProxyType
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta
from polystore.virtual_workspace import SourcePixelRef

from openhcs.constants.constants import Backend
from openhcs.core.io.virtual_workspace_metadata_schema import (
    FIELDS,
    get_metadata_path,
)
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_binding_roles import (
    PrimaryPlaneRole,
    SourceArtifactRole,
    SourceProjectionRole,
)
from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.source.source_candidate import SourceCandidate
from openhcs.core.source.source_path_identity import source_path_posix
from openhcs.core.source.source_matching import (
    metadata_from_rules,
    overlay_source_metadata,
    semantic_source_metadata_value,
    source_component_metadata_values,
    source_metadata_component,
    source_metadata_values_equal,
    with_source_component_metadata,
)
from openhcs.core.source.source_metadata import (
    DECLARED_SOURCE_METADATA_FIELD,
    DeclaredSourceMetadata,
    SourceAxisProjection,
    SourceFilterPathMetadata,
    SourceMetadataFields,
)
from openhcs.core.source.source_projection import (
    SourceArtifactProjection,
    SourcePlaneProjection,
)
from openhcs.core.source.source_projection_set import (
    SourceProjectionMetadataSerializer,
    SourceProjectionSet,
)
from openhcs.core.source.source_set_assemblers import SourceSetAssembler
from openhcs.core.source.source_set_records import (
    _ImportedMetadataIndex,
    _source_set,
    _SourceSet,
)
from openhcs.core.source.source_tile_geometry import SourceTileLayout
from openhcs.core.source.source_voxel_spacing import SourceVoxelSpacing
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from openhcs.core.io.virtual_workspace_metadata import AtomicMetadataWriter
from openhcs.core.axes.axis_declarations import AxisFamily, ColourAxis
from openhcs.core.dataset_sources.plane_stores import (
    SourceMetadataEnricher,
)
from openhcs.core.dataset_sources.source import DeclaredFileSource
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.source.source_metadata import SourceMetadataMapping


class SourceBindingProjectionStrategy(ABC, metaclass=AutoRegisterMeta):
    """Project one binding member through its declared projection role."""

    __registry_key__ = "role"
    __skip_if_no_key__ = True
    __registry__: ClassVar[
        dict[type[SourceProjectionRole], type[SourceBindingProjectionStrategy]]
    ] = {}

    role: ClassVar[type[SourceProjectionRole] | None] = None

    @abstractmethod
    def projection(
        self,
        binding: NamedSourceBinding,
        candidate: SourceCandidate,
        address: OpenHCSPlaneAddress,
    ) -> SourceProjection:
        """Return one typed source projection."""


class PrimaryPlaneBindingProjection(SourceBindingProjectionStrategy):
    role = PrimaryPlaneRole

    def projection(
        self,
        binding: NamedSourceBinding,
        candidate: SourceCandidate,
        address: OpenHCSPlaneAddress,
    ) -> SourceProjection:
        component_labels = dict(candidate.component_labels)
        for colour_axis in AxisFamily.active().with_role(ColourAxis):
            declared_colours = binding.component_values(colour_axis)
            if len(declared_colours) == 1 and source_metadata_values_equal(
                declared_colours[0],
                address.value_for(colour_axis),
            ):
                component_labels[colour_axis.name] = binding.alias
        return SourcePlaneProjection(
            address=address,
            ref=candidate.source_ref,
            source_alias=binding.alias,
            source_metadata=candidate.metadata,
            component_labels=component_labels,
        )


class SourceArtifactBindingProjection(SourceBindingProjectionStrategy):
    role = SourceArtifactRole

    def projection(
        self,
        binding: NamedSourceBinding,
        candidate: SourceCandidate,
        address: OpenHCSPlaneAddress,
    ) -> SourceProjection:
        return SourceArtifactProjection(
            address=address,
            ref=candidate.source_ref,
            source_alias=binding.alias,
            artifact_kind=binding.artifact_kind,
            source_metadata=candidate.metadata,
            component_labels=candidate.component_labels,
        )


def _validate_source_binding_projection_registry() -> None:
    strategy_keys = set(SourceBindingProjectionStrategy.__registry__)
    expected = set(SourceProjectionRole.__registry__.values())
    if strategy_keys != expected:
        raise RuntimeError(
            "Source binding projection registry does not exactly cover "
            f"SourceProjectionRole: {strategy_keys!r} != {expected!r}."
        )


_validate_source_binding_projection_registry()


@dataclass(frozen=True)
class SourceBindingWorkspaceMaterialization:
    """Result of projecting source bindings into one OpenHCS workspace."""

    source_root: Path
    workspace_root: Path
    metadata_path: Path
    plane_mappings: Mapping[str, Mapping[str, object]]
    artifact_mappings: Mapping[str, Mapping[str, object]]
    source_metadata: Mapping[str, SourceMetadataMapping] = field(
        default_factory=lambda: MappingProxyType({})
    )

    def __post_init__(self) -> None:
        object.__setattr__(self, "source_root", Path(self.source_root))
        object.__setattr__(self, "workspace_root", Path(self.workspace_root))
        object.__setattr__(self, "metadata_path", Path(self.metadata_path))
        object.__setattr__(
            self,
            "plane_mappings",
            _frozen_workspace_mappings(self.plane_mappings),
        )
        object.__setattr__(
            self,
            "artifact_mappings",
            _frozen_workspace_mappings(self.artifact_mappings),
        )
        object.__setattr__(
            self,
            "source_metadata",
            MappingProxyType(
                {
                    str(path): MappingProxyType(dict(metadata))
                    for path, metadata in self.source_metadata.items()
                }
            ),
        )


@dataclass(frozen=True)
class SourceBindingWorkspaceProjector:
    """Project one resolved source-binding config into a virtual workspace."""

    source_bindings: SourceBindingsConfig
    parser: object | None = None

    def accept_prepared_projection(
        self, projection: VirtualWorkspaceSourceProjection
    ) -> VirtualWorkspaceSourceProjection:
        """Admit retained sources without rebuilding their paths or provenance."""

        if not self.source_bindings.source_filter_declarations:
            return projection
        selected_paths: set[str] = set()
        selected_metadata_paths: set[str] = set()
        for path, ref in projection.source_refs_by_virtual_path.items():
            metadata = projection.source_metadata_for(
                VirtualWorkspacePathLookup.from_paths(path, path)
            )
            filter_paths = (
                () if metadata is None else SourceMetadataFields.source_filter_paths(metadata)
            ) or (ref.backend_address, path)
            if self.source_bindings.source_path_filters_match(filter_paths):
                selected_paths.add(path)
                selected_metadata_paths.update((path, ref.backend_address))
        if not selected_paths:
            raise ValueError("Declared source filters matched no prepared workspace sources.")
        return VirtualWorkspaceSourceProjection(
            source_refs_by_virtual_path=MappingProxyType({
                path: ref for path, ref in projection.source_refs_by_virtual_path.items()
                if path in selected_paths
            }),
            source_metadata_by_path=MappingProxyType({
                path: metadata for path, metadata in projection.source_metadata_by_path.items()
                if path in selected_metadata_paths
            }),
            source_projections_by_virtual_path=MappingProxyType({
                path: source for path, source in projection.source_projections_by_virtual_path.items()
                if path in selected_paths
            }),
            workspace_root=projection.workspace_root,
        )

    def projection_set(
        self,
        dataset_root: Path,
        image_files: Sequence[str | Path],
        *,
        filemanager: FileManagerLike,
        source_backend: Backend | str = Backend.DISK,
    ) -> SourceProjectionSet:
        """Return source projections for the exact submitted source universe."""
        dataset_root = Path(dataset_root)
        candidates = self.source_candidates(
            dataset_root,
            image_files,
            source_backend=source_backend,
        )
        return self.projection_set_for_candidates(
            dataset_root,
            candidates,
            filemanager=filemanager,
        )

    def projection_set_for_candidates(
        self,
        dataset_root: Path,
        candidates: tuple[SourceCandidate, ...],
        *,
        filemanager: FileManagerLike,
        diagnostics: tuple[SourceDatasetDiagnostic, ...] = (),
    ) -> SourceProjectionSet:
        """Return projections for one already-resolved candidate universe."""


        candidates = tuple(
            SourceMetadataEnricher.enrich_source_candidate(
                candidate,
                physical_path=Path(physical_path),
            )
            if (
                physical_path := filemanager.physical_source_path(
                    candidate.source_ref.backend_address,
                    candidate.source_ref.backend,
                    base_path=dataset_root,
                )
            )
            is not None
            else candidate
            for candidate in candidates
            if self.source_bindings.source_path_filters_match(
                candidate.source_filter_path_identities()
            )
        )

        candidates = tuple(
            self._candidate_with_declared_metadata(dataset_root, candidate)
            for candidate in candidates
        )

        if not self.source_bindings.binding_declarations:
            projection_set = SourceProjectionSet(
                self._ungrouped_projections(candidates),
                diagnostics=diagnostics,
            )
            SourceTileLayout.from_projection_set(projection_set)
            return projection_set
        candidates_by_alias = self._candidates_by_alias(
            dataset_root,
            candidates,
            filemanager=filemanager,
        )
        matched_bindings = self.source_bindings.matched_source_bindings
        if not matched_bindings:
            raise ValueError(
                "Source-binding workspace requires at least one matched source-set "
                "binding."
            )
        matched_candidates = {
            binding.alias: candidates_by_alias[binding.alias]
            for binding in matched_bindings
            if candidates_by_alias[binding.alias]
        }
        source_sets = SourceSetAssembler.assemble(
            self.source_bindings.match_plan,
            matched_candidates,
            self._imported_metadata_indexes(dataset_root, filemanager),
        )
        source_sets = self._append_broadcast_members(
            source_sets,
            candidates_by_alias,
        )
        projection_set = SourceProjectionSet(
            self._source_set_projections(
                self.source_bindings.binding_declarations,
                source_sets,
            ),
            diagnostics=diagnostics,
        )
        SourceTileLayout.from_projection_set(projection_set)
        return projection_set

    def _candidate_with_declared_metadata(
        self,
        source_root: Path,
        candidate: SourceCandidate,
    ) -> SourceCandidate:
        """Overlay path-derived declarations onto one store-owned candidate."""

        extracted = self.source_bindings.coerce_metadata(
            metadata_from_rules(
                str(Path(source_root) / candidate.relative_path),
                self.source_bindings.metadata_rule_declarations,
                filter_path=candidate.relative_path,
            )
        )
        if not extracted:
            return candidate
        return replace(
            candidate,
            metadata=overlay_source_metadata(
                candidate.metadata,
                extracted,
                path=candidate.relative_path,
            ),
        )

    def _imported_metadata_indexes(
        self,
        source_root: Path,
        filemanager: FileManagerLike,
    ) -> tuple[_ImportedMetadataIndex, ...]:
        resolved_tables = tuple(
            table.resolved(source_root)
            for table in self.source_bindings.imported_metadata_tables
        )
        indexes: list[_ImportedMetadataIndex] = []
        for table in resolved_tables:
            table.for_table_imported_metadata_indexes()
            indexes.append(
                _ImportedMetadataIndex.from_payload(
                    table,
                    filemanager.load(table.location, Backend.DISK.value),
                    self.source_bindings,
                )
            )
        return tuple(indexes)

    def materialize(
        self,
        source_root: Path,
        workspace_root: Path,
        *,
        filemanager: FileManagerLike,
        source_backend: Backend | str,
        workspace_backend: Backend | str,
        source_files: Sequence[str | Path],
    ) -> SourceBindingWorkspaceMaterialization:
        """Materialize the exact declared source universe into OpenHCS metadata."""
        if self.parser is None:
            raise TypeError(
                "Source workspace materialization requires a filename parser."
            )
        source_root = Path(source_root)
        workspace_root = Path(workspace_root)
        source_backend_name = _backend_name(source_backend)
        workspace_backend_name = _backend_name(workspace_backend)
        if not filemanager.is_dir(source_root, source_backend_name):
            raise FileNotFoundError(f"Source root does not exist: {source_root}")
        filemanager.ensure_directory(workspace_root, workspace_backend_name)
        candidates = self._materialized_source_candidates(
            source_root,
            source_files,
            filemanager=filemanager,
            source_backend=source_backend_name,
        )
        projection_set = self.projection_set_for_candidates(
            source_root,
            candidates,
            filemanager=filemanager,
        )

        primary_metadata = projection_set.metadata_dict(
            parser=self.parser,
            microscope_handler_name=(
                DeclaredFileSource.require_registered_source().source_name
            ),
            source_filename_parser_name=type(self.parser).__name__,
            grid_dimensions=SourceTileLayout.metadata_grid_dimensions(projection_set),
            pixel_size=SourceVoxelSpacing.metadata_pixel_size(
                SourceVoxelSpacing.from_source_metadata(projection.source_metadata)
                for projection in projection_set.execution_anchor_projections
            ),
            main=True,
        )
        primary_metadata[FIELDS.SOURCE_BINDINGS_DECLARATION_IDENTITY] = (
            self.source_bindings.declaration_identity()
        )
        metadata_path = get_metadata_path(workspace_root)
        AtomicMetadataWriter().replace_subdirectory_metadata(
            metadata_path,
            FIELDS.DEFAULT_SUBDIRECTORY,
            primary_metadata,
        )
        serializer = SourceProjectionMetadataSerializer(parser=self.parser)
        projection_paths = serializer.projection_paths(projection_set)
        plane_mappings: dict[str, object] = {}
        artifact_mappings: dict[str, object] = {}
        for projection, path in projection_paths:
            projection.projection_role.record_workspace_mapping(
                path,
                projection.ref.to_workspace_mapping(),
                plane_mappings=plane_mappings,
                artifact_mappings=artifact_mappings,
            )
        return SourceBindingWorkspaceMaterialization(
            source_root=source_root,
            workspace_root=workspace_root,
            metadata_path=metadata_path,
            plane_mappings=plane_mappings,
            artifact_mappings=artifact_mappings,
            source_metadata=primary_metadata[FIELDS.SOURCE_METADATA],
        )

    def _materialized_source_candidates(
        self,
        source_root: Path,
        image_files: Sequence[str | Path],
        *,
        filemanager: FileManagerLike,
        source_backend: Backend | str,
    ) -> tuple[SourceCandidate, ...]:
        """Resolve backend-owned addresses before persisting workspace refs."""

        return tuple(
            replace(
                candidate,
                source_ref=replace(
                    candidate.source_ref,
                    backend_address=str(
                        filemanager.resolve_address(
                            candidate.source_ref.backend_address,
                            candidate.source_ref.backend,
                            base_path=source_root,
                        )
                    ),
                ),
            )
            for candidate in self.source_candidates(
                source_root,
                image_files,
                source_backend=source_backend,
            )
        )

    def source_candidates(
        self,
        source_root: Path,
        image_files: Sequence[str | Path],
        *,
        source_backend: Backend | str,
    ) -> tuple[SourceCandidate, ...]:
        """Return validated candidates for the exact declared source universe."""
        backend_name = _backend_name(source_backend)
        declared_paths = tuple(image_files) + tuple(
            Path(source.resolved(source_root).uri)
            for source in self.source_bindings.image_plane_sources
        )
        candidates: list[SourceCandidate] = []
        seen: set[tuple[object, ...]] = set()
        for path_value in declared_paths:
            path = Path(path_value)
            relative_path = _relative_source_path(source_root, path)
            filter_paths = tuple(
                dict.fromkeys((relative_path, source_path_posix(path)))
            )
            if not self.source_bindings.source_path_filters_match(filter_paths):
                continue
            metadata = self.source_bindings.coerce_metadata(
                metadata_from_rules(
                    str(path),
                    self.source_bindings.metadata_rule_declarations,
                    filter_path=relative_path,
                )
            )
            self.source_bindings.source_voxel_spacing.merge_into(
                metadata,
                path=relative_path,
            )
            candidate = SourceCandidate(
                source_ref=SourcePixelRef(
                    backend=backend_name,
                    backend_address=relative_path,
                ),
                relative_path=relative_path,
                metadata=metadata,
                source_filter_paths=filter_paths,
            )
            identity = candidate.identity_key()
            if identity not in seen:
                candidates.append(candidate)
                seen.add(identity)
        return tuple(candidates)

    def _candidates_by_alias(
        self,
        source_root: Path,
        candidates: tuple[SourceCandidate, ...],
        *,
        filemanager: FileManagerLike,
    ) -> Mapping[str, tuple[SourceCandidate, ...]]:
        candidates_by_alias: dict[str, tuple[SourceCandidate, ...]] = {}
        for binding in self.source_bindings.binding_declarations:
            selected = tuple(
                projected
                for candidate in candidates
                if self.candidate_matches_binding(candidate, binding, source_root)
                for projected in self._expanded_binding_candidates(
                    source_root,
                    self._candidate_with_binding_components(
                        candidate,
                        binding,
                    ),
                    binding,
                    filemanager=filemanager,
                )
            )
            if binding.required and not selected:
                raise ValueError(
                    f"Required source alias {binding.alias!r} matched no source files."
                )
            candidates_by_alias[binding.alias] = selected
        return MappingProxyType(candidates_by_alias)

    def candidate_matches_binding(
        self,
        candidate: SourceCandidate,
        binding: NamedSourceBinding,
        source_root: Path,
    ) -> bool:
        """Return whether one candidate satisfies one typed binding selector."""
        if not binding.physical_path_matches(
            source_root,
            candidate.relative_path,
            candidate.source_filter_path_identities(),
        ):
            return False
        selector = binding.selector
        return (
            all(
                (
                    value := semantic_source_metadata_value(
                        candidate.metadata, item.field
                    )
                )
                is not None
                and source_metadata_values_equal(value, item.value)
                for item in selector.metadata
            )
            and all(
                self._component_is_compatible(candidate.metadata, item)
                for item in selector.components
            )
        )

    @staticmethod
    def _component_is_compatible(
        metadata: SourceMetadataMapping,
        selector: ComponentSelector,
    ) -> bool:
        values = source_component_metadata_values(metadata, selector.component)
        return not values or any(
            source_metadata_values_equal(value, selector.value) for value in values
        )

    def _candidate_with_binding_components(
        self,
        candidate: SourceCandidate,
        binding: NamedSourceBinding,
    ) -> SourceCandidate:
        metadata = dict(candidate.metadata)
        component_labels = dict(candidate.component_labels)
        selector_assignments = {
            selector.component: selector.value
            for selector in binding.selector.components
        }
        for component, value in selector_assignments.items():
            current = SourceMetadataFields.component_value(metadata, component)
            if current is not None and not source_metadata_values_equal(current, value):
                raise ValueError(
                    f"Source candidate {candidate.relative_path!r} has conflicting "
                    f"{component.name!r} values {current!r} and {value!r}."
                )
            metadata = with_source_component_metadata(metadata, component, value)
        for identity in binding.component_identity:
            current = SourceMetadataFields.component_value(metadata, identity.component)
            if current is not None and not source_metadata_values_equal(
                current,
                identity.value,
            ):
                DeclaredSourceMetadata.from_mapping(
                    {identity.component.name: current}
                ).merge_into(
                    metadata,
                    path=candidate.relative_path,
                )
            metadata = with_source_component_metadata(
                metadata,
                identity.component,
                identity.value,
            )
            component_labels[identity.component.name] = None
        return replace(
            candidate,
            metadata=metadata,
            component_labels=component_labels,
        )

    def _expanded_binding_candidates(
        self,
        source_root: Path,
        candidate: SourceCandidate,
        binding: NamedSourceBinding,
        *,
        filemanager: FileManagerLike,
    ) -> tuple[SourceCandidate, ...]:
        return candidate.for_candidate_expanded_binding_candidates(binding, self, filemanager, source_root)

    def _append_broadcast_members(
        self,
        source_sets: tuple[_SourceSet, ...],
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
    ) -> tuple[_SourceSet, ...]:
        broadcast_members: dict[str, SourceCandidate] = {}
        for binding in self.source_bindings.broadcast_source_bindings:
            candidates = candidates_by_alias[binding.alias]
            if not candidates and not binding.required:
                continue
            if len(candidates) != 1:
                raise ValueError(
                    f"Broadcast source alias {binding.alias!r} must resolve exactly "
                    f"one source, got {len(candidates)}."
                )
            broadcast_members[binding.alias] = candidates[0]
        if not broadcast_members:
            return source_sets
        return tuple(
            _source_set(
                source_set.index,
                {**source_set.candidates_by_alias, **broadcast_members},
                source_set.metadata,
            )
            for source_set in source_sets
        )

    def _source_set_projections(
        self,
        bindings: tuple[NamedSourceBinding, ...],
        source_sets: tuple[_SourceSet, ...],
    ) -> tuple[SourceProjection, ...]:
        projections: list[SourceProjection] = []
        for source_set in source_sets:
            well = self._source_set_well(source_set)
            projection_indexes = dict.fromkeys(SourceProjectionRole.__registry__.values(), 0)
            for binding in bindings:
                candidate = source_set.candidates_by_alias.get(binding.alias)
                if candidate is None:
                    continue
                projection_index = projection_indexes[binding.projection_role]
                projection_indexes[binding.projection_role] += 1
                address = candidate.for_candidate_source_set_projections(binding, well, projection_index, source_set)
                projections.append(
                    SourceBindingProjectionStrategy.__registry__[
                        binding.projection_role
                    ]().projection(
                        binding,
                        replace(
                            candidate,
                            metadata=_workspace_source_metadata(
                                candidate,
                                source_set.metadata,
                                address=address,
                            ),
                            component_labels=candidate.component_labels_for_address(
                                address
                            ),
                        ),
                        address,
                    )
                )
        return tuple(projections)

    def _source_set_well(self, source_set: _SourceSet) -> str:
        fields = self.source_bindings.grouping_metadata_fields
        if not fields:
            return SourceAxisProjection.project(
                AxisFamily.active().partition_axis(),
                source_set.metadata,
                source_set.index,
            )

        group_metadata: dict[str, str] = {}
        for field_name in fields:
            value = semantic_source_metadata_value(source_set.metadata, field_name)
            if value is None or str(value) == "":
                raise ValueError(
                    "Grouped source set lacks non-empty metadata field "
                    f"{field_name!r}; available fields are {sorted(source_set.metadata)}."
                )
            group_metadata[field_name] = str(value)

        partition_axis = AxisFamily.active().partition_axis()
        fields_are_partition_identity = all(
            source_metadata_component(field)
            is partition_axis
            for field in fields
        )
        if fields_are_partition_identity:
            partition_value = SourceMetadataFields.component_value(group_metadata, partition_axis)
            if partition_value is None:
                raise ValueError(
                    f"Source grouping fields declared {partition_axis.name} identity "
                    f"but did not resolve one from {group_metadata!r}."
                )
            return partition_value

        encoded_fields: list[str] = []
        for field_name in fields:
            values = (
                (group_metadata[field_name],)
                if len(fields) == 1
                else (field_name, group_metadata[field_name])
            )
            encoded_values: list[str] = []
            for value in values:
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
                    for byte in value.encode("utf-8")
                )
                if not encoded:
                    raise ValueError("Source component tokens cannot be empty.")
                encoded_values.append(encoded)
            encoded_fields.append("-".join(encoded_values))
        return "-".join(encoded_fields)

    def _ungrouped_projections(
        self,
        candidates: tuple[SourceCandidate, ...],
    ) -> tuple[SourcePlaneProjection, ...]:
        return tuple(
            SourcePlaneProjection(
                address=candidate.declared_address
                or OpenHCSPlaneAddress.from_component_values(
                    (
                        component,
                        SourceAxisProjection.project(
                            component,
                            candidate.metadata,
                            index,
                        ),
                    )
                    for component in AxisFamily.active().axes
                ),
                ref=candidate.source_ref,
                source_metadata=_workspace_source_metadata(candidate),
                component_labels=candidate.component_labels,
            )
            for index, candidate in enumerate(candidates)
        )


def materialize_source_binding_workspace(
    source_root: Path,
    workspace_root: Path,
    source_bindings: SourceBindingsConfig,
    *,
    filemanager: FileManagerLike,
    source_backend: Backend | str,
    workspace_backend: Backend | str,
    source_files: Sequence[str | Path],
    parser: object,
) -> SourceBindingWorkspaceMaterialization:
    """Materialize one resolved generic source-binding configuration."""
    return SourceBindingWorkspaceProjector(source_bindings, parser=parser).materialize(
        source_root,
        workspace_root,
        filemanager=filemanager,
        source_backend=source_backend,
        workspace_backend=workspace_backend,
        source_files=source_files,
    )


def _workspace_source_metadata(
    candidate: SourceCandidate,
    source_set_metadata: SourceMetadataMapping | None = None,
    *,
    address: OpenHCSPlaneAddress | None = None,
) -> SourceMetadataMapping:
    """Project candidate and matched-set metadata into persisted source metadata."""

    metadata = dict(candidate.metadata)
    if source_set_metadata is not None:
        source_set_original_metadata = source_set_metadata.get(
            DECLARED_SOURCE_METADATA_FIELD
        )
        metadata.update(
            (field_name, value)
            for field_name, value in source_set_metadata.items()
            if field_name != DECLARED_SOURCE_METADATA_FIELD
        )
        if source_set_original_metadata is not None:
            DeclaredSourceMetadata.from_reserved_value(
                source_set_original_metadata,
                path=candidate.relative_path,
            ).overlay_into(metadata, path=candidate.relative_path)
    if address is not None:
        metadata.update(address.as_component_metadata())
    SourceFilterPathMetadata.from_paths(
        candidate.source_filter_path_identities()
    ).merge_into(metadata, path=candidate.relative_path)
    return MappingProxyType(metadata)


def _relative_source_path(source_root: Path, source_path: Path) -> str:
    try:
        relative = source_path.relative_to(source_root)
    except ValueError:
        relative = source_path
    return source_path_posix(relative)


def _backend_name(backend: Backend | str) -> str:
    return backend.value if isinstance(backend, Backend) else str(backend)


def _frozen_workspace_mappings(
    mappings: Mapping[str, Mapping[str, object]],
) -> Mapping[str, Mapping[str, object]]:
    return MappingProxyType(
        {
            str(path): MappingProxyType(dict(source_ref))
            for path, source_ref in mappings.items()
        }
    )
