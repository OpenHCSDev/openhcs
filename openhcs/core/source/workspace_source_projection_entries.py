from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType

from arraypipe.source.source_metadata import SourceMetadataFields
from arraypipe.source.source_metadata_filters import SourceFilterClause
from arraypipe.source.workspace_path_lookup import VirtualWorkspacePathLookup

from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.io.virtual_workspace_metadata_schema import WorkspaceMetadataPayload
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection


def _accept_source_binding_projection(
    source_bindings: SourceBindingsConfig,
    projection: VirtualWorkspaceSourceProjection,
) -> VirtualWorkspaceSourceProjection:
    """Filter a prepared projection through declared source-binding filters."""
    if not source_bindings.source_filter_declarations:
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
        if source_bindings.source_path_filters_match(filter_paths):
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


@dataclass(frozen=True)
class VirtualWorkspaceSourceProjectionCacheEntry:
    """One projection bound to the exact metadata document that produced it."""

    metadata: WorkspaceMetadataPayload
    projection: VirtualWorkspaceSourceProjection | None
    axis_filtered_projections: dict[str, VirtualWorkspaceSourceProjection] = field(
        default_factory=dict, compare=False, repr=False,
    )
    source_accepted_entries: dict[
        tuple[SourceFilterClause, ...], VirtualWorkspaceSourceProjectionCacheEntry,
    ] = field(default_factory=dict, compare=False, repr=False)

    def accepted_for(
        self, source_bindings: SourceBindingsConfig,
    ) -> VirtualWorkspaceSourceProjectionCacheEntry:
        """Bind prepared-source admission to its document and declarations."""
        if self.projection is None:
            return self
        declarations = source_bindings.source_filter_declarations
        if not declarations:
            return self
        admitted = self.source_accepted_entries.get(declarations)
        if admitted is None:
            admitted = VirtualWorkspaceSourceProjectionCacheEntry(
                self.metadata,
                _accept_source_binding_projection(source_bindings, self.projection),
            )
            self.source_accepted_entries[declarations] = admitted
        return admitted

    def entry_for_projection(
        self, projection: VirtualWorkspaceSourceProjection,
    ) -> VirtualWorkspaceSourceProjectionCacheEntry | None:
        """Recognize only projections retained by this admitted document."""
        if self.projection is projection:
            return self
        return next((
            entry for entry in self.source_accepted_entries.values()
            if entry.projection is projection
        ), None)

    def partition_by_axes(
        self, axis_ids: Sequence[str],
    ) -> Mapping[str, VirtualWorkspaceSourceProjection]:
        """Derive missing axis views together from this retained document."""
        if self.projection is None:
            raise ValueError("Axis views require an admitted source workspace projection.")
        selected = tuple(dict.fromkeys(axis_ids))
        missing = tuple(
            axis_id for axis_id in selected
            if axis_id not in self.axis_filtered_projections
        )
        if missing:
            self.axis_filtered_projections.update(
                self.projection.partition_by_axes(missing)
            )
        return MappingProxyType({
            axis_id: self.axis_filtered_projections[axis_id] for axis_id in selected
        })


@dataclass(slots=True)
class VirtualWorkspaceSourceProjectionCache:
    """Process-local cache for projections keyed by metadata object identity."""

    projections_by_dataset_root: dict[
        str,
        VirtualWorkspaceSourceProjectionCacheEntry,
    ] = field(default_factory=dict)

    def projection_for(
        self,
        dataset_root: Path,
        metadata: WorkspaceMetadataPayload,
        *,
        source_bindings: SourceBindingsConfig | None = None,
    ) -> VirtualWorkspaceSourceProjection | None:
        dataset_key = str(dataset_root)
        cached = self.projections_by_dataset_root.get(dataset_key)
        if cached is None or cached.metadata is not metadata:
            projection = VirtualWorkspaceSourceProjection.from_workspace_metadata_if_available(
                dataset_root,
                metadata,
            )
            cached = VirtualWorkspaceSourceProjectionCacheEntry(metadata, projection)
            self.projections_by_dataset_root[dataset_key] = cached
        return (
            cached.projection
            if source_bindings is None
            else cached.accepted_for(source_bindings).projection
        )

    def filtered_by_axis(
        self,
        projection: VirtualWorkspaceSourceProjection,
        *,
        axis_id: str,
    ) -> VirtualWorkspaceSourceProjection:
        """Reuse axis views only while their admitted document owns the input.

        Runtime overlays and caller-created projections have no retained cache
        authority. Derive them directly instead of retaining old output epochs
        or identifying a released projection by its recyclable object ID.
        """
        return self.partition_by_axes(projection, axis_ids=(axis_id,))[axis_id]

    def partition_by_axes(
        self,
        projection: VirtualWorkspaceSourceProjection,
        *,
        axis_ids: Sequence[str],
    ) -> Mapping[str, VirtualWorkspaceSourceProjection]:
        """Share admitted axis views between compilation and runtime queries."""
        document_entry = self.projections_by_dataset_root.get(projection.workspace_root)
        cached = (
            None if document_entry is None
            else document_entry.entry_for_projection(projection)
        )
        if cached is None:
            return projection.partition_by_axes(axis_ids)
        return cached.partition_by_axes(axis_ids)


# One process-level default: the projection authority owns its cache, so
# callers that do not thread one explicitly (per-axis compile initialization)
# reuse the plate's derived projection instead of re-ingesting its metadata
# document for every axis. Document identity is the invalidation signal.
DEFAULT_SOURCE_PROJECTION_CACHE = VirtualWorkspaceSourceProjectionCache()
