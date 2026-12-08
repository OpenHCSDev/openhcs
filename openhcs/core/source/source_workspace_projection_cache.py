from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType

from polystore.filemanager import FileManager

from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.io.virtual_workspace_metadata_schema import (
    OpenHCSMetadataPayload,
    VirtualWorkspaceMapping,
)
from openhcs.core.io.virtual_workspace_source_entries import VirtualWorkspaceSourceProjectionEntries
from openhcs.core.io.virtual_workspace_source_metadata_entries import VirtualWorkspaceSourceMetadataEntries
from openhcs.core.source.source_metadata import SourceMetadataFields
from openhcs.core.source.source_metadata_filters import SourceFilterClause
from openhcs.core.source.source_path_identity import source_path_identity_key
from openhcs.core.source.source_projection_set import SourceProjectionMetadataSerializer
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspaceSourceProjection,
    VirtualWorkspaceSourceProjectionBuilder,
)
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup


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

    metadata: OpenHCSMetadataPayload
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
        metadata: OpenHCSMetadataPayload,
        *,
        source_bindings: SourceBindingsConfig | None = None,
    ) -> VirtualWorkspaceSourceProjection | None:
        dataset_key = str(dataset_root)
        cached = self.projections_by_dataset_root.get(dataset_key)
        if cached is None or cached.metadata is not metadata:
            projection = VirtualWorkspaceSourceProjection.from_openhcs_metadata_if_available(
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


@dataclass(frozen=True)
class WorkspaceSourceProjections:
    """Projection authority for source-workspace metadata owned by a plate handler."""

    dataset_root: Path
    metadata_handler: MetadataHandler
    filemanager: FileManager
    cache: VirtualWorkspaceSourceProjectionCache | None = None
    source_bindings: SourceBindingsConfig | None = None
    _workspace_metadata_handler: OpenHCSMetadataHandler | None = field(
        default=None, init=False, compare=False, repr=False,
    )

    @classmethod
    def from_context(
        cls,
        context: ExecutingContext,
        *,
        cache: VirtualWorkspaceSourceProjectionCache | None = None,
    ) -> WorkspaceSourceProjections:
        return RuntimeWorkspaceSourceProjections(
            dataset_root=Path(context.dataset_root),
            metadata_handler=context.microscope_handler.metadata_handler,
            filemanager=context.filemanager,
            cache=DEFAULT_SOURCE_PROJECTION_CACHE if cache is None else cache,
            context=context,
            source_bindings=context.microscope_handler.source_bindings_still_required(),
        )

    @classmethod
    def from_dataset_metadata(
        cls,
        *,
        dataset_root: Path,
        metadata_handler: MetadataHandler,
        filemanager: FileManager,
        cache: VirtualWorkspaceSourceProjectionCache | None = None,
        source_bindings: SourceBindingsConfig | None = None,
    ) -> WorkspaceSourceProjections:
        """Build projection authority from the dataset-level metadata owners."""

        return cls(
            dataset_root=dataset_root,
            metadata_handler=metadata_handler,
            filemanager=filemanager,
            cache=DEFAULT_SOURCE_PROJECTION_CACHE if cache is None else cache,
            source_bindings=source_bindings,
        )

    def is_bound_to_context(self, context: ExecutingContext) -> bool:
        """Compare actual owners, never identities of already-released objects."""
        if not (
            self.dataset_root == Path(context.dataset_root)
            and self.metadata_handler is context.microscope_handler.metadata_handler
            and self.filemanager is context.filemanager
        ):
            return False
        return self.source_bindings == context.microscope_handler.source_bindings_still_required()

    def metadata_handlers(self) -> tuple[MetadataHandler, ...]:
        """Observe workspace eligibility live while retaining admitted providers."""
        handlers, workspace_handler = self.metadata_handler.workspace_metadata_handlers(
            self.dataset_root,
            self.filemanager,
            self._workspace_metadata_handler,
        )
        if workspace_handler is not self._workspace_metadata_handler:
            object.__setattr__(self, "_workspace_metadata_handler", workspace_handler)
        return handlers

    def metadata_documents(self) -> tuple[OpenHCSMetadataPayload, ...]:
        documents: list[OpenHCSMetadataPayload] = []
        for metadata_handler in self.metadata_handlers():
            metadata = metadata_handler.source_workspace_metadata_document(
                self.dataset_root
            )
            if metadata is None:
                continue
            if not isinstance(metadata, Mapping):
                raise RuntimeError(
                    "Source workspace metadata document must be a mapping."
                )
            documents.append(metadata)
        return tuple(documents)

    def _projection_for_axis(
        self,
        projection: VirtualWorkspaceSourceProjection,
        *,
        axis_id: str,
    ) -> VirtualWorkspaceSourceProjection:
        """Derive an explicitly requested axis from this source owner."""
        if self.cache is None:
            return projection.filtered_by_axis(axis_id=axis_id)
        return self.cache.filtered_by_axis(projection, axis_id=axis_id)

    def projection_if_available(
        self, *, axis_id: str | None = None,
    ) -> VirtualWorkspaceSourceProjection | None:
        workspace_root = self.metadata_handler.source_workspace_root(self.dataset_root)
        for metadata in self.metadata_documents():
            if self.cache is None:
                projection = VirtualWorkspaceSourceProjection.from_openhcs_metadata_if_available(
                    workspace_root,
                    metadata,
                )
                if projection is not None and self.source_bindings is not None:
                    projection = _accept_source_binding_projection(
                        self.source_bindings, projection
                    )
            else:
                projection = self.cache.projection_for(
                    workspace_root, metadata, source_bindings=self.source_bindings,
                )
            if projection is None:
                continue
            return (
                projection
                if axis_id is None
                else self._projection_for_axis(projection, axis_id=axis_id)
            )
        return None

    def projection_or_empty(
        self, *, axis_id: str | None = None,
    ) -> VirtualWorkspaceSourceProjection:
        projection = self.projection_if_available(axis_id=axis_id)
        if projection is not None:
            return projection
        return VirtualWorkspaceSourceProjection.empty(self.dataset_root)


@dataclass(frozen=True)
class RuntimeWorkspaceSourceProjections(
    WorkspaceSourceProjections
):
    """Read completed same-plate outputs from their execution observation owner."""

    context: ExecutingContext = field(kw_only=True, compare=False, repr=False)

    def is_bound_to_context(self, context: ExecutingContext) -> bool:
        return self.context is context and super(
            RuntimeWorkspaceSourceProjections, self
        ).is_bound_to_context(context)

    def projection_if_available(
        self, *, axis_id: str | None = None,
    ) -> VirtualWorkspaceSourceProjection | None:
        projection = super(
            RuntimeWorkspaceSourceProjections, self
        ).projection_if_available()
        produced_entries = tuple(
            entries
            for target, entries in (
                self.context.completed_step_outputs.source_projection_entries_by_target.items()
            )
            if source_path_identity_key(target.dataset_root)
            == source_path_identity_key(self.dataset_root)
            and not entries.is_empty
        )
        if not produced_entries:
            if projection is None:
                return None
            return (
                projection
                if axis_id is None
                else self._projection_for_axis(projection, axis_id=axis_id)
            )
        builder = VirtualWorkspaceSourceProjectionBuilder(self.dataset_root)
        if projection is not None:
            builder.ingest_workspace_mapping(
                VirtualWorkspaceMapping(projection.source_refs_by_virtual_path)
            )
            builder.ingest_source_projections(
                VirtualWorkspaceSourceProjectionEntries(
                    projection.source_projections_by_virtual_path
                )
            )
            builder.ingest_source_metadata(
                VirtualWorkspaceSourceMetadataEntries(projection.source_metadata_by_path)
            )
        for entries in produced_entries:
            fields = SourceProjectionMetadataSerializer.workspace_fields(
                entries.projection_paths
            )
            builder.ingest_workspace_mapping(
                VirtualWorkspaceMapping.from_subdirectory(fields)
            )
            builder.ingest_accepted_subdirectory(fields, entries)
        built = builder.projection()
        return (
            built
            if axis_id is None
            else self._projection_for_axis(built, axis_id=axis_id)
        )
