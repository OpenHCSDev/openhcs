from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path

from polystore.filemanager import FileManager

from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.dataset_sources.interfaces import MetadataHandler
from openhcs.core.io.virtual_workspace_metadata_schema import (
    OpenHCSMetadataPayload,
    VirtualWorkspaceMapping,
)
from openhcs.core.io.virtual_workspace_source_entries import VirtualWorkspaceSourceProjectionEntries
from openhcs.core.io.virtual_workspace_source_metadata_entries import VirtualWorkspaceSourceMetadataEntries
from openhcs.core.source.source_path_identity import source_path_identity_key
from openhcs.core.source.source_projection_set import SourceProjectionMetadataSerializer
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspaceSourceProjection,
    VirtualWorkspaceSourceProjectionBuilder,
)
from openhcs.core.source.workspace_source_projection_entries import (
    DEFAULT_SOURCE_PROJECTION_CACHE,
    VirtualWorkspaceSourceProjectionCache,
    _accept_source_binding_projection,
)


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
