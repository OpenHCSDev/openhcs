from __future__ import annotations
from arraypipe.dataset_sources.interfaces import ImageMetadataHandler

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path

from arraypipe.dataset_sources.source import DatasetSource
from arraypipe.payload.runtime_image_loading import ImagePayloadSourceMetadataContext
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.source.source_image_identity import SourceImageIdentity
from arraypipe.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from arraypipe.source.source_workspace_projection_cache import WorkspaceSourceProjections
from arraypipe.source.workspace_path_lookup import VirtualWorkspacePathLookup
from arraypipe.steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems
from polystore.filemanager import FileManager
from polystore.streaming.viewer_transport import ViewerStreamSourceIdentity
from zmqruntime.viewer_protocol import ViewerWireMapping

from openhcs.runtime.viewer.viewer_streaming_lifecycle import StreamingSourceFilenameAuthority


@dataclass(frozen=True, kw_only=True)
class ViewerStreamingSource(ViewerStreamSourceIdentity):
    """Source authority for viewer streaming from one initialized plate."""

    filemanager: FileManager
    source_handler: DatasetSource

    def source_workspace_projection(self) -> VirtualWorkspaceSourceProjection:
        return WorkspaceSourceProjections.from_dataset_metadata(
            dataset_root=Path(self.plate_path),
            metadata_handler=self.source_handler.metadata_handler,
            filemanager=self.filemanager,
        ).projection_or_empty()

    def plate_image_metadata(self) -> ImagePayloadMetadata:
        """Return acquisition-owned calibration for source-pixel coordinates."""
        metadata_handler = self.source_handler.metadata_handler
        if not isinstance(metadata_handler, ImageMetadataHandler):
            raise TypeError(f'Expected ImageMetadataHandler, got {type(metadata_handler).__name__}')
        return ImagePayloadMetadata(
            source_voxel_spacing=metadata_handler.at(self.plate_path).source_voxel_spacing(
                )
        )

    def calibrated_metadata(
        self, metadata: ImagePayloadMetadata
    ) -> ImagePayloadMetadata:
        """Fill absent spacing from the acquisition without replacing native facts."""
        if metadata.source_voxel_spacing.has_values:
            return metadata
        return metadata.with_source_spatial_context_from(
            self.plate_image_metadata()
        )

    def load_image(
        self,
        filename: str,
        read_backend: str,
        *,
        source_projection: VirtualWorkspaceSourceProjection,
        component_metadata: ViewerWireMapping,
    ):
        workspace_root = Path(source_projection.workspace_root or self.plate_path)
        lookup = VirtualWorkspacePathLookup.from_paths(
            filename, str(workspace_root / filename)
        )
        source_ref = source_projection.source_ref_for(lookup)
        backend = read_backend if source_ref is None else source_ref.backend
        source_path = source_projection.resolved_source_path_for(
            lookup, self.filemanager
        )
        source_address = (
            source_path
            if source_ref is None
            else str(
                self.filemanager.resolve_address(
                    source_ref.backend_address,
                    backend,
                    base_path=workspace_root,
                )
            )
        )
        image = self.filemanager.load(source_address, backend)
        if source_ref is not None:
            image = source_ref.project_source_axes(image)
        image = source_projection.project_unbound_payload(lookup, image)
        metadata = ImagePayloadSourceMetadataContext(
            source_identity=SourceImageIdentity(
                lookup.full_virtual_path,
                source_projection.source_metadata_for(lookup) or component_metadata,
            ),
            read_backend=backend,
            filemanager=self.filemanager,
            source_address=source_address,
        ).metadata(image)
        metadata = self.calibrated_metadata(metadata)
        return metadata.payload_with(
            image.data, image.mask
        )

    def component_metadata_by_path(
        self,
        paths: list[str],
        candidate_names_for_path: Callable[[str], tuple[str, ...]],
        artifact_label: str,
    ) -> dict[str, ViewerWireMapping]:
        parser = self.source_handler.parser
        metadata_by_path: dict[str, ViewerWireMapping] = {}

        for path in paths:
            parsed = None
            for candidate in candidate_names_for_path(path):
                parsed = parser.parse_filename(candidate)
                if parsed is not None:
                    break

            if parsed is None:
                raise ValueError(
                    "Could not resolve source-plane metadata for "
                    f"{artifact_label} {path!r}; streaming requires explicit "
                    "component metadata."
                )
            metadata_by_path[path] = dict(parsed.component_wire_mapping())

        return metadata_by_path

    def image_component_metadata_by_path(
        self,
        paths: list[str],
        source_projection: VirtualWorkspaceSourceProjection | None = None,
    ) -> dict[str, ViewerWireMapping]:
        if source_projection is None:
            return self.component_metadata_by_path(
                paths,
                StreamingSourceFilenameAuthority.source_filename_candidates_for_image,
                "image",
            )
        metadata_by_path = {
            path: metadata
            for path in paths
            if (
                metadata := source_projection.source_metadata_for(
                    VirtualWorkspacePathLookup.from_paths(
                        path, str(Path(self.plate_path) / path)
                    )
                )
            )
            is not None
        }
        metadata_by_path.update(
            self.component_metadata_by_path(
                [path for path in paths if path not in metadata_by_path],
                StreamingSourceFilenameAuthority.source_filename_candidates_for_image,
                "image",
            )
        )
        return metadata_by_path

    def require_projected_image_window(
        self, filename: str, image, source_projection: VirtualWorkspaceSourceProjection
    ) -> None:
        """Validate a request-authored full-window binding against loaded pixels."""
        projection = source_projection.source_projection_for(
            VirtualWorkspacePathLookup.from_paths(
                filename, str(Path(self.plate_path) / filename)
            )
        )
        if projection is None:
            raise ValueError('Explicit image projection requires a metadata-bearing source.')
        projection.for_projection_require_projected_image_window(image)

    def image_source_metadata_items(
        self,
        paths: tuple[str, ...],
        metadata_by_path: Mapping[str, ViewerWireMapping],
        source_projection: VirtualWorkspaceSourceProjection,
    ) -> StreamSourceComponentMetadataItems:
        """Include declared pixel-plane coordinates, never mere contributors."""
        values = []
        for path in paths:
            projection = source_projection.source_projection_for(
                VirtualWorkspacePathLookup.from_paths(
                    path, str(Path(self.plate_path) / path)
                )
            )
            metadata = None if projection is None else projection.image_metadata
            if metadata is not None:
                values.extend(
                    metadata.plane_axis.viewer_stream_metadata_items(
                        metadata,
                        metadata_by_path[path],
                        items_cls=StreamSourceComponentMetadataItems,
                        identity_cls=SourceImageIdentity,
                    )
                )
            else:
                values.append(metadata_by_path[path])
        return StreamSourceComponentMetadataItems.from_values(values)

    def roi_component_metadata_by_path(
        self,
        paths: list[str],
    ) -> dict[str, ViewerWireMapping]:
        return self.component_metadata_by_path(
            paths,
            StreamingSourceFilenameAuthority.source_filename_candidates_for_roi,
            "ROI artifact",
        )
