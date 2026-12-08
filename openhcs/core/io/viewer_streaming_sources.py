from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from hashlib import sha256
from json import dumps
from pathlib import Path
from typing import ClassVar

from polystore.filemanager import FileManager
from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from polystore.streaming.viewer_transport import (
    ViewerStreamProducer,
    ViewerStreamSourceIdentity,
)
from zmqruntime.config import ZMQConfig
from zmqruntime.viewer_protocol import ViewerWireMapping

from openhcs.core.config.pipeline_config import StreamingConfig
from openhcs.core.config.streaming_config_declarations import ViewerType
from openhcs.core.dataset_sources.source import DatasetSource
from openhcs.core.payload.runtime_image_loading import ImagePayloadSourceMetadataContext
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from openhcs.core.source.source_workspace_projection_cache import WorkspaceSourceProjections
from openhcs.core.source.workspace_path_lookup import VirtualWorkspacePathLookup
from openhcs.core.steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems
from openhcs.runtime.viewer.viewer_launch import ViewerGraphicalSessionUnavailableError
from openhcs.runtime.viewer.viewer_launch_environment import ViewerLaunchContext
from openhcs.runtime.viewer.viewer_lifecycle import (
    ManagedViewerLifecycleMixin,
    ViewerConnectedExternal,
)
from openhcs.runtime.viewer.viewer_protocol import ViewerProcessLaunchReuseCheck
from openhcs.runtime.zmq.zmq_config import OPENHCS_ZMQ_CONFIG

ROI_ARCHIVE_SUFFIX = ".roi.zip"


SOURCE_FILENAME_EXTENSIONS = (".tif", ".tiff", ".png", ".jpg", ".jpeg")


@dataclass(frozen=True)
class ViewerStreamingContext:
    """Shared viewer/request context for asynchronous streaming operations."""

    viewer: ManagedViewerLifecycleMixin
    config: StreamingConfig
    status_callback: Callable[[str], None]
    error_callback: Callable[[str], None]


@dataclass(frozen=True)
class ManualImageStreamProjectionIdentity:
    """Exact route identity for one manually selected source-image set."""

    plate_path: str
    filenames: tuple[str, ...]

    OUTPUT_KEY: ClassVar[str] = "selected_images"

    def producer_identity(self) -> StreamProducerIdentity:
        """Return the producer identity for this exact selection."""

        canonical_selection = dumps(
            {
                "plate_path": self.plate_path,
                "filenames": sorted(self.filenames),
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        projection_digest = sha256(canonical_selection.encode("utf-8")).hexdigest()
        return replace(
            StreamProducerIdentity.fixed_output(
                FixedStreamProducerIdentityKind.MANUAL,
                self.OUTPUT_KEY,
            ),
            projection_key=f"{self.OUTPUT_KEY}_{projection_digest}",
        )


@dataclass(frozen=True)
class RoiStreamingRequest(ViewerStreamingContext):
    """Request to stream ROI files to one viewer."""

    roi_filenames: tuple[str, ...]
    component_metadata_by_path: Mapping[str, ViewerWireMapping] = field(
        default_factory=dict
    )
    producer: ViewerStreamProducer | None = None
    require_source_metadata: bool = False


@dataclass(frozen=True)
class ViewerStreamingResult:
    """Synchronous result for one manual viewer streaming request."""

    viewer_type: ViewerType
    port: int
    display_name: str
    payload_kind: str
    requested_count: int
    streamed_count: int
    streamed_paths: tuple[str, ...]
    messages: tuple[str, ...] = ()


class StreamingViewerLifecycle:
    """Shared lifecycle entrypoint for manual and orchestrated viewer streaming."""

    @staticmethod
    def get_or_create_visualizer(
        *,
        filemanager: FileManager,
        config: StreamingConfig,
        visualizer_config=None,
        transport_config: ZMQConfig = OPENHCS_ZMQ_CONFIG,
        fresh: bool = True,
        ready_timeout: float = 30.0,
        launch_context: ViewerLaunchContext | None = None,
    ) -> ManagedViewerLifecycleMixin:
        from zmqruntime import ViewerStateManager, get_or_create_viewer
        from zmqruntime.queue_tracker import GlobalQueueTrackerRegistry


        resolved_launch_context = (
            launch_context or ViewerLaunchContext.inherited_graphical_session()
        )
        registry = GlobalQueueTrackerRegistry()
        registry.get_or_create_tracker(config.port, config.viewer_family.wire_value)
        manager = ViewerStateManager.get_instance()

        if fresh:
            manager.release_viewer(
                config.viewer_family.wire_value,
                config.port,
                stop=True,
                force=True,
            )
        created_viewer: ManagedViewerLifecycleMixin | None = None

        def create_viewer() -> ManagedViewerLifecycleMixin:
            nonlocal created_viewer
            created_viewer = StreamingViewerLifecycle._create_managed_visualizer(
                filemanager=filemanager,
                config=config,
                visualizer_config=visualizer_config,
                transport_config=transport_config,
                launch_context=resolved_launch_context,
            )
            if not fresh and created_viewer.existing_viewer_is_ready():
                created_viewer.lifecycle = ViewerConnectedExternal
            return created_viewer

        try:
            viewer, _created = get_or_create_viewer(
                viewer_type=config.viewer_family.wire_value,
                port=config.port,
                factory=create_viewer,
                wait_for_ready=True,
                ready_timeout=ready_timeout,
                reuse_admission=ViewerProcessLaunchReuseCheck(
                    config.viewer_process_launch_config()
                ),
            )
        except ViewerGraphicalSessionUnavailableError:
            raise
        except Exception as exc:
            if created_viewer is not None:
                raise created_viewer.detached_launch_request().failure(exc) from exc
            raise
        return viewer

    @staticmethod
    def _create_managed_visualizer(
        *,
        filemanager: FileManager,
        config: StreamingConfig,
        visualizer_config,
        transport_config: ZMQConfig,
        launch_context: ViewerLaunchContext,
    ) -> ManagedViewerLifecycleMixin:
        del visualizer_config
        visualizer_cls = ManagedViewerLifecycleMixin.for_viewer_family(
            config.viewer_family
        )
        viewer = visualizer_cls(
            filemanager=filemanager,
            runtime_config=config.viewer_runtime_config(transport_config),
        )
        viewer.configure_launch_context(launch_context)
        return viewer


class StreamingSourceFilenameAuthority:
    """Resolve source-image filename candidates for streamed viewer artifacts."""

    @staticmethod
    def roi_artifact_stem(filename: str) -> str:
        name = Path(filename).name
        if name.lower().endswith(ROI_ARCHIVE_SUFFIX):
            return name[: -len(ROI_ARCHIVE_SUFFIX)]
        return Path(name).stem

    @classmethod
    def source_filename_candidates_for_roi(cls, filename: str) -> tuple[str, ...]:
        """Return plausible source-image names for an analysis ROI artifact."""
        candidates: list[str] = []

        def add(value: str) -> None:
            if value and value not in candidates:
                candidates.append(value)

        name = Path(filename).name
        stem = cls.roi_artifact_stem(name)
        add(name)
        add(stem)

        bases = [stem]
        for pattern in (
            r"^(?P<base>.+)_step\d+_rois$",
            r"^(?P<base>.+)_step\d+$",
            r"^(?P<base>.+)_rois$",
        ):
            match = re.match(pattern, stem)
            if match:
                bases.append(match.group("base"))

        parts = stem.split("_")
        for end in range(len(parts) - 1, 0, -1):
            bases.append("_".join(parts[:end]))

        for base in bases:
            add(base)
            if not Path(base).suffix:
                for extension in SOURCE_FILENAME_EXTENSIONS:
                    add(f"{base}{extension}")

        return tuple(candidates)

    @staticmethod
    def source_filename_candidates_for_image(filename: str) -> tuple[str, ...]:
        name = Path(filename).name
        if filename == name:
            return (name,)
        return (filename, name)


@dataclass(frozen=True, kw_only=True)
class ViewerStreamingSource(ViewerStreamSourceIdentity):
    """Source authority for viewer streaming from one initialized plate."""

    filemanager: FileManager
    microscope_handler: DatasetSource

    def source_workspace_projection(self) -> VirtualWorkspaceSourceProjection:
        return WorkspaceSourceProjections.from_dataset_metadata(
            dataset_root=Path(self.plate_path),
            metadata_handler=self.microscope_handler.metadata_handler,
            filemanager=self.filemanager,
        ).projection_or_empty()

    def plate_image_metadata(self) -> ImagePayloadMetadata:
        """Return acquisition-owned calibration for source-pixel coordinates."""
        return ImagePayloadMetadata(
            source_voxel_spacing=self.microscope_handler.metadata_handler.source_voxel_spacing(
                self.plate_path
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
        parser = self.microscope_handler.parser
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
