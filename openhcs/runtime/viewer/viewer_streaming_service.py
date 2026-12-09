"""Public viewer streaming service for plate images and ROI artifacts.

Eliminates duplication between Napari and Fiji streaming code by parametrizing
on viewer_type. Callers provide UI or agent callbacks; all heavy operations run
in background threads.
"""
from __future__ import annotations


import logging
import time
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.source.source_image_identity import SourceComponentMetadata
from dataclasses import dataclass
from pathlib import Path

from arraypipe.config.streaming_config_base import StreamingConfig
from arraypipe.dataset_sources.source import DatasetSource
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_slice_projection import RuntimeSliceProjection
from arraypipe.source.source_workspace_projection import VirtualWorkspaceSourceProjection
from arraypipe.steps.stream_component_semantics import StreamComponentMessageExtraAuthority
from arraypipe.steps.stream_image_metadata_projector import StreamImagePayloadMetadataProjector
from arraypipe.steps.stream_payload_metadata_projector import StreamSourceComponentMetadataItems
from objectstate import spawn_thread_with_context
from polystore.filemanager import FileManager
from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from polystore.streaming.viewer_transport import ViewerStreamProducer
from zmqruntime.config import ZMQConfig

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG
import openhcs.runtime.fiji.fiji_stream_visualizer
import openhcs.runtime.napari.napari_stream_visualizer  # noqa: F401
from openhcs.domains.microscopy.roi.source_metadata import ROIArchiveSourceMetadata
from openhcs.runtime.viewer.viewer_lifecycle import ManagedViewerLifecycleMixin
from openhcs.runtime.viewer.viewer_streaming_lifecycle import (
    ManualImageStreamProjectionIdentity,
    RoiStreamingRequest,
    ViewerStreamingContext,
    ViewerStreamingResult,
)
from openhcs.runtime.viewer.viewer_streaming_sources import ViewerStreamingSource

logger = logging.getLogger(__name__)

# Chunk size to prevent file descriptor exhaustion
# Each image creates a shared memory segment (file descriptor on Linux)
CHUNK_SIZE = 50


@dataclass(frozen=True)
class ImageStreamingRequest(ViewerStreamingContext):
    """Request to stream image files to one viewer."""

    filenames: tuple[str, ...]
    read_backend: str
    source_projection: VirtualWorkspaceSourceProjection | None = None
    producer: ViewerStreamProducer | None = None

    def image_plane_projection(self, image) -> RuntimePlaneAxisValueProjection | None:
        """Select only a leading axis proven singleton by its source declaration."""
        return image.metadata.singleton_plane_projection()

    def project_image(self, image):
        """Use the original projection owner for display pixels, masks and lineage."""
        projection = self.image_plane_projection(image)
        if projection is None:
            return image
        return RuntimeSliceProjection.value_for_slice(image, projection)

    def require_image_window(
        self,
        source: ViewerStreamingSource,
        filename: str,
        image,
        projection: VirtualWorkspaceSourceProjection,
    ) -> None:
        """Admit the original source window, including a declared bounded crop."""
        metadata = image.metadata
        shape_yx = metadata.spatial_shape_yx(image)
        if shape_yx is None:
            raise ValueError("Streamed image requires declared spatial Y/X axes.")
        metadata.source_spatial_domain.require_image_window(shape_yx)

    def for_request_stream_images(self, owner: StreamingService):
        """Handle request presence for StreamingService.stream_images."""
        return owner.source.source_workspace_projection() if self.source_projection is None else self.source_projection


@dataclass(frozen=True)
class FullWindowImageStreamingRequest(ImageStreamingRequest):
    """Receipt replay additionally requires its exact full native plane window."""

    def require_image_window(
        self,
        source: ViewerStreamingSource,
        filename: str,
        image,
        projection: VirtualWorkspaceSourceProjection,
    ) -> None:
        super(FullWindowImageStreamingRequest, self).require_image_window(
            source, filename, image, projection
        )
        source.require_projected_image_window(filename, image, projection)


class StreamingService:
    """Unified service for streaming images/ROIs to viewers.

    Handles all viewer communication in background threads.
    Uses callbacks for caller-owned status updates and error handling.
    """

    def __init__(
        self,
        filemanager: FileManager,
        source_handler: DatasetSource,
        plate_path: Path,
        transport_config: ZMQConfig = OPENHCS_ZMQ_CONFIG,
    ):
        self.source = ViewerStreamingSource(
            filemanager=filemanager,
            source_handler=source_handler,
            plate_path=plate_path,
        )
        self.transport_config = transport_config

    def _wait_for_viewer_ready(
        self,
        viewer: ManagedViewerLifecycleMixin,
        config: StreamingConfig,
        num_items: int,
    ) -> None:
        """Wait for viewer to be ready, registering as launching if needed."""
        # Use centralized ViewerStateManager for launching/queued state
        from zmqruntime.viewer_state import ViewerStateManager

        manager = ViewerStateManager.get_instance()

        is_already_running = viewer.runtime_endpoint.wait_ready(
            timeout=0.1,
            require_ready=True,
        )

        # Update queued images for UI display via manager. The QueueTracker
        # will later update counts precisely as images are sent/acked.
        manager.update_queued_images(
            config.viewer_family.wire_value,
            viewer.port,
            num_items,
        )

        if not is_already_running:
            logger.info(
                f"Waiting for {config.viewer_family.display_name} viewer on port {viewer.port} to become ready"
            )

            if not viewer.runtime_endpoint.wait_ready(
                timeout=15.0,
                require_ready=True,
            ):
                # Clear queued count for UI if startup failed
                manager.update_queued_images(
                    config.viewer_family.wire_value,
                    viewer.port,
                    0,
                )
                raise RuntimeError(
                    f"{config.viewer_family.display_name} viewer on port {viewer.port} failed to become ready"
                )

            logger.info(f"{config.viewer_family.display_name} viewer on port {viewer.port} is ready")

    @staticmethod
    def _require_viewer_settled(request: ViewerStreamingContext) -> None:
        """Require receiver-accepted payloads to finish viewer-native mounting."""

        if request.viewer.settle_viewer_state():
            return
        raise RuntimeError(
            "Failed to settle streamed updates for "
            f"{request.config.viewer_family.display_name} viewer on port {request.viewer.port}."
        )

    def stream_images_async(
        self,
        request: ImageStreamingRequest,
    ) -> None:
        """Load and stream images to viewer in background thread.

        Uses chunked streaming to prevent file descriptor exhaustion.
        """
        display_name = request.config.viewer_family.display_name

        def _worker():
            try:
                self.stream_images(request)
            except Exception as e:
                logger.error(f"Failed to stream images to {display_name}: {e}")
                request.status_callback(f"Error: {e}")
                request.error_callback(str(e))

        spawn_thread_with_context(
            _worker,
            name=f"stream_images_{request.config.viewer_family.wire_value}",
        )
        logger.info(
            f"Started streaming {len(request.filenames)} images to {display_name}"
        )

    def stream_images(
        self,
        request: ImageStreamingRequest,
    ) -> ViewerStreamingResult:
        """Load and stream images to a viewer before returning."""
        backend_enum = request.config.viewer_family.backend
        display_name = request.config.viewer_family.display_name
        messages: list[str] = []

        self._wait_for_viewer_ready(
            request.viewer,
            request.config,
            len(request.filenames),
        )

        total_images = len(request.filenames)
        num_chunks = (total_images + CHUNK_SIZE - 1) // CHUNK_SIZE
        logger.info(f"Streaming {total_images} images in {num_chunks} chunks")
        source_projection = (
            request.for_request_stream_images(self)
        )
        all_metadata_by_path = self.source.image_component_metadata_by_path(
            list(request.filenames), source_projection
        )
        viewer_surface = request.config.viewer_surface(
            self.source,
            self.transport_config,
        )
        source_metadata_items = self.source.image_source_metadata_items(
            request.filenames, all_metadata_by_path, source_projection
        )
        message_authority = StreamComponentMessageExtraAuthority.from_viewer_surface(
            viewer_surface,
            source_metadata_items=source_metadata_items,
        )
        producer = request.producer or ViewerStreamProducer.from_identity(
            ManualImageStreamProjectionIdentity(
                plate_path=str(self.source.plate_path),
                filenames=request.filenames,
            ).producer_identity()
        )

        for chunk_idx in range(num_chunks):
            start_idx = chunk_idx * CHUNK_SIZE
            end_idx = min(start_idx + CHUNK_SIZE, total_images)
            chunk_filenames = request.filenames[start_idx:end_idx]

            message = (
                f"Loading chunk {chunk_idx + 1}/{num_chunks} "
                f"({len(chunk_filenames)} images)..."
            )
            messages.append(message)
            request.status_callback(message)

            image_data_list = []
            file_paths = []
            for filename in chunk_filenames:
                image_data = self.source.load_image(
                    filename,
                    request.read_backend,
                    source_projection=source_projection,
                    component_metadata=all_metadata_by_path[filename],
                )
                request.require_image_window(
                    self.source, filename, image_data, source_projection
                )
                image_data_list.append(request.project_image(image_data))
                file_paths.append(filename)

            logger.info(
                f"Loaded chunk {chunk_idx + 1}/{num_chunks}: {len(image_data_list)} images"
            )

            component_order = message_authority.layout.component_order
            for indices in StreamImagePayloadMetadataProjector.partition_indices(
                (image.metadata for image in image_data_list),
                component_order,
            ):
                metadata = (image_data_list[indices[0]]).metadata
                item_fields = StreamImagePayloadMetadataProjector.item_fields(
                    metadata,
                    component_order,
                )
                partition_metadata_by_path = {
                    file_paths[index]: all_metadata_by_path[file_paths[index]]
                    for index in indices
                }
                producer_subset = producer.for_indices(
                    tuple(start_idx + index for index in indices), total_images
                )
                self.source.filemanager.save_batch(
                    [image_data_list[index].data for index in indices],
                    [file_paths[index] for index in indices],
                    backend_enum.value,
                    **message_authority.viewer_backend_kwargs(
                        producer=producer_subset,
                        source_metadata=message_authority.path_mapped_source_metadata(
                            partition_metadata_by_path,
                            item_fields=item_fields,
                        ),
                    )
                    .with_item_fields(item_fields)
                    .to_kwargs(),
                )
            logger.info(
                f"Streamed chunk {chunk_idx + 1}/{num_chunks} to {display_name}"
            )

            if chunk_idx < num_chunks - 1:
                time.sleep(0.1)

        self._require_viewer_settled(request)
        message = f"Streamed {total_images} images to {display_name}"
        logger.info("Successfully %s", message.lower())
        messages.append(message)
        request.status_callback(message)
        return ViewerStreamingResult(
            viewer_type=request.config.viewer_family.viewer_type(),
            port=request.viewer.port,
            display_name=display_name,
            payload_kind="image",
            requested_count=total_images,
            streamed_count=total_images,
            streamed_paths=tuple(request.filenames),
            messages=tuple(messages),
        )

    def stream_rois_async(
        self,
        request: RoiStreamingRequest,
    ) -> None:
        """Load and stream ROI files to viewer in background thread."""
        display_name = request.config.viewer_family.display_name

        def _worker():
            try:
                self.stream_rois(request)
            except Exception as e:
                logger.error(f"Failed to stream ROIs to {display_name}: {e}")
                request.status_callback(f"Error: {e}")
                request.error_callback(str(e))

        spawn_thread_with_context(
            _worker,
            name=f"stream_rois_{request.config.viewer_family.wire_value}",
        )

    def stream_rois(
        self,
        request: RoiStreamingRequest,
    ) -> ViewerStreamingResult:
        """Load and stream ROI files to a viewer before returning."""
        from polystore.roi import load_rois_from_zip

        backend_enum = request.config.viewer_family.backend
        display_name = request.config.viewer_family.display_name
        messages: list[str] = []

        total = len(request.roi_filenames)
        if total == 0:
            return ViewerStreamingResult(
                viewer_type=request.config.viewer_family.viewer_type(),
                port=request.viewer.port,
                display_name=display_name,
                payload_kind="rois",
                requested_count=0,
                streamed_count=0,
                streamed_paths=(),
            )

        message = f"Loading {total} ROI file(s) from disk..."
        messages.append(message)
        request.status_callback(message)

        data_list: list = []
        paths: list[str] = []
        loaded_indices: list[int] = []
        archive_metadata: list[ImagePayloadMetadata | None] = []
        geometric_domains: dict[str, tuple[SourceComponentMetadata, ...]] = {}

        for i, filename in enumerate(request.roi_filenames, 1):
            file_path = Path(self.source.plate_path) / filename
            rois = load_rois_from_zip(file_path)
            if not rois:
                logger.warning(f"No ROIs found in {file_path.name}")
                continue

            metadata = ROIArchiveSourceMetadata.decode(rois)
            if request.require_source_metadata and (
                metadata is None
                or not metadata.source_provenance.represented_source_identities
            ):
                raise ValueError(
                    f"Native ROI source metadata is required to reopen {file_path}; "
                    "artifact filenames do not establish source identity."
                )
            archive_metadata.append(metadata)
            if metadata is not None:
                geometric_domain = ROIArchiveSourceMetadata.source_component_domain(rois, metadata)
                if geometric_domain is not None:
                    geometric_domains[filename] = geometric_domain
            data_list.append(rois)
            paths.append(filename)
            loaded_indices.append(i - 1)

            if i % 5 == 0 or i == total:
                message = f"Loading ROIs: {i}/{total} file(s)..."
                messages.append(message)
                request.status_callback(message)

        if not data_list:
            message = "No ROIs loaded from any selected files."
            logger.warning(message)
            messages.append(message)
            request.status_callback(message)
            return ViewerStreamingResult(
                viewer_type=request.config.viewer_family.viewer_type(),
                port=request.viewer.port,
                display_name=display_name,
                payload_kind="rois",
                requested_count=total,
                streamed_count=0,
                streamed_paths=(),
                messages=tuple(messages),
            )

        self._wait_for_viewer_ready(
            request.viewer,
            request.config,
            len(paths),
        )

        viewer_surface = request.config.viewer_surface(
            self.source,
            self.transport_config,
        )
        external_paths = [
            path
            for path, metadata in zip(paths, archive_metadata, strict=True)
            if metadata is None
        ]
        if request.component_metadata_by_path:
            missing_metadata = tuple(
                path
                for path in external_paths
                if path not in request.component_metadata_by_path
            )
            if missing_metadata:
                raise ValueError(
                    "ROI streaming received explicit component metadata, but "
                    f"metadata was missing for {missing_metadata!r}."
                )
            metadata_by_path = {
                path: dict(request.component_metadata_by_path[path])
                for path in external_paths
            }
        else:
            metadata_by_path = self.source.roi_component_metadata_by_path(
                external_paths
            )
        metadata_by_path.update(
            (
                path,
                dict(
                    metadata.source_provenance.scalar_source_identity.component_metadata
                    or {}
                ),
            )
            for path, metadata in zip(paths, archive_metadata, strict=True)
            if metadata is not None
        )
        metadata_by_path.update(
            (path, dict(domain[0])) for path, domain in geometric_domains.items()
        )
        source_metadata_items = StreamSourceComponentMetadataItems.from_values(
            component_metadata
            for path in paths
            for component_metadata in geometric_domains.get(path, (metadata_by_path[path],))
        )
        message_authority = StreamComponentMessageExtraAuthority.from_viewer_surface(
            viewer_surface,
            source_metadata_items=source_metadata_items,
        )
        producer = request.producer or ViewerStreamProducer.from_identity(
            StreamProducerIdentity.fixed_output(
                FixedStreamProducerIdentityKind.MANUAL,
                "selected_rois",
            )
        )
        message = f"Streaming {len(paths)} ROI file(s) to {display_name}..."
        messages.append(message)
        request.status_callback(message)

        payload_metadata = [
            self.source.plate_image_metadata()
            if metadata is None
            else self.source.calibrated_metadata(metadata)
            for metadata in archive_metadata
        ]
        component_order = message_authority.layout.component_order
        item_fields_by_archive = tuple(
            ROIArchiveSourceMetadata.stream_item_fields(
                rois, metadata,
                StreamImagePayloadMetadataProjector.item_fields(metadata, component_order),
            )
            for rois, metadata in zip(data_list, payload_metadata, strict=True)
        )
        for indices in StreamImagePayloadMetadataProjector.partition_item_fields(item_fields_by_archive):
            item_fields = item_fields_by_archive[indices[0]]
            stream_backend_kwargs = message_authority.viewer_backend_kwargs(
                producer=producer.for_indices(
                    tuple(loaded_indices[index] for index in indices), total
                ),
                source_metadata=message_authority.path_mapped_source_metadata(
                    {paths[index]: metadata_by_path[paths[index]] for index in indices},
                    item_fields=item_fields,
                ),
            ).with_item_fields(item_fields)
            self.source.filemanager.save_batch(
                [data_list[index] for index in indices],
                [paths[index] for index in indices],
                backend_enum.value,
                **stream_backend_kwargs.to_kwargs(),
            )

        self._require_viewer_settled(request)
        message = (
            f"Streamed {len(paths)} ROI file(s) to {display_name} "
            f"on port {request.viewer.port}"
        )
        logger.info(message)
        messages.append(message)
        request.status_callback(message)
        return ViewerStreamingResult(
            viewer_type=request.config.viewer_family.viewer_type(),
            port=request.viewer.port,
            display_name=display_name,
            payload_kind="rois",
            requested_count=total,
            streamed_count=len(paths),
            streamed_paths=tuple(paths),
            messages=tuple(messages),
        )
