"""Agent-facing plate file streaming service."""

from __future__ import annotations
from openhcs.agent.services.plate_inspection_components import PlateInspectionFileQueryProjection
from openhcs.agent.services.plate_inspection_policies import PlateInspectionContext
from openhcs.core.payload.runtime_plane_projection import RuntimeSlicePlaneAxis

import json
from dataclasses import replace
from functools import partial
from pathlib import Path

from zmqruntime.startup import EndpointStartupPhase, EndpointStartupStatus

from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from polystore.streaming.viewer_transport import ViewerStreamProducer

from openhcs.agent.dto.common import SCHEMA_VERSION
from formbridge.contracts import AgentError, AgentWarning
from python_introspect import JsonObject
from openhcs.agent.dto.plate import (
    PlateFileStreamRequest,
    PlateFileStreamResult,
    PlatePathInspectionRequest,
)
from formbridge.bridge.dto import UiBridgeConnectionSpec
from openhcs.agent.dto.viewer import ViewerWindowStateResult
from openhcs.agent.services.plate_inspection_service import PlateInspectionService
from formbridge.bridge.service import DEFAULT_UI_BRIDGE_CONNECTION_SPEC, UiBridgeService
from openhcs.constants import Backend
from openhcs.core.config.pipeline_config import StreamingConfig
from openhcs.core.plate.plate_image_inventory import (
    PlateFileKind,
    PlateFileRecord,
)
from openhcs.core.plate.plate_file_inventory import PlateFileInventoryQuery
from openhcs.core.payload.runtime_image_values import ImagePayloadMetadata
from openhcs.core.source.open_hcs_plane_address import OpenHCSPlaneAddress
from openhcs.core.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenancePlanes,
)
from openhcs.core.source.source_projection import SourcePlaneProjection
from openhcs.core.source.source_spatial_domain import SourceSpatialDomain
from openhcs.core.source.source_workspace_projection import (
    VirtualWorkspaceSourceProjection,
    VirtualWorkspaceSourceProjectionBuilder,
)
from openhcs.core.io.viewer_streaming_service import (
    FullWindowImageStreamingRequest,
    ImageStreamingRequest,
    RoiStreamingRequest,
    StreamingService,
    StreamingViewerLifecycle,
)
from openhcs.core.io.virtual_workspace_metadata import (
    VirtualWorkspaceSourceProjectionEntries,
)
from openhcs.runtime.viewer.viewer_component_system import ViewerComponentValueDomainPayload
from openhcs.runtime.viewer.viewer_display import DeclaredAxes
from openhcs.runtime.viewer.viewer_launch import (
    DetachedViewerLaunchFailure,
    ViewerGraphicalSessionUnavailableError,
)
from openhcs.core.axes.axis_declarations import AxisFamily


def _active_declared_axes() -> DeclaredAxes:
    """Declarations of the active axis family, as a producer sends them."""
    return DeclaredAxes.of(AxisFamily.active().axes)


class PlateStreamingService:
    """Stream plate inventory records to managed viewers through public core APIs."""

    def __init__(
        self,
        plate_inspection_service: PlateInspectionService,
        ui_bridge_service: UiBridgeService,
    ) -> None:
        self._plate_inspection_service = plate_inspection_service
        self._ui_bridge_service = ui_bridge_service

    def stream_files(
        self,
        request: PlateFileStreamRequest,
        *,
        ui_bridge_connection: UiBridgeConnectionSpec = DEFAULT_UI_BRIDGE_CONNECTION_SPEC,
    ) -> PlateFileStreamResult:
        self._report_progress("Resolving viewer launch context")
        launch_context = self._ui_bridge_service.viewer_launch_context(
            ui_bridge_connection
        )
        context_plate_path = request.context_plate_path or request.plate_path
        self._report_progress("Resolving physical plate source context")
        context, errors, warnings = self._plate_inspection_service.open_context(
            PlatePathInspectionRequest(
                plate_path=context_plate_path,
                source_format=request.source_format,
                pattern_format=request.pattern_format,
            )
        )
        if errors:
            return PlateFileStreamResult(
                schema_version=SCHEMA_VERSION,
                plate_path=request.plate_path,
                requested_source_format=request.source_format,
                viewer_config_key=request.viewer_config_key,
                errors=errors,
                warnings=warnings,
            )
        if context is None:
            raise RuntimeError(
                "Plate context resolution returned no context and no error."
            )

        inventory_plate_path = context.plate_path
        return request.for_request_stream_files(self, warnings, inventory_plate_path, context, launch_context)

    @staticmethod
    def _report_progress(message: str) -> None:
        """Use the original request-local relay, without a viewer observer/store."""
        EndpointStartupStatus(
            EndpointStartupPhase.PREPARING_CAPABILITIES, message,
        ).publish()

    def _record_stream_status(self, messages: list[str], message: str) -> None:
        """Preserve the original receipt while relaying its core-owned stage."""
        messages.append(message)
        self._report_progress(message)

    @staticmethod
    def _inventory_source_projection(
        records: tuple[PlateFileRecord, ...],
        context: PlateInspectionContext,
    ) -> VirtualWorkspaceSourceProjection | None:
        """Carry inventory-owned physical image identities into viewer loading."""
        builder = VirtualWorkspaceSourceProjectionBuilder(
            context.handler.metadata_handler.source_workspace_root(context.plate_path)
        )
        projections = {}
        for record in records:
            image_path = record.streamable_image_path
            if image_path is None:
                continue
            record.for_record_inventory_source_projection(image_path, builder, projections)
        builder.ingest_source_projections(
            VirtualWorkspaceSourceProjectionEntries(projections)
        )
        return builder.projection() if builder.workspace_source_refs else None

    def _receipt_source_projection(
        self,
        request: PlateFileStreamRequest,
        records: tuple[PlateFileRecord, ...],
        context: PlateInspectionContext,
    ) -> tuple[VirtualWorkspaceSourceProjection | None, ViewerStreamProducer | None]:
        """Project canonical historical bindings without replacing native pixel facts."""
        resource = request.source_receipt
        if resource is None:
            return None, None
        if resource.path is None or resource.sha256 is None:
            raise ValueError(
                "Image source receipt requires a physical path and SHA256."
            )
        path = self._plate_inspection_service.resolve_readable_path(resource.path)
        if resource.uri != path.as_uri() or resource.mime_type != "application/json":
            raise ValueError(
                "Image source receipt requires its exact physical JSON URI."
            )
        data = context.filemanager.read_verified_source_bytes(
            path,
            Backend.DISK.value,
            base_path=path.parent,
            expected_sha256=resource.sha256,
        )
        if resource.size_bytes is not None and resource.size_bytes != len(data):
            raise ValueError(
                "Image source receipt byte count conflicts with its resource."
            )
        state = ViewerWindowStateResult.from_mapping(json.loads(data))
        builder = VirtualWorkspaceSourceProjectionBuilder(
            context.handler.metadata_handler.source_workspace_root(context.plate_path)
        )
        projections = {}
        producers = []
        image_records = tuple(
            streamable
            for record in records
            for streamable in record.as_streamable_record_tuple()
        )
        if not image_records:
            raise ValueError(
                "Image source receipt requires at least one resolved image."
            )
        for image_record in image_records:
            image_path = image_record.streamable_image_path
            source_ref = image_record.require_image_source_ref()
            record, producer = state.image_payload_binding_for(image_path)
            producers.append(producer)
            plane_domain = ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
                record.summary.require_plane_components(),
                declared_axes=_active_declared_axes(), context="image receipt plane coordinates",
            )
            planes = SourceImageProvenancePlanes.from_component_domain(
                path=image_path,
                fixed_components=record.components,
                aggregate_components=plane_domain.to_wire_mapping(),
                plane_count=record.summary.full_image_plane_count,
            )
            domain = record.summary.source_domain
            first_components = planes.component_metadata[0]
            projection = SourcePlaneProjection(
                address=OpenHCSPlaneAddress(
                    (component, first_components[component.name])
                    for component in AxisFamily.active().axes
                ),
                ref=source_ref,
                source_metadata=first_components,
                image_metadata=ImagePayloadMetadata(
                    plane_axis=RuntimeSlicePlaneAxis,
                    source_provenance=SourceImageProvenance(
                        source_path=image_path,
                        source_component_metadata=record.components,
                        source_image_provenance_planes=planes,
                    ),
                    source_spatial_domain=SourceSpatialDomain(
                        origin_yx=domain.origin_yx,
                        source_shape_yx=domain.source_shape_yx,
                    ),
                    source_voxel_spacing=record.summary.voxel_spacing,
                ),
            )
            builder.record_workspace_source_path(image_path, projection.ref)
            builder.record_source_metadata(image_path, projection.source_metadata)
            projections[image_path] = projection
        builder.ingest_source_projections(
            VirtualWorkspaceSourceProjectionEntries(projections)
        )
        return builder.projection(), ViewerStreamProducer.from_identities(producers)

    @staticmethod
    def interactive_viewer_unavailable_error(
        exception: ViewerGraphicalSessionUnavailableError,
        *,
        plate_path: str,
    ) -> AgentError:
        return AgentError.from_exception(
            "interactive_viewer_unavailable",
            exception,
            hint=(
                "Start the OpenHCS GUI in an interactive desktop session and "
                "retry. The standalone tool will use its validated UI bridge "
                "descriptor automatically."
            ),
            path=plate_path,
        )

    @staticmethod
    def detached_viewer_launch_error(
        exception: DetachedViewerLaunchFailure,
    ) -> AgentError:
        return AgentError.from_exception(
            "plate_file_stream_failed",
            exception,
            hint=(
                "The bounded tail of the detached viewer launch log is included "
                "in this error. Inspect the structured path for the complete log."
            ),
            path=str(exception.log_file),
        )

    @staticmethod
    def stream_failed_error(
        exception: Exception,
        *,
        plate_path: str,
    ) -> AgentError:
        return AgentError.from_exception(
            "plate_file_stream_failed",
            exception,
            path=plate_path,
        )

    @staticmethod
    def _streaming_config(request: PlateFileStreamRequest) -> StreamingConfig:
        config_type = StreamingConfig.config_type_for_key(request.viewer_config_key)
        values = {
            "enabled": True,
            **request.connection.specified_runtime_arguments(),
        }
        return request.apply_display_config(config_type(**values))

    @classmethod
    def _resolve_records(
        cls,
        request: PlateFileStreamRequest,
        inventory,
    ) -> tuple[PlateFileRecord, ...]:
        kinds = PlateFileInventoryQuery.kinds_for(request.kind)
        if request.file_paths:
            return tuple(
                inventory.require_stream_record(file_path, kinds=kinds)
                for file_path in request.file_paths
            )
        requested_limit = max(0, int(request.limit))
        if requested_limit == 0:
            return ()

        inventory_query = PlateFileInventoryQuery(
            kinds=kinds,
            path_contains=request.path_contains,
            component_filters=request.component_filters,
            offset=0,
            limit=requested_limit,
        )
        query = inventory.query_files(inventory_query)
        if (
            cls._streamable_record_count(query.records) < requested_limit
            and query.truncated_count
        ):
            query = inventory.query_files(
                replace(inventory_query, limit=query.total_count)
            )
        return cls._query_streamable_records(query.records, requested_limit)

    @classmethod
    def _query_streamable_records(
        cls,
        records: tuple[PlateFileRecord, ...],
        limit: int,
    ) -> tuple[PlateFileRecord, ...]:
        streamable_records = tuple(
            record for record in records if cls._is_streamable_record(record)
        )
        if streamable_records:
            return streamable_records[:limit]
        return records[:limit]

    @classmethod
    def _streamable_record_count(
        cls,
        records: tuple[PlateFileRecord, ...],
    ) -> int:
        return sum(1 for record in records if cls._is_streamable_record(record))

    @staticmethod
    def _is_streamable_record(record: PlateFileRecord) -> bool:
        return (
            record.streamable_image_path is not None
            or record.streamable_roi_path is not None
        )

    @classmethod
    def _streamable_paths(
        cls,
        records: tuple[PlateFileRecord, ...],
    ) -> tuple[
        tuple[str, ...],
        tuple[str, ...],
        dict[str, JsonObject],
        tuple[PlateFileRecord, ...],
    ]:
        image_paths: list[str] = []
        roi_paths: list[str] = []
        roi_component_metadata_by_path: dict[str, JsonObject] = {}
        skipped_records: list[PlateFileRecord] = []
        for record in records:
            if not cls._is_streamable_record(record):
                skipped_records.append(record)
                continue
            image_path = record.streamable_image_path
            roi_path = record.streamable_roi_path
            if image_path is not None:
                image_paths.append(image_path)
            elif roi_path is not None:
                roi_paths.append(roi_path)
                if record.metadata:
                    roi_component_metadata_by_path[roi_path] = dict(record.metadata)
        return (
            tuple(image_paths),
            tuple(roi_paths),
            roi_component_metadata_by_path,
            tuple(skipped_records),
        )

    @staticmethod
    def _record_summaries(records: tuple[PlateFileRecord, ...]):
        return tuple(
            PlateInspectionFileQueryProjection.record(
                record,
                include_preview=False,
                max_preview_lines=0,
                max_preview_bytes=0,
            )
            for record in records
        )
