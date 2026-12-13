"""OpenHCS microscopy-specific UI bridge capability declarations."""

from __future__ import annotations

from arraypipe.agent.capability_declarations import (
    MainThreadProgressCapability,
    ProgressAcknowledgedCapability,
)
from arraypipe.agent.capability_exposition import (
    CapabilityRole,
    CapabilityTargetContext,
    CapabilityWorkflowGroup,
    CapabilityWorkflowStage,
)
from arraypipe.agent.capability_transport import ToolName
from arraypipe.agent.ui_bridge_capabilities import (
    UiBridgeCapability,
    UiWorkflowMutationCapabilityMixin,
)
from arraypipe.agent.services.ui_bridge_service import UiBridgeSessionEventsOperation
from arraypipe.agent.ui_connection import AgentConnectionRequestServiceInvocation

from openhcs.agent.dto.plate_selected_dto import (
    SelectedPlateFileQueryRequest,
    SelectedPlateFileQueryResult,
    SelectedPlateFileStreamRequest,
    SelectedPlateFileStreamResult,
    SelectedPlateImageInspectionRequest,
    SelectedPlateImageInspectionResult,
    SelectedPlateImageSampleRequest,
    SelectedPlateImageSampleResult,
)
from openhcs.agent.services.ui_bridge_service import UiBridgeSelectedPlateWorkflowOperation


class UiSelectedPlateCapability(UiBridgeCapability):
    """Capability that uses the current PlateManager selection as its plate."""

    exposition = UiBridgeCapability.exposition.refine(
        workflow_group=CapabilityWorkflowGroup.UI_SELECTED_PLATE,
        workflow_stage=CapabilityWorkflowStage.DATA_PREPARATION,
        target_context=CapabilityTargetContext.UI_SELECTED_PLATE,
        role=CapabilityRole.MODE_VARIANT,
    )


class UiSelectedPlateReadCapability(UiSelectedPlateCapability):
    """Read-only selected-plate capability guarded by the UI bridge auth token and path policy."""

    runtime_requirements = ("running_openhcs_ui_bridge",)
    security_requirements = ("ui_bridge_auth_token", "AgentPathPolicy readable root")


class UiInspectSelectedPlateImagesCapability(UiSelectedPlateReadCapability):
    wire_name = ToolName("ui_inspect_selected_plate_images")
    cli_command = "selected-plate-images"
    title = "Inspect selected plate images"
    description = (
        "Reads the current PlateManager selection from the running UI bridge, "
        "requires exactly one selected plate, resolves the selected, source, "
        "or output plate target, then returns the same read-only image inventory "
        "and microscope metadata produced by openhcs_inspect_plate_path."
    )
    service = "plate_inspection"
    data_exposure = (
        "ui_selected_plate_path",
        "microscope_metadata",
        "image_file_names",
        "result_artifact_names",
        "filename_parse_summaries",
    )
    input_contract = SelectedPlateImageInspectionRequest
    output_contract = SelectedPlateImageInspectionResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.selected_plate_service,
        method=lambda service, request, connection: service.inspect_images(
            request,
            connection,
        ),
    )


class UiQuerySelectedPlateFilesCapability(UiSelectedPlateReadCapability):
    wire_name = ToolName("ui_query_selected_plate_files")
    cli_command = "selected-plate-files"
    title = "Query selected plate files"
    description = (
        "Reads the current PlateManager selection from the running UI bridge, "
        "requires exactly one selected plate, then returns the same image/result "
        "file records produced by openhcs_query_plate_files."
    )
    service = "selected_plate"
    data_exposure = (
        "ui_selected_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "result_artifact_names",
        "file_metadata",
    )
    input_contract = SelectedPlateFileQueryRequest
    output_contract = SelectedPlateFileQueryResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.selected_plate_service,
        method=lambda service, request, connection: service.query_files(
            request,
            connection,
        ),
    )


class UiSampleSelectedPlateImageCapability(UiSelectedPlateReadCapability):
    wire_name = ToolName("ui_sample_selected_plate_image")
    cli_command = "selected-plate-sample"
    title = "Sample selected plate image"
    description = (
        "Sample a selected-plate image after reading the current PlateManager "
        "selection from the running UI bridge, "
        "then reads a bounded native-resolution region from a selected/source/output "
        "plate image by virtual/source path. Omit resolution_index for safe automatic "
        "selection or pass 0 for exact full-resolution pixels. If no "
        "image_path is supplied, it deterministically samples the first image "
        "reported by openhcs_inspect_plate_path."
    )
    service = "selected_plate"
    data_exposure = (
        "ui_selected_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "bounded_image_pixels",
    )
    input_contract = SelectedPlateImageSampleRequest
    output_contract = SelectedPlateImageSampleResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.selected_plate_service,
        method=lambda service, request, connection: service.sample_image(
            request,
            connection,
        ),
    )


class UiStreamSelectedPlateFilesToViewerCapability(
    MainThreadProgressCapability, UiSelectedPlateReadCapability
):
    wire_name = ToolName("ui_stream_selected_plate_files_to_viewer")
    cli_command = "selected-plate-stream"
    title = "Stream selected plate files to viewer"
    description = (
        "Reads the current PlateManager selection from the running UI bridge, "
        "resolves selected/source/output image or ROI records through the same "
        "inventory API as openhcs_ui_query_selected_plate_files, then streams "
        "them to a managed viewer."
    )
    service = "selected_plate"
    data_exposure = (
        "ui_selected_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "result_artifact_names",
        "viewer_connection",
    )
    runtime_requirements = (
        "running_openhcs_ui_bridge",
        "napari_or_fiji_viewer_runtime",
    )
    required_extras = ("viz",)
    input_contract = SelectedPlateFileStreamRequest
    output_contract = SelectedPlateFileStreamResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.selected_plate_service,
        method=lambda service, request, connection: service.stream_files(
            request,
            connection,
        ),
    )


class UiSelectedPlateWorkflowCapability(
    UiWorkflowMutationCapabilityMixin, UiSelectedPlateCapability
):
    wire_name = ToolName("ui_selected_plate_workflow")
    cli_command = "selected-workflow"
    title = "Selected plate workflow"
    description = (
        "Dispatches init, compile, or run for the current PlateManager "
        "selection through the UI bridge, preserving user-visible plate rows, "
        "ObjectState snapshots, selected state, and output-plate auto-add."
    )
    operation = UiBridgeSelectedPlateWorkflowOperation
    exposition = UiSelectedPlateCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.EXECUTION,
        role=CapabilityRole.PRIMARY,
    )


class UiSessionEventsCapability(ProgressAcknowledgedCapability, UiBridgeCapability):
    wire_name = ToolName("ui_session_events")
    title = "Running UI session events"
    description = (
        "Returns the running UI session's events published after after_sequence, "
        "waiting up to timeout_seconds for the first one. UI actions return the "
        "event_sequence they started at; pass it here instead of polling state "
        "surfaces. Keep timeout_seconds below the connection timeout."
    )
    operation = UiBridgeSessionEventsOperation
    exposition = UiBridgeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
        role=CapabilityRole.PRIMARY,
    )
