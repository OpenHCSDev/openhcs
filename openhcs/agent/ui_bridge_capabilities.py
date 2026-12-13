"""UI bridge capability declarations for the OpenHCS agent surface."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from arraypipe.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    AgentCapabilityInvocation,
    AgentDataclassInputMixin,
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
    MainThreadProgressCapability,
    ProgressAcknowledgedCapability,
)
from arraypipe.agent.capability_exposition import (
    AgentCapabilityExposition,
    CapabilityRole,
    CapabilityTargetContext,
    CapabilityVisibility,
    CapabilityWorkflowGroup,
    CapabilityWorkflowStage,
)
from arraypipe.agent.capability_transport import (
    AgentCompactActionsProjectionMixin,
    ToolName,
)
from formbridge.bridge.dto import (
    UiBridgeCatalog,
    UiObjectStateFieldHelpQuery,
    UiObjectStateFieldHelpResult,
)
from formbridge.bridge.service import (
    UiBridgeApplyDocumentOperation,
    UiBridgeCloseWindowOperation,
    UiBridgeFocusWindowOperation,
    UiBridgeGetDocumentOperation,
    UiBridgeGetObjectStateFieldsOperation,
    UiBridgeGetOperationStatusOperation,
    UiBridgeGetStateSurfaceOperation,
    UiBridgeInvokeActionOperation,
    UiBridgeInvokeWidgetActionOperation,
    UiBridgeListActionsOperation,
    UiBridgeListBranchesOperation,
    UiBridgeListDocumentsOperation,
    UiBridgeListObjectStateScopesOperation,
    UiBridgeListSnapshotsOperation,
    UiBridgeListStateSurfacesOperation,
    UiBridgeListWindowsOperation,
    UiBridgeMutateObjectStateFieldOperation,
    UiBridgeNavigateWindowOperation,
    UiBridgeOperation,
    UiBridgeRequestlessOperation,
    UiBridgeRestoreSnapshotOperation,
    UiBridgeSnapshotWindowOperation,
    UiBridgeStatusOperation,
    UiBridgeSwitchBranchOperation,
    UiBridgeTimeTravelHeadOperation,
    UiBridgeValidateDocumentOperation,
    UiBridgeWaitForOperationReceiptOperation,
    UiBridgeWidgetTreeOperation,
)
from formbridge.contracts import AgentDataclassCliRequest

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
from openhcs.agent.services.ui_bridge_service import (
    UiBridgeSelectedPlateWorkflowOperation,
    UiBridgeSessionEventsOperation,
)
from arraypipe.agent.ui_connection import (
    AgentConnectionRequestServiceInvocation,
    AgentUiConnectionMixin,
)


@dataclass(frozen=True, slots=True)
class UiBridgeOperationExecution(AgentCapabilityInvocation):
    """Run one UI-bridge operation through the context's bridge service."""

    operation: type[UiBridgeOperation]

    def execute(self, context: object, *arguments: object) -> object:
        *request, connection = arguments
        return context.ui_bridge_service.invoke(
            self.operation, *request, connection=connection
        )


@dataclass(frozen=True, slots=True)
class UiBridgeOperationInvocation(AgentUiConnectionMixin, UiBridgeOperationExecution):
    """An operation that takes no request."""


@dataclass(frozen=True, slots=True)
class UiBridgeRequestOperationInvocation(
    AgentUiConnectionMixin, AgentFromFieldsInputMixin, UiBridgeOperationExecution
):
    """An operation on the request built from its ``from_fields`` parameters."""


@dataclass(frozen=True, slots=True)
class UiBridgeDataclassRequestOperationInvocation(
    AgentUiConnectionMixin, AgentDataclassInputMixin, UiBridgeOperationExecution
):
    """An operation on the dataclass request whose fields are its parameters."""


@dataclass(frozen=True, slots=True)
class UiBridgeWidgetTreeInvocation(
    AgentUiConnectionMixin,
    AgentCompactActionsProjectionMixin,
    AgentFromFieldsInputMixin,
    UiBridgeOperationExecution,
):
    """Widget-tree operation whose result is compacted for MCP."""


class UiBridgeCapability(AgentCapabilityDeclaration):
    """Capability that targets the running PyQt UI bridge.

    A subclass naming an ``operation`` takes its input, output, invocation and
    requirements from that operation.
    """

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.UI_CONTROL,
        workflow_stage=CapabilityWorkflowStage.CONTROL,
        target_context=CapabilityTargetContext.UI_BRIDGE,
        visibility=CapabilityVisibility.STANDARD,
    )
    operation: ClassVar[type[UiBridgeOperation]]
    invocation_type: ClassVar[type[UiBridgeOperationExecution] | None] = None

    def __init_subclass__(cls, **kwargs) -> None:
        super().__init_subclass__(**kwargs)
        operation = cls.__dict__.get("operation")
        if operation is None:
            return
        cls.service = "ui_bridge"
        cls.output_contract = operation.result_type
        if issubclass(operation, UiBridgeRequestlessOperation):
            cls.input_contract = None
            cls.invocation = UiBridgeOperationInvocation(operation)
        else:
            cls.input_contract = operation.request_type
            cls.invocation = (
                cls.invocation_type
                or (
                    UiBridgeDataclassRequestOperationInvocation
                    if issubclass(operation.request_type, AgentDataclassCliRequest)
                    else UiBridgeRequestOperationInvocation
                )
            )(operation)
        if "runtime_requirements" not in cls.__dict__:
            cls.runtime_requirements = ("running_openhcs_ui_bridge",)
        if "security_requirements" not in cls.__dict__:
            cls.security_requirements = (
                ("ui_bridge_auth_token",) if operation.requires_auth else ()
            )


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


class UiWorkflowMutationCapabilityMixin:
    """Shared mutation metadata for capabilities that may trigger UI workflows."""

    mutating = True
    side_effects = ("may_mutate_running_ui_state", "may_start_ui_workflow")


class UiWindowCapability(UiBridgeCapability):
    """Capability that targets a visible or focusable PyQt UI window."""

    exposition = UiBridgeCapability.exposition.refine(
        target_context=CapabilityTargetContext.UI_WINDOW,
    )


class UiSemanticActionCapability(UiBridgeCapability):
    """Capability that invokes declared semantic UI actions."""

    exposition = UiBridgeCapability.exposition


class UiWidgetFallbackCapability(UiWindowCapability):
    """Capability that uses generic widget projection as a fallback control."""

    exposition = UiWindowCapability.exposition.refine(
        visibility=CapabilityVisibility.EXPERT,
        role=CapabilityRole.FALLBACK,
    )


class UiCodeDocumentCapability(UiBridgeCapability):
    """Capability that targets UI-owned pycodified code documents."""

    exposition = UiBridgeCapability.exposition.refine(
        workflow_group=CapabilityWorkflowGroup.UI_STATE_EDITING,
        workflow_stage=CapabilityWorkflowStage.STATE_EDITING,
        target_context=CapabilityTargetContext.UI_CODE_DOCUMENT,
    )


class UiObjectStateCapability(UiBridgeCapability):
    """Capability that targets typed ObjectState scopes and fields."""

    exposition = UiBridgeCapability.exposition.refine(
        workflow_group=CapabilityWorkflowGroup.UI_STATE_EDITING,
        workflow_stage=CapabilityWorkflowStage.STATE_EDITING,
        target_context=CapabilityTargetContext.UI_OBJECT_STATE,
        visibility=CapabilityVisibility.EXPERT,
    )


class UiSnapshotCapability(UiObjectStateCapability):
    """Capability that targets ObjectState snapshot or branch time travel."""

    exposition = UiObjectStateCapability.exposition.refine(
        visibility=CapabilityVisibility.STANDARD,
        role=CapabilityRole.PRIMARY,
    )


class UiMutatingSnapshotCapability(UiSnapshotCapability):
    """Snapshot or branch capability that mutates and time-travels UI state."""

    mutating = True
    side_effects = ("mutates_running_ui_state", "time_travels_ui_state")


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


class UiStreamSelectedPlateFilesToViewerCapability(MainThreadProgressCapability, UiSelectedPlateReadCapability):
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


class UiListBridgesCapability(UiBridgeCapability):
    wire_name = ToolName("ui_list_bridges")
    title = "List UI bridges"
    description = (
        "Lists local OpenHCS PyQt UI bridge descriptor summaries visible to this user."
    )
    service = "ui_bridge"
    exposition = UiBridgeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        role=CapabilityRole.DIAGNOSTIC,
    )
    data_exposure = ("local_ui_bridge_descriptor_paths",)
    output_contract = UiBridgeCatalog
    invocation = AgentServiceInvocation(
        service=lambda context: context.ui_bridge_service,
        method=lambda service: service.list_bridges(),
    )


class UiBridgeStatusCapability(UiBridgeCapability):
    wire_name = ToolName("ui_bridge_status")
    cli_command = "ui-status"
    title = "Get UI bridge status"
    description = "Reports whether a local running OpenHCS PyQt UI bridge is reachable."
    operation = UiBridgeStatusOperation
    exposition = UiBridgeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        role=CapabilityRole.DIAGNOSTIC,
    )


class UiListCodeDocumentsCapability(UiCodeDocumentCapability):
    wire_name = ToolName("ui_list_code_documents")
    cli_command = "code-documents"
    title = "List UI code documents"
    description = (
        "Lists UI code documents with identity.document_id values for follow-up calls."
    )
    operation = UiBridgeListDocumentsOperation


class UiListStateSurfacesCapability(UiSelectedPlateCapability):
    wire_name = ToolName("ui_list_state_surfaces")
    cli_command = "state-surfaces"
    title = "List UI state surfaces"
    description = (
        "Lists pollable domain state surfaces, including workflow status and live "
        "measurement results, with identity.surface_id values for follow-up reads."
    )
    operation = UiBridgeListStateSurfacesOperation
    exposition = UiSelectedPlateCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
        role=CapabilityRole.PRIMARY,
    )


class UiGetStateSurfaceCapability(UiSelectedPlateCapability):
    wire_name = ToolName("ui_get_state_surface")
    cli_command = "state-surface"
    title = "Get UI state surface"
    description = (
        "Reads or polls one typed UI domain state surface such as plate-manager "
        "status rows or bounded live measurement tables."
    )
    operation = UiBridgeGetStateSurfaceOperation
    exposition = UiSelectedPlateCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
        role=CapabilityRole.PRIMARY,
    )
    data_exposure = ("local_paths",)


class UiListActionsCapability(UiSemanticActionCapability):
    wire_name = ToolName("ui_list_actions")
    cli_command = "actions"
    title = "List UI actions"
    description = "Lists invokable UI actions with identity.widget_id/action_id values."
    operation = UiBridgeListActionsOperation


class UiInvokeActionCapability(UiWorkflowMutationCapabilityMixin, UiSemanticActionCapability):
    wire_name = ToolName("ui_invoke_action")
    cli_command = "invoke-action"
    title = "Invoke UI action"
    description = (
        "Dispatches one running-UI action using the selection_revision_token from "
        f"{UiListActionsCapability.name}; follow the work it starts with "
        "openhcs_ui_session_events from the returned event_sequence."
    )
    operation = UiBridgeInvokeActionOperation


class UiSelectedPlateWorkflowCapability(UiWorkflowMutationCapabilityMixin, UiSelectedPlateCapability):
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


class UiListWindowsCapability(UiWindowCapability):
    wire_name = ToolName("ui_list_windows")
    cli_command = "windows"
    title = "List UI windows"
    description = "Lists visible/focusable UI windows with identity.window_id values."
    operation = UiBridgeListWindowsOperation


class UiFocusWindowCapability(UiWindowCapability):
    wire_name = ToolName("ui_focus_window")
    title = "Focus UI window"
    description = "Focuses one running UI window by stable window id or open ObjectState scope id."
    operation = UiBridgeFocusWindowOperation
    mutating = True
    side_effects = ("changes_running_ui_focus",)


class UiNavigateWindowCapability(UiWindowCapability):
    wire_name = ToolName("ui_navigate_window")
    title = "Navigate UI window"
    description = (
        "Opens or focuses a UI window, reveals a field, or selects an item in an "
        "embedded manager. For list selection, use the manager's window_id and "
        "the item_id from its current state surface. Using an ObjectState scope "
        "as window_id opens that scope's editor; it does not select a manager row."
    )
    operation = UiBridgeNavigateWindowOperation
    mutating = True
    side_effects = (
        "changes_running_ui_focus",
        "may_open_running_ui_window",
        "may_mutate_running_ui_state",
    )


class UiCloseWindowCapability(UiWindowCapability):
    wire_name = ToolName("ui_close_window")
    title = "Close UI window"
    description = (
        "Requests a normal close for one visible UI bridge window by stable window id."
    )
    operation = UiBridgeCloseWindowOperation
    mutating = True
    side_effects = ("closes_running_ui_window",)


class UiSnapshotWindowCapability(UiWindowCapability):
    wire_name = ToolName("ui_snapshot_window")
    cli_command = "window-snapshot"
    title = "Snapshot UI window"
    description = (
        "Captures a running Qt window to PNG. Immediate capture returns the image; "
        "renderer observations arm an operation_id before a normal UI mutation. "
        "Use operation wait/status to obtain its completed result_payload. "
        "flash_maximum_alpha captures an actual maximum-alpha painted frame; "
        "no_flash requires an inactive baseline and observes target-window starts "
        "and paint frames across the bounded interval."
    )
    operation = UiBridgeSnapshotWindowOperation
    mutating = True
    side_effects = ("writes_agent_output_file",)
    data_exposure = ("ui_screenshot", "local_output_path")
    security_requirements = ("ui_bridge_auth_token", "agent_path_policy")


class UiGetWidgetTreeCapability(UiWidgetFallbackCapability):
    wire_name = ToolName("ui_get_widget_tree")
    cli_command = "widget-tree"
    title = "Get UI widget tree"
    description = (
        "Returns a generic window-manager widget projection for one running "
        "UI window, including visible text, enabled state, clickable "
        "geometry, and action kinds for blind interaction."
    )
    operation = UiBridgeWidgetTreeOperation
    invocation_type = UiBridgeWidgetTreeInvocation
    data_exposure = (
        "ui_widget_tree",
        "ui_clickable_geometry",
        "ui_visible_text",
        "ui_widget_enabled_state",
        "ui_action_kinds",
        "object_state_resolved_value_previews",
    )


class UiInvokeWidgetActionCapability(UiWidgetFallbackCapability):
    wire_name = ToolName("ui_invoke_widget_action")
    cli_command = "invoke-widget-action"
    title = "Invoke UI widget action"
    description = (
        "Invokes one generic projected Qt widget action by window id, "
        "widget-tree path id, and action kind."
    )
    operation = UiBridgeInvokeWidgetActionOperation
    mutating = True
    side_effects = ("mutates_running_ui",)


class UiListObjectStateScopesCapability(UiObjectStateCapability):
    wire_name = ToolName("ui_list_object_state_scopes")
    cli_command = "object-state-scopes"
    title = "List ObjectState scopes"
    description = (
        "Lists ObjectState scopes visible to the running OpenHCS UI bridge. "
        "Set scope_visibility.include_system_scopes=true to include global "
        "configuration and root system scopes."
    )
    operation = UiBridgeListObjectStateScopesOperation
    data_exposure = (
        "object_state_scope_ids",
        "object_type_names",
        "object_state_field_markers",
        "object_state_resolved_value_previews",
    )


class UiGetObjectStateFieldsCapability(UiObjectStateCapability):
    wire_name = ToolName("ui_get_object_state_fields")
    cli_command = "object-state-fields"
    title = "Get ObjectState fields"
    description = (
        "Returns compact ObjectState field rows with raw/resolved previews, "
        "dirty/default markers, inheritance flags, and provenance."
    )
    operation = UiBridgeGetObjectStateFieldsOperation
    data_exposure = (
        "object_state_scope_ids",
        "object_state_field_markers",
        "object_state_resolved_value_previews",
        "object_state_field_provenance",
    )


class UiDescribeObjectStateFieldCapability(UiObjectStateCapability):
    wire_name = ToolName("ui_describe_object_state_field")
    cli_command = "object-state-field-help"
    cli_aliases = ("object-state-help", "field-help")
    title = "Describe ObjectState field"
    description = (
        "Returns Python-introspected docs for one ObjectState field using "
        "its dotted field_path; object_state_scope_id is optional only "
        "when the field path uniquely identifies one live ObjectState field."
    )
    service = "ui_bridge"
    runtime_requirements = ("running_openhcs_ui_bridge",)
    data_exposure = (
        "object_state_scope_ids",
        "object_state_field_paths",
        "docstrings",
        "parameter_descriptions",
        "object_state_resolved_value_previews",
    )
    security_requirements = ("ui_bridge_auth_token",)
    input_contract = UiObjectStateFieldHelpQuery
    output_contract = UiObjectStateFieldHelpResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.object_state_field_help_service,
        method=lambda service, request, connection: service.describe_query(
            request,
            connection,
        ),
    )


class UiMutateObjectStateFieldCapability(UiObjectStateCapability):
    wire_name = ToolName("ui_mutate_object_state_field")
    cli_command = "object-state-set"
    cli_aliases = ("object-state-edit", "object-state-mutate")
    title = "Mutate ObjectState field"
    description = (
        "Applies an unsaved ObjectState field update or reset through the "
        "running UI. Save/commit remains explicit through managed-window "
        "save actions so agents can observe dirty/default feedback first."
    )
    operation = UiBridgeMutateObjectStateFieldOperation
    mutating = True
    side_effects = ("mutates_object_state", "records_object_state_snapshot")
    data_exposure = (
        "object_state_scope_ids",
        "object_state_field_paths",
        "object_state_field_markers",
        "object_state_raw_value_previews",
        "object_state_resolved_value_previews",
    )


class UiGetCodeDocumentCapability(UiCodeDocumentCapability):
    wire_name = ToolName("ui_get_code_document")
    cli_command = "code-document"
    cli_aliases = ("get-code-document",)
    title = "Get UI code document"
    description = (
        "Reads a bounded UI-owned code document. clean=True returns sparse "
        "clean source; clean=False returns the full resolved pycodified "
        "object including defaults and inherited values."
    )
    operation = UiBridgeGetDocumentOperation
    data_exposure = ("local_paths_in_source",)


class UiValidateCodeDocumentCapability(UiCodeDocumentCapability):
    wire_name = ToolName("ui_validate_code_document")
    cli_command = "validate-code-document"
    title = "Validate UI code document"
    description = "Validates an edited UI code document through the bridge source policy without mutating UI state."
    operation = UiBridgeValidateDocumentOperation
    data_exposure = ("local_paths_in_source",)


class UiApplyCodeDocumentCapability(UiCodeDocumentCapability):
    wire_name = ToolName("ui_apply_code_document")
    cli_command = "apply-code-document"
    title = "Apply UI code document"
    description = (
        "Applies an edited UI code document through the running PyQt workflow "
        "with revision protection, returning the resulting ObjectState snapshot, "
        "undo snapshot, and revision tokens."
    )
    operation = UiBridgeApplyDocumentOperation
    mutating = True
    side_effects = ("mutates_running_ui_state",)
    data_exposure = (
        "local_paths_in_source",
        "ui_revision_tokens",
        "object_state_snapshot_refs",
        "object_state_undo_targets",
    )


class UiListSnapshotsCapability(UiSnapshotCapability):
    wire_name = ToolName("ui_list_snapshots")
    title = "List UI snapshots"
    description = "Lists ObjectState snapshots visible to the running UI bridge."
    operation = UiBridgeListSnapshotsOperation


class UiRestoreSnapshotCapability(UiMutatingSnapshotCapability):
    wire_name = ToolName("ui_restore_snapshot")
    title = "Restore UI snapshot"
    description = (
        "Performs snapshot restoration by returning the running UI to a selected "
        "ObjectState snapshot through the bridge."
    )
    operation = UiBridgeRestoreSnapshotOperation


class UiTimeTravelHeadCapability(UiMutatingSnapshotCapability):
    wire_name = ToolName("ui_time_travel_head")
    title = "Return UI to current head"
    description = "Returns the running UI from ObjectState time travel to the current branch head."
    operation = UiBridgeTimeTravelHeadOperation


class UiListBranchesCapability(UiSnapshotCapability):
    wire_name = ToolName("ui_list_branches")
    title = "List UI snapshot branches"
    description = "Lists ObjectState branches visible to the running UI bridge."
    operation = UiBridgeListBranchesOperation


class UiSwitchBranchCapability(UiMutatingSnapshotCapability):
    wire_name = ToolName("ui_switch_branch")
    title = "Switch UI snapshot branch"
    description = (
        "Switches the running UI to another ObjectState branch through the bridge."
    )
    operation = UiBridgeSwitchBranchOperation


class UiGetOperationStatusCapability(UiBridgeCapability):
    wire_name = ToolName("ui_get_operation_status")
    title = "Get UI bridge operation status"
    description = "Returns status for an active or recent running-UI bridge operation."
    operation = UiBridgeGetOperationStatusOperation
    exposition = UiBridgeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
        role=CapabilityRole.DIAGNOSTIC,
    )


class UiWaitForOperationReceiptCapability(UiBridgeCapability):
    wire_name = ToolName("ui_wait_for_operation_receipt")
    title = "Wait for UI bridge mutation receipt"
    description = (
        "Waits once for a running-UI bridge mutation receipt to reach completed, "
        "failed, or another exact terminal bridge status, preserving outcome, "
        "timestamps, errors, and warnings. This confirms bridge dispatch processing "
        "only; it does not wait for a compile, run, viewer, or other domain workflow "
        "to finish. Read that workflow's authoritative state surface separately."
    )
    operation = UiBridgeWaitForOperationReceiptOperation
    exposition = UiBridgeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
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
