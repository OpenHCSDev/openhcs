"""Capability registry for OpenHCS agent integrations."""

from __future__ import annotations

from dataclasses import dataclass
from inspect import getdoc

from arraypipe.agent.capabilities import (
    AgentDataclassRequestServiceInvocation,
    AgentFromFieldsServiceInvocation,
    AgentResourceServiceInvocation,
    AgentScalarServiceInvocation,
    DiscoveryCapability,
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
    PipelineDraftCapability,
    SessionCapability,
    StatusSessionCapability,
)
from arraypipe.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    AgentCapabilityInvocation,
    AgentDataclassInputMixin,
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
    SYMBOL_ID_INPUT,
    TOPIC_ID_INPUT,
    ResourceName,
    ToolName,
    tool_name,
)
from arraypipe.agent.dto.authoring import (
    AuthoringContext,
    AuthoringContextRequest,
)
from arraypipe.agent.dto.common import RenderedSource
from arraypipe.agent.dto.pipeline import (
    CreatePipelineRequest,
    FunctionStepAddRequest,
    PipelineRef,
    PipelineSourceRenderRequest,
    PipelineSpec,
    PipelineValidationRequest,
    PipelineValidationResult,
)

from openhcs.agent import (
    ui_bridge_capabilities as ui_bridge_capabilities,
)
from openhcs.agent import (
    viewer_capabilities as viewer_capabilities,
)
from arraypipe.agent.dto.architecture import (
    ArchitectureTopic,
    ArchitectureTopicPage,
    InternalApiSymbol,
)
from arraypipe.agent.dto.execution_artifact_plan_dto import (
    ArtifactPlanInspection,
    PipelineSourceArtifactPlanInspectionRequest,
    SourceWorkspaceSummary,
)
from openhcs.agent.dto.plate import (
    PlateFileQueryRequest,
    PlateFileQueryResult,
    PlateFileStreamRequest,
    PlateFileStreamResult,
    PlateImageSampleRequest,
    PlateImageSampleResult,
    PlatePathInspectionRequest,
    PlatePathInspectionResult,
)
from openhcs.agent.dto.plate_synthetic_dto import (
    SyntheticPlateGenerationRequest,
    SyntheticPlateGenerationResult,
)
from arraypipe.agent.dto.session import (
    DatasetListState,
    DatasetRequest,
    PipelineStepsState,
    SessionEventBatch,
    SessionEventsRequest,
    SessionEventSummary,
)
from openhcs.agent.dto.viewer import ViewerEndpointDiscoveryResult
from arraypipe.agent.ui_connection import AgentConnectionRequestServiceInvocation
from arraypipe.authoring.session.operations import HeadlessOperation, SessionOperation
from arraypipe.authoring.session.views import DatasetListView, PipelineStepsView


class ArchitectureCapability(
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    """Capability that exposes source-backed OpenHCS architecture facts."""

    exposition = KnowledgeCapability.exposition.refine(
        target_context=CapabilityTargetContext.ARCHITECTURE_MODEL,
    )

    service = "architecture_projection"


class PlatePathCapability(AgentCapabilityDeclaration):
    """Capability that works from an explicit local plate path."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.PLATE_DATA,
        workflow_stage=CapabilityWorkflowStage.DATA_PREPARATION,
        target_context=CapabilityTargetContext.PLATE_PATH,
        visibility=CapabilityVisibility.BEGINNER,
    )


class SweepViewerEndpointsCapability(DiscoveryCapability):
    wire_name = ToolName("sweep_viewer_endpoints")
    cli_command = "viewer-endpoints"
    title = "Sweep viewer endpoints"
    description = (
        "Sweeps the local OpenHCS IPC directory for live viewer endpoints, "
        "probes each through the viewer-window state authority, and classifies "
        "every live viewer as owned or foreign relative to this process. "
        "Dead sockets are filtered by a bind probe; non-viewer endpoint pairs "
        "(execution, UI bridge) are excluded."
    )
    service = "viewer_endpoint_discovery"
    exposition = DiscoveryCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        role=CapabilityRole.DIAGNOSTIC,
    )
    data_exposure = ("viewer_endpoint_inventory",)
    output_contract = ViewerEndpointDiscoveryResult
    invocation = AgentServiceInvocation(
        service=lambda context: context.viewer_endpoint_discovery_service,
        method=lambda service: service.sweep(),
    )


class GetAuthoringContextCapability(KnowledgeCapability):
    wire_name = ToolName("get_authoring_context")
    cli_command = "authoring-context"
    title = "Get operating guide"
    description = (
        "Returns bounded operating guidance for choosing and completing OpenHCS workflows. "
        "Agents that do not already know OpenHCS should request kind='first_use' "
        "for a compact orientation and intent router before choosing tools, then "
        "request only the task-specific context it recommends. Reuse these operating "
        "guides when resuming work or moving to execution, diagnosis, or result review."
    )
    service = "llm_context"
    input_contract = AuthoringContextRequest
    output_contract = AuthoringContext
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.authoring_context_service,
        method=lambda service, request: service.get_bounded_authoring_context(request),
    )


class GenerateSyntheticPlateCapability(
    ProgressAcknowledgedCapability, PlatePathCapability
):
    wire_name = ToolName("generate_synthetic_plate")
    cli_command = "generate-synthetic-plate"
    cli_aliases = ("synthetic-plate",)
    title = "Generate synthetic plate"
    description = (
        "Generates a bounded synthetic microscopy plate using the same "
        "SyntheticMicroscopyGenerator surfaced by the UI generator window. "
        "Use it to create small multi-channel, overlapping-site fixtures "
        f"before inspecting them with {tool_name('inspect_plate_path')}."
    )
    service = "synthetic_plate_generation"
    mutating = True
    side_effects = ("writes_local_plate_files",)
    data_exposure = ("local_output_path", "generated_image_file_names")
    security_requirements = ("AgentPathPolicy writable root",)
    input_contract = SyntheticPlateGenerationRequest
    output_contract = SyntheticPlateGenerationResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.synthetic_plate_service,
        method=lambda service, request: service.generate(request),
    )


class InspectPlatePathCapability(ProgressAcknowledgedCapability, PlatePathCapability):
    wire_name = ToolName("inspect_plate_path")
    cli_command = "inspect-plate"
    title = "Inspect plate path"
    description = (
        "Diagnostic-only, read-only inspection of a local plate folder: microscope handler "
        "detection, microscope metadata, image-file samples, filename parse "
        "coverage, registry-derived format-specific candidate evidence, "
        "workspace-preparation advice, and structured workflow routing. "
        "It does not configure a running UI or make a handler override the setup "
        "route; use the PlateManager code document plus selected-plate init when "
        "the result must remain visible in the desktop. Optional Bio-Formats "
        "cold preparation can download verified Fiji artifacts into its declared "
        "bundle cache and start Java; progress keeps this operation observable "
        "without blocking unrelated MCP reads. Plate contents remain read-only."
    )
    service = "selected_plate"
    mutating = True
    side_effects = (
        "may_download_verified_fiji_runtime",
        "may_write_runtime_bundle_cache",
        "may_start_java_runtime",
    )
    data_exposure = (
        "local_plate_path",
        "microscope_metadata",
        "image_file_names",
        "result_artifact_names",
        "filename_parse_summaries",
    )
    security_requirements = ("AgentPathPolicy readable root",)
    input_contract = PlatePathInspectionRequest
    output_contract = PlatePathInspectionResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.plate_inspection_service,
        method=lambda service, request: service.inspect(request),
    )


class QueryPlateFilesCapability(MainThreadProgressCapability, PlatePathCapability):
    wire_name = ToolName("query_plate_files")
    cli_command = "query-plate-files"
    title = "Query plate files"
    description = (
        "Read-only query of image/result file records exposed "
        "by a local plate inventory. Returns virtual image names, source "
        "paths, result artifact paths, and metadata from the same inventory "
        "API used by the Image Browser. For retained outputs outside the standard "
        "plate layout, pass result_directory with kind='result'. This inspects "
        "persisted files and bounded native previews without microscope detection "
        "or inferred acquisition identity; it does not attest writer success."
    )
    service = "plate_inspection"
    data_exposure = (
        "local_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "result_artifact_names",
        "file_metadata",
    )
    security_requirements = ("AgentPathPolicy readable root",)
    input_contract = PlateFileQueryRequest
    output_contract = PlateFileQueryResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.plate_inspection_service,
        method=lambda service, request: service.query_files(request),
    )


class SamplePlateImageCapability(MainThreadProgressCapability, PlatePathCapability):
    wire_name = ToolName("sample_plate_image")
    cli_command = "sample-plate-image"
    title = "Sample plate image"
    description = (
        "Resolves a plate image by virtual/source path, full virtual path, "
        "or unique basename, then reads bounded pixels from a native-resolution "
        "region and returns its statistics scope, source/resolution shapes, selected "
        "resolution, and downsampling provenance. Omit resolution_index for safe "
        "automatic selection or pass 0 for exact full-resolution pixels."
    )
    service = "plate_inspection"
    data_exposure = (
        "local_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "bounded_image_pixels",
    )
    security_requirements = ("AgentPathPolicy readable root",)
    input_contract = PlateImageSampleRequest
    output_contract = PlateImageSampleResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.plate_inspection_service,
        method=lambda service, request: service.sample_image(request),
    )


class StreamPlateFilesToViewerCapability(MainThreadProgressCapability, PlatePathCapability):
    wire_name = ToolName("stream_plate_files_to_viewer")
    cli_command = "stream-plate-files"
    title = "Stream plate files to viewer"
    description = (
        "Resolves image or ROI result records by virtual path, source path, "
        "result path, basename, or bounded inventory query, then streams them "
        "to a managed viewer through the same core service used by the Image Browser."
        " Set result_directory to reopen retained native results independently of "
        "their output location; plate_path supplies the original source context. "
        "ROI reopening requires persisted source metadata, not filename guesses."
    )
    service = "plate_streaming"
    mutating = True
    side_effects = ("launches_or_updates_managed_viewer",)
    data_exposure = (
        "local_plate_path",
        "plate_virtual_image_path",
        "plate_source_image_path",
        "result_artifact_names",
        "viewer_connection",
    )
    runtime_requirements = ("napari_or_fiji_viewer_runtime",)
    required_extras = ("viz",)
    security_requirements = ("AgentPathPolicy readable root",)
    input_contract = PlateFileStreamRequest
    output_contract = PlateFileStreamResult
    invocation = AgentConnectionRequestServiceInvocation(
        service=lambda context: context.plate_streaming_service,
        method=lambda service, request, connection: service.stream_files(
            request, ui_bridge_connection=connection
        ),
    )


class ArchitectureTopicsResourceCapability(ArchitectureCapability):
    wire_name = ResourceName("architecture/topics")
    title = "Architecture topics"
    description = (
        "Lists read-only architecture topics backed by real OpenHCS internal symbols."
    )
    output_contract = ArchitectureTopicPage
    invocation = AgentResourceServiceInvocation(
        service=lambda context: context.architecture_service,
        method=lambda service: service.list_topics(),
    )


class ListArchitectureTopicsCapability(ArchitectureCapability):
    wire_name = ToolName("list_architecture_topics")
    cli_command = "architecture"
    title = "List architecture topics"
    description = "Lists architecture topics available to agents."
    output_contract = ArchitectureTopicPage
    invocation = AgentServiceInvocation(
        service=lambda context: context.architecture_service,
        method=lambda service: service.list_topics(),
    )


class ExplainArchitectureCapability(ArchitectureCapability):
    wire_name = ToolName("explain_architecture")
    cli_command = "architecture-topic"
    cli_aliases = ("explain-architecture",)
    title = "Explain architecture topic"
    description = "Explains one OpenHCS architecture topic using source-backed internal API symbols."
    input_contract = TOPIC_ID_INPUT
    output_contract = ArchitectureTopic
    invocation = AgentScalarServiceInvocation(
        service=lambda context: context.architecture_service,
        method=lambda service, value: service.explain_topic(value),
    )


class DescribeInternalSymbolCapability(ArchitectureCapability):
    wire_name = ToolName("describe_internal_symbol")
    cli_command = "internal-symbol"
    cli_aliases = ("architecture-symbol",)
    title = "Describe internal symbol"
    description = (
        "Returns read-only signature/doc/source-location facts for one symbol_id "
        "exposed by the curated architecture topics. Discover topic_ids with "
        f"{ListArchitectureTopicsCapability.name}, then inspect their symbol_ids "
        f"with {ExplainArchitectureCapability.name}; arbitrary Python import paths "
        "are not accepted."
    )
    input_contract = SYMBOL_ID_INPUT
    output_contract = InternalApiSymbol
    invocation = AgentScalarServiceInvocation(
        service=lambda context: context.architecture_service,
        method=lambda service, value: service.describe_internal_symbol(value),
    )


class CreatePipelineCapability(PipelineDraftCapability):
    wire_name = ToolName("create_pipeline")
    title = "Create draft pipeline"
    description = (
        "Creates an in-memory agent-authored OpenHCS pipeline document, using "
        "the referenced PipelineConfig or a new default PipelineConfig."
    )
    service = "pipeline_authoring"
    mutating = True
    side_effects = ("creates_in_memory_pipeline_ref",)
    output_contract = PipelineRef
    input_contract = CreatePipelineRequest
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.pipeline_service,
        method=lambda service, request: service.create_pipeline_from_request(request),
    )


class AddFunctionStepCapability(PipelineDraftCapability):
    wire_name = ToolName("add_function_step")
    title = "Add FunctionStep"
    description = (
        "Adds a FunctionStepSpec resolved through the OpenHCS function registry."
    )
    service = "pipeline_authoring"
    mutating = True
    side_effects = ("mutates_in_memory_pipeline_ref",)
    input_contract = FunctionStepAddRequest
    output_contract = PipelineSpec
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.pipeline_service,
        method=lambda service, request: service.add_function_step_from_request(request),
    )


class ValidatePipelineCapability(PipelineDraftCapability):
    wire_name = ToolName("validate_pipeline")
    title = "Validate draft pipeline"
    description = (
        "Validates function references and constructs the complete OpenHCS "
        "PipelineDocument owned by the draft."
    )
    service = "pipeline_authoring"
    exposition = PipelineDraftCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.VALIDATION,
    )
    input_contract = PipelineValidationRequest
    output_contract = PipelineValidationResult
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.pipeline_service,
        method=lambda service, request: service.validate(request.pipeline_id),
    )


class RenderPipelineSourceCapability(PipelineDraftCapability):
    wire_name = ToolName("render_pipeline_source")
    title = "Render pipeline source"
    description = (
        "Renders an authored PipelineDocument as Python source containing its "
        "PipelineConfig and FunctionStep declarations."
    )
    service = "pipeline_authoring"
    input_contract = PipelineSourceRenderRequest
    output_contract = RenderedSource
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.pipeline_service,
        method=lambda service, request: service.render_source(
            request.pipeline_id,
            clean=request.clean,
        ),
    )


class InspectPipelineSourceArtifactPlanCapability(
    MainThreadProgressCapability, PipelineDraftCapability
):
    wire_name = ToolName("inspect_pipeline_source_artifact_plan")
    cli_command = "artifact-plan"
    title = "Inspect source artifact plan"
    description = (
        "Compiles a complete pycodified PipelineDocument with an explicit progress queue "
        "and returns bounded axis, step, group-key, virtual source-workspace, "
        "path, main-flow checkpoint, viewer-streaming, and artifact-output plans."
        " Initialization may persist workspace metadata; the plate must be under "
        "an authorized write root. Use an explicitly staged writable plate when "
        "preserving read-only originals."
        f" Source workspace: {getdoc(SourceWorkspaceSummary)}"
    )
    service = "execution_session"
    mutating = True
    side_effects = ("may_persist_workspace_metadata",)
    exposition = PipelineDraftCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.VALIDATION,
    )
    input_contract = PipelineSourceArtifactPlanInspectionRequest
    output_contract = ArtifactPlanInspection
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.artifact_plan_service,
        method=lambda service, request: service.inspect(request),
    )


# ---------------------------------------------------------------------------
# Session operations: each headless session operation is one MCP tool
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SessionOperationInvocation(AgentDataclassInputMixin, AgentCapabilityInvocation):
    """Invoke one session operation on the context's session."""

    operation: type[SessionOperation]

    def execute(self, context: object, *arguments: object) -> object:
        (request,) = arguments
        return self.operation.invoke(context.session, request)


def _session_operation_capability(
    operation: type[SessionOperation],
) -> type[SessionCapability]:
    """The MCP tool derived from one headless session operation."""

    return type(
        f"{operation.__name__}Capability",
        (SessionCapability,),
        {
            "__module__": __name__,
            "__doc__": operation.__doc__,
            "wire_name": ToolName(operation.operation_id),
            "title": operation.tooltip,
            "description": operation.description,
            "mutating": bool(operation.side_effects),
            "side_effects": operation.side_effects,
            "input_contract": operation.request,
            "output_contract": operation.result,
            "invocation": SessionOperationInvocation(operation),
        },
    )


SESSION_OPERATION_CAPABILITIES = tuple(
    _session_operation_capability(operation)
    for operation in SessionOperation.all()
    if issubclass(operation, HeadlessOperation)
)


class SessionDatasetsCapability(StatusSessionCapability):
    wire_name = ToolName("session_datasets")
    title = "Session datasets"
    description = (
        "Returns the session's dataset rows (initialized, compiled, pending, "
        "running, terminal status, progress) and the operations available for "
        "the current selection."
    )
    output_contract = DatasetListState
    invocation = AgentServiceInvocation(
        service=lambda context: context.session,
        method=lambda session: DatasetListView.state_of(session),
    )


class SessionPipelineCapability(StatusSessionCapability):
    wire_name = ToolName("session_pipeline")
    title = "Session dataset pipeline"
    description = "Returns one dataset's pipeline steps as the session holds them."
    input_contract = DatasetRequest
    output_contract = PipelineStepsState
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.session,
        method=lambda session, request: PipelineStepsView.state_of(
            session, request.scope_id
        ),
    )


class SessionEventsCapability(ProgressAcknowledgedCapability, StatusSessionCapability):
    wire_name = ToolName("session_events")
    title = "Session events"
    description = (
        "Returns the session events published after after_sequence, waiting up "
        "to timeout_seconds for the first one. Operations return the sequence "
        "they started at; pass it here instead of polling dataset state."
    )
    input_contract = SessionEventsRequest
    output_contract = SessionEventBatch
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.session,
        method=lambda session, request: SessionEventBatch(
            events=tuple(
                SessionEventSummary(
                    sequence=record.sequence,
                    kind=record.event.kind,
                    scope_id=record.event.scope_id,
                    message=record.event.message,
                )
                for record in session.event_log.after(
                    request.after_sequence,
                    timeout_seconds=request.timeout_seconds,
                )
            ),
            last_sequence=session.event_log.last_sequence,
        ),
    )
