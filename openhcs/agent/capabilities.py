"""Capability registry for OpenHCS agent integrations."""

from __future__ import annotations

from openhcs.agent.capability_transport import tool_name, resource_name

from collections.abc import Callable
from dataclasses import dataclass
from inspect import getdoc
from typing import ClassVar



from openhcs.agent import (
    ui_bridge_capabilities as ui_bridge_capabilities,
    viewer_capabilities as viewer_capabilities,
)
from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    AgentCapabilityInvocation,
    AgentCapabilityRegistry,
    AgentCapabilitySearchRequest,
    AgentCapabilitySearchResult,
    AgentCapabilitySurfaceSelection,
    AgentDataclassInputMixin,
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
    CapabilityMcpBinder,
    CapabilityTransport,
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
    MainThreadProgressCapability,
    ProgressAcknowledgedCapability,
    agent_capability_declarations,
)
from openhcs.agent.capability_exposition import (
    AgentCapabilityExposition,
    AgentCapabilityGroup,
    CapabilityKind,
    CapabilityRole,
    CapabilityTargetContext,
    CapabilityVisibility,
    CapabilityWorkflowGroup,
    CapabilityWorkflowStage,
)
from openhcs.agent.capability_transport import (
    SYMBOL_ID_INPUT,
    TOPIC_ID_INPUT,
    AgentConfigPatchInputMixin,
    AgentScalarInputContract,
    _keyword_parameter,
    _load_capability_extensions,
)
from openhcs.agent.dto.architecture import (
    ArchitectureTopic,
    ArchitectureTopicPage,
    InternalApiSymbol,
)
from openhcs.agent.dto.authoring import (
    AuthoringContext,
    AuthoringContextRequest,
)
from openhcs.agent.dto.common import SCHEMA_VERSION, RenderedSource
from openhcs.agent.dto.config import (
    ConfigPatch,
    ConfigRef,
    ConfigSchema,
    ConfigSchemaRequest,
    ConfigSourceRenderRequest,
    ConfigValidationResult,
)
from openhcs.agent.dto.custom_function_registration_dto import (
    CustomFunctionRegistrationHandle,
    CustomFunctionRegistrationObservation,
    CustomFunctionRegistrationRequest,
    CustomFunctionRegistrationResult,
)
from openhcs.agent.dto.execution import (
    RuntimeDebugArtifactExportRequest,
    RuntimeDebugArtifactExportResult,
    RuntimeDebugCommandRequest,
    RuntimeDebugCommandResult,
    RuntimeDebugInspectionRequest,
    RuntimeDebugInspectionResult,
    RuntimeServerExecutionStatusRequest,
    RuntimeServerInfoRequest,
    RuntimeBootstrapStartRequest,
)
from openhcs.agent.dto.execution_artifact_plan_dto import (
    ArtifactPlanInspection,
    PipelineSourceArtifactPlanInspectionRequest,
    SourceWorkspaceSummary,
)
from openhcs.agent.dto.plate_synthetic_dto import (
    SyntheticPlateGenerationRequest,
    SyntheticPlateGenerationResult,
)
from openhcs.agent.dto.runtime_bootstrap_dto import (
    RuntimeBootstrapCloseRequest,
    RuntimeBootstrapCloseResult,
    RuntimeBootstrapObserveRequest,
    RuntimeBootstrapState,
    RuntimeServerInfo,
    RuntimeServerScanRequest,
    RuntimeServerScanResult,
)
from openhcs.agent.dto.runtime_execution_status_dto import RuntimeExecutionStatus
from openhcs.agent.dto.session import (
    DatasetListState,
    DatasetRequest,
    PipelineStepsState,
    SessionEventBatch,
    SessionEventSummary,
    SessionEventsRequest,
)
from openhcs.agent.ui_connection import AgentConnectionRequestServiceInvocation
from openhcs.authoring.session.operations import HeadlessOperation, SessionOperation
from openhcs.authoring.session.views import DatasetListView, PipelineStepsView
from openhcs.agent.dto.functions import (
    FunctionCatalogPage,
    FunctionCatalogPreparationHandle,
    FunctionCatalogPreparationState,
    FunctionDetail,
    FunctionDetailRequest,
    FunctionSearchRequest,
)
from openhcs.agent.dto.knowledge import (
    KnowledgeBaseCatalog,
    KnowledgeBaseDocument,
    KnowledgeBaseDocumentRequest,
    KnowledgeBaseSearchRequest,
    KnowledgeBaseSearchResult,
)
from openhcs.agent.dto.mcp import McpServerHealthResult
from openhcs.agent.dto.pipeline import (
    CreatePipelineRequest,
    FunctionStepAddRequest,
    PipelineRef,
    PipelineSourceRenderRequest,
    PipelineSpec,
    PipelineValidationRequest,
    PipelineValidationResult,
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
from openhcs.agent.dto.viewer import ViewerEndpointDiscoveryResult
from python_introspect import to_jsonable



class NonExpertCapabilitySurfaceMixin(LocalCapabilitySurfaceProfile):
    """Exclude declarations intentionally marked expert-only or fallback."""

    def includes(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        return (
            capability.exposition.visibility is not CapabilityVisibility.EXPERT
            and capability.exposition.role not in (CapabilityRole.EXPERT, CapabilityRole.FALLBACK)
            and super().includes(capability)
        )


class WorkflowGroupCapabilitySurfaceMixin(NonExpertCapabilitySurfaceMixin):
    """Restrict a surface to authoritative workflow-group declarations."""

    workflow_groups: ClassVar[frozenset[CapabilityWorkflowGroup]]

    def includes(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        return capability.exposition.workflow_group in self.workflow_groups and super().includes(
            capability
        )


class SelfContainedCapabilitySurfaceMixin:
    """Exclude capabilities requiring a separately running external runtime."""

    def includes(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        return not capability.runtime_requirements and super().includes(capability)


class DesktopLocalCapabilitySurfaceProfile(WorkflowGroupCapabilitySurfaceMixin):
    name: ClassVar[str] = "desktop"
    title = "Desktop user surface"
    distribution_base_extras = ("gui", "mcp")
    workflow_groups = frozenset(
        (
            CapabilityWorkflowGroup.DISCOVERY,
            CapabilityWorkflowGroup.KNOWLEDGE,
            CapabilityWorkflowGroup.FUNCTION_AUTHORING,
            CapabilityWorkflowGroup.PIPELINE_AUTHORING,
            CapabilityWorkflowGroup.PLATE_DATA,
            CapabilityWorkflowGroup.UI_SELECTED_PLATE,
            CapabilityWorkflowGroup.HEADLESS_EXECUTION,
            CapabilityWorkflowGroup.UI_CONTROL,
            CapabilityWorkflowGroup.UI_STATE_EDITING,
            CapabilityWorkflowGroup.VIEWER_REVIEW,
        )
    )


class AuthoringLocalCapabilitySurfaceProfile(WorkflowGroupCapabilitySurfaceMixin):
    name: ClassVar[str] = "authoring"
    title = "Authoring surface"
    workflow_groups = frozenset(
        (
            CapabilityWorkflowGroup.DISCOVERY,
            CapabilityWorkflowGroup.KNOWLEDGE,
            CapabilityWorkflowGroup.FUNCTION_AUTHORING,
            CapabilityWorkflowGroup.PIPELINE_AUTHORING,
        )
    )


class CoreLocalCapabilitySurfaceProfile(
    SelfContainedCapabilitySurfaceMixin,
    WorkflowGroupCapabilitySurfaceMixin,
):
    name: ClassVar[str] = "core"
    title = "Core local workflow surface"
    workflow_groups = frozenset(
        (
            *AuthoringLocalCapabilitySurfaceProfile.workflow_groups,
            CapabilityWorkflowGroup.PLATE_DATA,
            CapabilityWorkflowGroup.HEADLESS_EXECUTION,
        )
    )


@dataclass(frozen=True, slots=True)
class AgentFunctionInvocation(AgentCapabilityInvocation):
    """Execute a context-free function."""

    function: Callable[..., object]

    def execute(self, context: object, *arguments: object) -> object:
        del context
        return self.function(*arguments)


class AgentServerHealthInvocation(AgentCapabilityInvocation):
    """Process health owned by the serving transport; answers while stale."""

    __slots__ = ()

    allow_stale_server = True

    def execute(self, context: CapabilityMcpBinder, *arguments: object) -> object:
        del arguments
        return context.server_health()

    def execution_context(self, binder: CapabilityMcpBinder) -> CapabilityMcpBinder:
        return binder


class AgentResourceInvocationMixin:
    """A no-argument read registered as an MCP resource instead of a tool."""

    __slots__ = ()

    kind: ClassVar[CapabilityKind] = CapabilityKind.RESOURCE


    def bind_mcp(
        self,
        declaration: type[AgentCapabilityDeclaration],
        binder: CapabilityMcpBinder,
    ) -> None:
        binder.register_resource(declaration, self)


class AgentResourceFunctionInvocation(
    AgentResourceInvocationMixin,
    AgentFunctionInvocation,
):
    __slots__ = ()


class AgentResourceServiceInvocation(
    AgentResourceInvocationMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


class AgentScalarInputMixin:
    """One string declared by the capability's ``AgentScalarInputContract``."""

    __slots__ = ()

    @staticmethod
    def scalar_contract(
        declaration: type[AgentCapabilityDeclaration],
    ) -> AgentScalarInputContract:
        contract = declaration.input_contract
        if not isinstance(contract, AgentScalarInputContract):
            raise TypeError(
                f"{declaration.__name__} requires AgentScalarInputContract, "
                f"got {contract!r}."
            )
        return contract

    def tool_parameters(self, declaration, binder):
        contract = self.scalar_contract(declaration)
        return (
            _keyword_parameter(
                contract.field_name,
                str,
                (
                    contract.for_contract_tool_parameters()
                ),
            ),
            *super().tool_parameters(declaration, binder),
        )

    def call_arguments(self, declaration, binder, arguments):
        return (
            arguments[self.scalar_contract(declaration).field_name],
            *super().call_arguments(declaration, binder, arguments),
        )

    def configure_cli(self, declaration, parser, cli):
        contract = self.scalar_contract(declaration)
        contract.for_contract_configure_cli(parser)
        super().configure_cli(declaration, parser, cli)

    def cli_tool_arguments(self, declaration, args, cli):
        field_name = self.scalar_contract(declaration).field_name
        return {
            field_name: vars(args)[field_name],
            **super().cli_tool_arguments(declaration, args, cli),
        }


class AgentScalarServiceInvocation(AgentScalarInputMixin, AgentServiceInvocation):
    __slots__ = ()


class AgentFromFieldsServiceInvocation(
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


class AgentDataclassRequestServiceInvocation(
    AgentDataclassInputMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


class AgentConfigPatchServiceInvocation(
    AgentConfigPatchInputMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


@dataclass(frozen=True, slots=True)
class AgentCapabilityRegistryRequestInvocation(
    AgentDataclassInputMixin,
    AgentCapabilityInvocation,
):
    """Typed query whose execution context is the surface-selected registry."""

    method: Callable[..., object]

    def execute(self, context: object, *arguments: object) -> object:
        return self.method(context, *arguments)

    def execution_context(self, binder: CapabilityMcpBinder) -> object:
        return binder.selected_registry


class HostedTransportCapabilityMixin:
    """Nominal opt-in for capabilities audited as safe on a hosted server."""

    transport_availability: ClassVar[tuple[CapabilityTransport, ...]] = (
        CapabilityTransport.LOCAL_STDIO,
        CapabilityTransport.HOSTED_STREAMABLE_HTTP,
    )


class DiscoveryCapability(AgentCapabilityDeclaration):
    """Capability exposed in the initial server/capability discovery lane."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.DISCOVERY,
        workflow_stage=CapabilityWorkflowStage.DISCOVERY,
        target_context=CapabilityTargetContext.SERVER,
        visibility=CapabilityVisibility.BEGINNER,
    )


class KnowledgeCapability(AgentCapabilityDeclaration):
    """Capability that exposes bounded documentation or authoring context."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.KNOWLEDGE,
        workflow_stage=CapabilityWorkflowStage.CONTEXT,
        target_context=CapabilityTargetContext.KNOWLEDGE_BASE,
        visibility=CapabilityVisibility.BEGINNER,
    )


class ArchitectureCapability(
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    """Capability that exposes source-backed OpenHCS architecture facts."""

    exposition = KnowledgeCapability.exposition.refine(
        target_context=CapabilityTargetContext.ARCHITECTURE_MODEL,
    )

    service = "architecture_projection"


class FunctionCatalogCapability(ProgressAcknowledgedCapability):
    """Capability that reads or extends the processing-function catalog."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.FUNCTION_AUTHORING,
        workflow_stage=CapabilityWorkflowStage.AUTHORING,
        target_context=CapabilityTargetContext.FUNCTION_REGISTRY,
        visibility=CapabilityVisibility.BEGINNER,
    )


class ConfigDraftCapability(AgentCapabilityDeclaration):
    """Capability that works with typed configuration draft state."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.PIPELINE_AUTHORING,
        workflow_stage=CapabilityWorkflowStage.AUTHORING,
        target_context=CapabilityTargetContext.CONFIG_DRAFT,
        visibility=CapabilityVisibility.STANDARD,
    )
    service = "config"


class PipelineDraftCapability(AgentCapabilityDeclaration):
    """Capability that works with pipeline draft or source planning state."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.PIPELINE_AUTHORING,
        workflow_stage=CapabilityWorkflowStage.AUTHORING,
        target_context=CapabilityTargetContext.PIPELINE_DRAFT,
        visibility=CapabilityVisibility.STANDARD,
    )


class PlatePathCapability(AgentCapabilityDeclaration):
    """Capability that works from an explicit local plate path."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.PLATE_DATA,
        workflow_stage=CapabilityWorkflowStage.DATA_PREPARATION,
        target_context=CapabilityTargetContext.PLATE_PATH,
        visibility=CapabilityVisibility.BEGINNER,
    )


class HeadlessExecutionCapability(AgentCapabilityDeclaration):
    """Capability that works with headless execution sessions or jobs."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.HEADLESS_EXECUTION,
        workflow_stage=CapabilityWorkflowStage.EXECUTION,
        target_context=CapabilityTargetContext.HEADLESS_SESSION,
        visibility=CapabilityVisibility.STANDARD,
    )


class RuntimeServerCapability(AgentCapabilityDeclaration):
    """Capability that targets a running OpenHCS runtime server."""

    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.RUNTIME_DIAGNOSTICS,
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        target_context=CapabilityTargetContext.RUNTIME_SERVER,
        visibility=CapabilityVisibility.EXPERT,
        role=CapabilityRole.DIAGNOSTIC,
    )


class CapabilityRegistryDiscoveryCapability(
    HostedTransportCapabilityMixin,
    DiscoveryCapability,
):
    """Shared base for discovery capabilities returning the capability registry."""

    service = "capability_registry"
    output_contract = AgentCapabilityRegistry

    @classmethod
    def project_mcp_transport_result(
        cls,
        result,
        selection: AgentCapabilitySurfaceSelection,
    ):
        del result
        return to_jsonable(
            get_capability_registry(selection.transport, selection.local_profile)
        )


class CapabilitiesResourceCapability(CapabilityRegistryDiscoveryCapability):
    name = resource_name("capabilities")
    title = "OpenHCS agent capability registry"
    description = (
        "Lists the resources, tools, side effects, and extras exposed by this server."
    )
    invocation = AgentResourceFunctionInvocation(
        function=lambda: get_capability_registry(),
    )


class SweepViewerEndpointsCapability(DiscoveryCapability):
    name = tool_name("sweep_viewer_endpoints")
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


class HealthCheckCapability(DiscoveryCapability):
    name = tool_name("health_check")
    cli_command = "health"
    title = "Health check"
    description = (
        "Reports OpenHCS MCP health, installed OpenHCS version, packaged-resource "
        "readiness, server process identity, source freshness, installation-generation "
        "freshness, and the client-owned reconnect contract for stale-process "
        "diagnostics."
    )
    service = "capability_registry"
    exposition = DiscoveryCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.DIAGNOSTIC,
        role=CapabilityRole.DIAGNOSTIC,
    )
    data_exposure = (
        "installed_application_version",
        "packaged_resource_readiness",
        "packaged_resource_paths",
        "mcp_process_identity",
        "mcp_source_freshness",
        "mcp_installation_generation",
    )
    output_contract = McpServerHealthResult
    invocation = AgentServerHealthInvocation()


class ListCapabilitiesCapability(CapabilityRegistryDiscoveryCapability):
    name = tool_name("list_capabilities")
    title = "List capabilities"
    description = "Returns the canonical agent capability registry."
    invocation = AgentFunctionInvocation(
        function=lambda: get_capability_registry(),
    )


class SearchCapabilitiesCapability(
    HostedTransportCapabilityMixin,
    DiscoveryCapability,
):
    name = tool_name("search_capabilities")
    title = "Search capabilities"
    description = (
        "Returns a bounded task-specific projection of the selected canonical "
        "capability registry. Filter by registry-owned workflow group, stage, target "
        "context, visibility, role, side effects, or free text before choosing tools."
    )
    service = "capability_registry"
    input_contract = AgentCapabilitySearchRequest
    output_contract = AgentCapabilitySearchResult
    invocation = AgentCapabilityRegistryRequestInvocation(
        method=AgentCapabilityRegistry.search,
    )


class SearchFunctionsCapability(
    HostedTransportCapabilityMixin,
    FunctionCatalogCapability,
):
    name = tool_name("search_functions")
    cli_command = "functions"
    title = "Search processing functions"
    description = (
        "Searches the OpenHCS function registry by name, module, library, tag, "
        "or doc text. The library selector accepts either the registry library "
        "or an exact declaration-owned backend tag."
    )
    service = "function_catalog"
    input_contract = FunctionSearchRequest
    output_contract = FunctionCatalogPage
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.function_catalog,
        method=lambda service, request: service.search(
            query=request.query,
            library=request.library,
            limit=request.limit,
            compact_signatures=request.compact_signatures,
        ),
    )


class DescribeFunctionCapability(
    HostedTransportCapabilityMixin,
    FunctionCatalogCapability,
):
    name = tool_name("describe_function")
    cli_command = "function"
    title = "Describe processing function"
    description = (
        "Returns signature, parameter, and bounded documentation details "
        "for one registry function."
    )
    service = "function_catalog"
    input_contract = FunctionDetailRequest
    output_contract = FunctionDetail
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.function_catalog,
        method=lambda service, request: service.get(
            request.function_id,
            max_doc_chars=request.max_doc_chars,
            compact_signature=request.compact_signature,
        ),
    )


class StartFunctionCatalogPreparationCapability(FunctionCatalogCapability):
    from openhcs.agent.dto.execution_connection import ExecutionConnectionSpec

    name = tool_name("start_function_catalog_preparation")
    cli_command = "start-function-catalog-preparation"
    title = "Start catalog preparation"
    description = "Starts/coalesces existing native catalog/kernel preparation at an explicit owned port. Returns promptly with the exact process-incarnation handle; no custom source is submitted. Observe status, then register only once ready."
    service = "endpoint_function_catalog"
    mutating = True
    side_effects = ("prepares_function_catalog", "writes_declared_kernel_caches")
    input_contract = ExecutionConnectionSpec
    output_contract = FunctionCatalogPreparationState
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.endpoint_function_catalog,
        method=lambda service, request: service.start_catalog_preparation(request),
    )


class GetFunctionCatalogPreparationStatusCapability(FunctionCatalogCapability):
    name = tool_name("get_function_catalog_preparation_status")
    cli_command = "get-function-catalog-preparation-status"
    title = "Observe catalog preparation"
    description = "Returns the existing preparation future's current state/progress promptly. Use the exact returned connection/process handle; stale owners reject without starting or replacing a runtime."
    service = "endpoint_function_catalog"
    input_contract = FunctionCatalogPreparationHandle
    output_contract = FunctionCatalogPreparationState
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.endpoint_function_catalog,
        method=lambda service, request: service.catalog_preparation_status(request),
    )


class CancelFunctionCatalogPreparationCapability(FunctionCatalogCapability):
    name = tool_name("cancel_function_catalog_preparation")
    cli_command = "cancel-function-catalog-preparation"
    title = "Cancel owned catalog preparation"
    description = "Signals cancellation of the same incarnation-bound preparation future without blocking for child cleanup. Observe status until terminal; it does not restart preparation or submit custom source."
    service = "endpoint_function_catalog"
    mutating = True
    side_effects = ("cancels_function_catalog_preparation",)
    input_contract = FunctionCatalogPreparationHandle
    output_contract = FunctionCatalogPreparationState
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.endpoint_function_catalog,
        method=lambda service, request: service.cancel_catalog_preparation(request),
    )


class RegisterCustomFunctionCapability(FunctionCatalogCapability):
    name = tool_name("register_custom_function")
    cli_command = "register-custom-function"
    title = "Register custom function"
    description = (
        "Validates, registers, and optionally persists custom function Python "
        "source through CustomFunctionManager, then returns registry function_id "
        "values for MCP pipeline authoring. Requires an explicit execution port; "
        "persist=true also requires the endpoint's exact storage_dir and function_name "
        "under AgentPathPolicy writable roots before dispatch. Start/observe the native "
        "catalog preparation handle first; not-ready registration rejects before source dispatch. A transport timeout "
        "is uncertain, not proof that no source or registry mutation occurred."
    )
    service = "function_catalog"
    exposition = FunctionCatalogCapability.exposition.refine(
        visibility=CapabilityVisibility.STANDARD,
    )
    mutating = True
    side_effects = ("writes_custom_function_file", "updates_function_registry")
    input_contract = CustomFunctionRegistrationRequest
    output_contract = CustomFunctionRegistrationResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.function_catalog,
        method=lambda service, request: service.register_custom_function(request),
    )


class ObserveCustomFunctionRegistrationCapability(FunctionCatalogCapability):
    name = tool_name("get_custom_function_registration_status")
    cli_command = "get-custom-function-registration-status"
    title = "Observe custom registration source"
    description = "Read exact publication/persistence proofs through the original native owners using observation_handle. Does not evaluate/load source or prepare a catalog. Missing evidence stays not_observed; it never authorizes registration replay or proves original mutation did not occur."
    service = "function_catalog"
    exposition = FunctionCatalogCapability.exposition.refine(
        visibility=CapabilityVisibility.STANDARD,
    )
    input_contract = CustomFunctionRegistrationHandle
    output_contract = CustomFunctionRegistrationObservation
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.function_catalog,
        method=lambda service, request: service.observe_custom_function_registration(request),
    )


class GetAuthoringContextCapability(KnowledgeCapability):
    name = tool_name("get_authoring_context")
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


class KnowledgeResourceCapability(
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    name = resource_name("knowledge")
    title = "OpenHCS agent knowledge base"
    description = "Lists source-backed OpenHCS documentation available to agents."
    service = "knowledge_base"
    data_exposure = ("local_documentation_paths",)
    output_contract = KnowledgeBaseCatalog
    invocation = AgentResourceServiceInvocation(
        service=lambda context: context.knowledge_base_service,
        method=lambda service: service.list_documents(),
    )


class ListKnowledgeDocumentsCapability(
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    name = tool_name("list_knowledge_documents")
    cli_command = "knowledge"
    title = "List knowledge documents"
    description = "Lists source-backed OpenHCS documentation available through the MCP knowledge base."
    service = "knowledge_base"
    data_exposure = ("local_documentation_paths",)
    output_contract = KnowledgeBaseCatalog
    invocation = AgentServiceInvocation(
        service=lambda context: context.knowledge_base_service,
        method=lambda service: service.list_documents(),
    )


class GetKnowledgeDocumentCapability(
    MainThreadProgressCapability,
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    name = tool_name("get_knowledge_document")
    cli_command = "knowledge-document"
    title = "Get knowledge document"
    description = (
        "Returns one bounded allowlisted OpenHCS documentation document or section."
    )
    service = "knowledge_base"
    data_exposure = ("local_documentation_paths", "documentation_content")
    input_contract = KnowledgeBaseDocumentRequest
    output_contract = KnowledgeBaseDocument
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.knowledge_base_service,
        method=lambda service, request: service.get_document(request),
    )


class SearchKnowledgeCapability(
    HostedTransportCapabilityMixin,
    KnowledgeCapability,
):
    name = tool_name("search_knowledge")
    cli_command = "knowledge-search"
    title = "Search knowledge base"
    description = "Searches the allowlisted OpenHCS documentation knowledge base."
    service = "knowledge_base"
    data_exposure = ("local_documentation_paths", "documentation_content_snippets")
    input_contract = KnowledgeBaseSearchRequest
    output_contract = KnowledgeBaseSearchResult
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.knowledge_base_service,
        method=lambda service, request: service.search(request),
    )


class GenerateSyntheticPlateCapability(
    ProgressAcknowledgedCapability, PlatePathCapability
):
    name = tool_name("generate_synthetic_plate")
    cli_command = "generate-synthetic-plate"
    cli_aliases = ("synthetic-plate",)
    title = "Generate synthetic plate"
    description = (
        "Generates a bounded synthetic microscopy plate using the same "
        "SyntheticMicroscopyGenerator surfaced by the UI generator window. "
        "Use it to create small multi-channel, overlapping-site fixtures "
        "before inspecting them with openhcs_inspect_plate_path."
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
    name = tool_name("inspect_plate_path")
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
    name = tool_name("query_plate_files")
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
    name = tool_name("sample_plate_image")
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
    name = tool_name("stream_plate_files_to_viewer")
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
    name = resource_name("architecture/topics")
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
    name = tool_name("list_architecture_topics")
    cli_command = "architecture"
    title = "List architecture topics"
    description = "Lists architecture topics available to agents."
    output_contract = ArchitectureTopicPage
    invocation = AgentServiceInvocation(
        service=lambda context: context.architecture_service,
        method=lambda service: service.list_topics(),
    )


class ExplainArchitectureCapability(ArchitectureCapability):
    name = tool_name("explain_architecture")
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
    name = tool_name("describe_internal_symbol")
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


class DescribeConfigSchemaCapability(
    HostedTransportCapabilityMixin,
    ConfigDraftCapability,
):
    name = tool_name("describe_config_schema")
    cli_command = "config-schema"
    title = "Describe configuration schema"
    description = (
        "Reflects GlobalPipelineConfig, PipelineConfig, the FunctionStep config "
        "override surface, or read-only UIConfig without materializing lazy values. "
        "With no path_prefix it returns the top-level owner-derived map; pass a "
        "returned nested_schema_path to retrieve that subtree. Field path is for "
        "schema navigation; authoring_value_path gives the exact nested JSON "
        "object/list route accepted by the owning mutation boundary. Use "
        "config_type='step' for exact "
        "FunctionStepAddRequest.step_config_overrides structure. UIConfig fields "
        "are authored through the live UI ObjectState, not ConfigPatch."
    )
    input_contract = ConfigSchemaRequest
    output_contract = ConfigSchema
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.config_service,
        method=lambda service, request: service.describe_schema_request(request),
    )


class CreateConfigCapability(ConfigDraftCapability):
    name = tool_name("create_config")
    title = "Create configuration"
    description = "Creates a draft config reference from a typed config patch."
    mutating = True
    side_effects = ("creates_in_memory_config_ref",)
    input_contract = ConfigPatch
    output_contract = ConfigRef
    invocation = AgentConfigPatchServiceInvocation(
        service=lambda context: context.config_service,
        method=lambda service, request: service.create(
            request.config_type,
            request,
        ),
    )


class ValidateConfigPatchCapability(ConfigDraftCapability):
    name = tool_name("validate_config_patch")
    title = "Validate configuration patch"
    description = (
        "Validates that a config patch can instantiate the target OpenHCS config class."
    )
    exposition = ConfigDraftCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.VALIDATION,
    )
    input_contract = ConfigPatch
    output_contract = ConfigValidationResult
    invocation = AgentConfigPatchServiceInvocation(
        service=lambda context: context.config_service,
        method=lambda service, request: service.validate_patch(
            request.config_type,
            request,
        ),
    )


class RenderConfigSourceCapability(ConfigDraftCapability):
    name = tool_name("render_config_source")
    title = "Render configuration source"
    description = "Renders a draft config reference as Python source using OpenHCS pycodify formatters."
    input_contract = ConfigSourceRenderRequest
    output_contract = RenderedSource
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.config_service,
        method=lambda service, request: service.render_source(
            request.config_id,
            clean=request.clean,
        ),
    )


class CreatePipelineCapability(PipelineDraftCapability):
    name = tool_name("create_pipeline")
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
    name = tool_name("add_function_step")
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
    name = tool_name("validate_pipeline")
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
    name = tool_name("render_pipeline_source")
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
    name = tool_name("inspect_pipeline_source_artifact_plan")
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


class StartOwnedRuntimeCapability(RuntimeServerCapability):
    name = tool_name("start_owned_runtime")
    cli_command = "runtime-start-owned"
    title = "Start owned execution runtime"
    description = "Explicitly spawn once at an empty local execution pair after native write admission. Returns the exact child handle promptly, without catalogue warming or adopting/replacing any endpoint. Never replay an uncertain startup."
    service = "runtime_server"
    mutating = True
    side_effects = ("spawns_owned_execution_runtime", "writes_native_startup_artifacts")
    exposition = RuntimeServerCapability.exposition.refine(
        workflow_group=CapabilityWorkflowGroup.FUNCTION_AUTHORING,
        visibility=CapabilityVisibility.STANDARD,
        role=CapabilityRole.PRIMARY,
        workflow_stage=CapabilityWorkflowStage.CONTROL,
    )
    input_contract = RuntimeBootstrapStartRequest
    output_contract = RuntimeBootstrapState
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.start_from_request(request),
    )


class ObserveOwnedRuntimeCapability(RuntimeServerCapability):
    name = tool_name("observe_owned_runtime")
    title = "Observe owned runtime startup"
    description = "Read startup activity and readiness of the exact spawned child handle. No spawn, replacement, catalogue warming, or mutation. Preserve pending/uncertain handles."
    service = "runtime_server"
    input_contract = RuntimeBootstrapObserveRequest
    output_contract = RuntimeBootstrapState
    exposition = StartOwnedRuntimeCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS
    )
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.observe_bootstrap(request),
    )


class CloseOwnedRuntimeCapability(RuntimeServerCapability):
    name = tool_name("close_owned_runtime")
    title = "Close exact owned execution runtime"
    description = "Close only the retained bootstrap child proven by both native endpoint reservations. FORCE sends at most one shutdown request and closes through the exact process owner within the existing budget; listener disappearance is not process exit. GRACEFUL clears workers but keeps the server. Retain unresolved handles and observe without replay."
    service = "runtime_server"
    mutating = True
    side_effects = ("requests_owned_runtime_shutdown", "terminates_exact_owned_process")
    exposition = StartOwnedRuntimeCapability.exposition
    input_contract = RuntimeBootstrapCloseRequest
    output_contract = RuntimeBootstrapCloseResult
    invocation = AgentDataclassRequestServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.close_bootstrap(request),
    )


class ScanRuntimeServersCapability(RuntimeServerCapability):
    name = tool_name("scan_runtime_servers")
    cli_command = "runtime-scan"
    title = "Scan runtime servers"
    description = "Scans candidate ports for running OpenHCS ZMQ execution servers."
    service = "runtime_server"
    input_contract = RuntimeServerScanRequest
    output_contract = RuntimeServerScanResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.scan_from_request(request),
    )


class GetRuntimeServerInfoCapability(RuntimeServerCapability):
    name = tool_name("get_runtime_server_info")
    cli_command = "runtime-info"
    title = "Get runtime server info"
    description = "Returns a read-only server snapshot from a running OpenHCS ZMQ execution server."
    service = "runtime_server"
    input_contract = RuntimeServerInfoRequest
    output_contract = RuntimeServerInfo
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.server_info_from_request(request),
    )


class GetRuntimeServerExecutionStatusCapability(RuntimeServerCapability):
    name = tool_name("get_runtime_server_execution_status")
    cli_command = "runtime-status"
    title = "Get runtime execution status"
    description = "Returns a bounded execution-status projection from a running OpenHCS runtime server."
    service = "runtime_server"
    input_contract = RuntimeServerExecutionStatusRequest
    output_contract = RuntimeExecutionStatus
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.execution_status_from_request(request),
    )


_PAUSED_DEBUG_RUNTIME_REQUIREMENTS = (
    "running_openhcs_execution_server",
    "paused_debug_session",
)


class InspectDebugRuntimeValuesCapability(RuntimeServerCapability):
    name = tool_name("inspect_debug_runtime_values")
    cli_command = "runtime-debug-values"
    title = "Inspect paused runtime values"
    description = (
        "Returns the renderer-independent artifact keys, storage locations, and "
        "value types visible in one paused OpenHCS debug worker."
    )
    service = "runtime_server"
    runtime_requirements = _PAUSED_DEBUG_RUNTIME_REQUIREMENTS
    data_exposure = (
        "runtime_artifact_keys",
        "runtime_artifact_storage_locations",
        "runtime_value_types",
    )
    input_contract = RuntimeDebugInspectionRequest
    output_contract = RuntimeDebugInspectionResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.runtime_debug_inspection_from_request(
            request
        ),
    )


class ServiceMutatingMixin:
    """Shared service, mutating, runtime_requirements declarations."""

    service = "runtime_server"
    mutating = True
    runtime_requirements = _PAUSED_DEBUG_RUNTIME_REQUIREMENTS


class SendDebugCommandCapability(ServiceMutatingMixin, RuntimeServerCapability):
    name = tool_name("send_debug_command")
    cli_command = "runtime-debug-command"
    title = "Send debug worker command"
    description = (
        "Sends one DebugWorkerCommandRequest command type (toggle, step, run, "
        "run_to_pause, restart, choose_source_group, random_source_group, stop) "
        "to a paused OpenHCS debug worker and returns the resulting worker "
        "status. Fails closed against the DebugCommandType authority."
    )
    side_effects = ("mutates_debug_worker_state",)
    data_exposure = ("runtime_debug_worker_status",)
    input_contract = RuntimeDebugCommandRequest
    output_contract = RuntimeDebugCommandResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.debug_command_from_request(request),
    )


class ExportDebugArtifactCapability(ServiceMutatingMixin, RuntimeServerCapability):
    name = tool_name("export_debug_artifact")
    cli_command = "runtime-debug-export"
    title = "Export debug artifact"
    description = (
        "Requests server-side export/materialization of one artifact ref "
        "reported by runtime-debug-values into a writable agent root, and "
        "returns the exported reference. The export root is validated against "
        "the agent path-policy writable roots before the request is issued."
    )
    side_effects = ("writes_debug_artifact_export",)
    data_exposure = ("runtime_artifact_export",)
    input_contract = RuntimeDebugArtifactExportRequest
    output_contract = RuntimeDebugArtifactExportResult
    invocation = AgentFromFieldsServiceInvocation(
        service=lambda context: context.runtime_server_service,
        method=lambda service, request: service.debug_artifact_export_from_request(
            request
        ),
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


class SessionCapability(AgentCapabilityDeclaration):
    """Capability served by the agent context's OpenHCS session."""

    service: ClassVar[str] = "session"
    exposition = AgentCapabilityExposition(
        workflow_group=CapabilityWorkflowGroup.HEADLESS_EXECUTION,
        workflow_stage=CapabilityWorkflowStage.EXECUTION,
        target_context=CapabilityTargetContext.HEADLESS_SESSION,
        visibility=CapabilityVisibility.STANDARD,
    )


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
            "name": f"openhcs_{operation.operation_id}",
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


class StatusSessionCapability(SessionCapability):
    """Session capability reporting read-only workflow status."""

    exposition = SessionCapability.exposition.refine(
        workflow_stage=CapabilityWorkflowStage.STATUS,
    )


class SessionDatasetsCapability(StatusSessionCapability):
    name = tool_name("session_datasets")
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
    name = tool_name("session_pipeline")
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
    name = tool_name("session_events")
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


def _capability_groups(
    capabilities: tuple[type[AgentCapabilityDeclaration], ...],
) -> tuple[AgentCapabilityGroup, ...]:
    groups: list[AgentCapabilityGroup] = []
    for workflow_group in CapabilityWorkflowGroup:
        grouped_capabilities = tuple(
            capability
            for capability in capabilities
            if capability.exposition.workflow_group is workflow_group
        )
        if not grouped_capabilities:
            continue
        groups.append(
            AgentCapabilityGroup(
                workflow_group=workflow_group,
                capability_names=tuple(
                    capability.name for capability in grouped_capabilities
                ),
                tool_count=sum(
                    1
                    for capability in grouped_capabilities
                    if capability.kind is CapabilityKind.TOOL
                ),
                resource_count=sum(
                    1
                    for capability in grouped_capabilities
                    if capability.kind is CapabilityKind.RESOURCE
                ),
            )
        )
    return tuple(groups)


def get_capability_registry(
    capability_transport: CapabilityTransport | None = None,
    capability_surface_profile: LocalCapabilitySurfaceProfile | None = None,
) -> AgentCapabilityRegistry:
    """Return the canonical registry projected through transport and visibility."""
    capabilities = agent_capability_declarations()
    selection = AgentCapabilitySurfaceSelection(
        transport=capability_transport,
        local_profile=(
            FullLocalCapabilitySurfaceProfile()
            if capability_surface_profile is None
            else capability_surface_profile
        ),
    )
    selected_capabilities = tuple(
        capability for capability in capabilities if selection.includes(capability)
    )
    return AgentCapabilityRegistry(
        schema_version=SCHEMA_VERSION,
        capabilities=selected_capabilities,
        groups=_capability_groups(selected_capabilities),
        surface_profile=selection.local_profile.name,
    )


def get_agent_capability(name: str) -> type[AgentCapabilityDeclaration]:
    """Return the declaration that owns one final MCP/resource ABI name."""
    _load_capability_extensions()
    try:
        return AgentCapabilityDeclaration.__registry__[name]
    except KeyError as exc:
        raise KeyError(f"Unknown OpenHCS agent capability: {name}") from exc
