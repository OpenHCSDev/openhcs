"""OpenHCS's agent context: the services its capabilities run against."""

from __future__ import annotations

from functools import cached_property

from arraypipe.agent.context import AgentContext
from arraypipe.agent.path_policy import AgentPathPolicy
from arraypipe.agent.services.config_service import ConfigService
from arraypipe.agent.services.endpoint_function_catalog_service import ZMQFunctionCatalogService
from arraypipe.agent.services.endpoint_function_catalog_state import EndpointFunctionCatalogServiceABC
from arraypipe.agent.services.function_catalog_service_base import FunctionCatalogServiceABC
from arraypipe.agent.services.knowledge_base_service import KnowledgeBaseService
from arraypipe.agent.services.runtime_server_service import RuntimeServerService
from arraypipe.application import Application

from openhcs.agent.services.architecture_projection_service import (
    ArchitectureProjectionService,
)
from openhcs.agent.services.artifact_plan_inspection_service import (
    ArtifactPlanInspectionService,
)
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.agent.services.llm_context_service import AgentAuthoringContextService
from openhcs.agent.services.object_state_field_help_service import (
    ObjectStateFieldHelpService,
)
from openhcs.agent.services.pipeline_authoring_service import (
    PipelineAuthoringService,
)
from openhcs.agent.services.plate_inspection_service import PlateInspectionService
from openhcs.agent.services.plate_streaming_service import PlateStreamingService
from openhcs.agent.services.selected_plate_service import SelectedPlateService
from openhcs.agent.services.synthetic_plate_service import (
    SyntheticPlateGenerationService,
)
from openhcs.agent.services.ui_bridge_service import OpenHCSUiBridgeService
from openhcs.agent.services.viewer_endpoint_discovery import (
    ViewerEndpointDiscoveryService,
)
from openhcs.agent.services.viewer_window_service import ViewerWindowService
from openhcs.pyqt_gui.config import load_cached_ui_execution_endpoint_sync

from formbridge.bridge.service import UiBridgeService


class OpenHCSAgentContext(AgentContext):
    """OpenHCS's agent services: plates, viewers, the running GUI and its catalog."""

    @classmethod
    def coerce_optional(cls, value: object) -> OpenHCSAgentContext | None:
        return value if isinstance(value, cls) else None

    @cached_property
    def viewer_endpoint_discovery_service(self) -> ViewerEndpointDiscoveryService:
        return ViewerEndpointDiscoveryService()

    @cached_property
    def endpoint_function_catalog(self) -> EndpointFunctionCatalogServiceABC:
        """Compose one typed endpoint authority for local catalog/control tools."""
        endpoint = load_cached_ui_execution_endpoint_sync()
        return ZMQFunctionCatalogService(lambda: endpoint, path_policy=self.path_policy)

    @cached_property
    def function_catalog(self) -> FunctionCatalogServiceABC:
        return self.endpoint_function_catalog

    @cached_property
    def config_service(self) -> ConfigService:
        return ConfigService()

    @cached_property
    def architecture_service(self) -> ArchitectureProjectionService:
        return ArchitectureProjectionService()

    @cached_property
    def pipeline_service(self) -> PipelineAuthoringService:
        return PipelineAuthoringService(self.function_catalog, self.config_service)

    @cached_property
    def authoring_context_service(self) -> AgentAuthoringContextService:
        return AgentAuthoringContextService(self.function_catalog, self.config_service)

    @cached_property
    def knowledge_base_service(self) -> KnowledgeBaseService:
        return KnowledgeBaseService()

    @cached_property
    def plate_inspection_service(self) -> PlateInspectionService:
        return PlateInspectionService(self.path_policy)

    @cached_property
    def plate_streaming_service(self) -> PlateStreamingService:
        return PlateStreamingService(self.plate_inspection_service, self.ui_bridge_service)

    @cached_property
    def synthetic_plate_service(self) -> SyntheticPlateGenerationService:
        return SyntheticPlateGenerationService(self.path_policy, self.plate_inspection_service)

    @cached_property
    def artifact_plan_service(self) -> ArtifactPlanInspectionService:
        return ArtifactPlanInspectionService(
            path_policy=self.path_policy,
            config_service=self.config_service,
        )

    @cached_property
    def runtime_server_service(self) -> RuntimeServerService:
        return RuntimeServerService(path_policy=self.path_policy)

    @cached_property
    def ui_bridge_service(self) -> UiBridgeService:
        return OpenHCSUiBridgeService(path_policy=self.path_policy)

    @cached_property
    def selected_plate_service(self) -> SelectedPlateService:
        return SelectedPlateService(
            self.ui_bridge_service,
            self.plate_inspection_service,
            self.plate_streaming_service,
        )

    @cached_property
    def object_state_field_help_service(self) -> ObjectStateFieldHelpService:
        return ObjectStateFieldHelpService(self.ui_bridge_service, self.function_catalog)

    @cached_property
    def viewer_window_service(self) -> ViewerWindowService:
        return ViewerWindowService(path_policy=self.path_policy)


class HostedOpenHCSAgentContext(OpenHCSAgentContext):
    """The hosted server's context: a self-contained in-process catalog, no GUI endpoint."""

    @cached_property
    def function_catalog(self) -> FunctionCatalogServiceABC:
        return FunctionCatalogService()


def create_agent_context() -> OpenHCSAgentContext:
    return OpenHCSAgentContext(
        path_policy=AgentPathPolicy.from_environment(),
        session_transport_config=load_cached_ui_execution_endpoint_sync(),
    )


def create_hosted_agent_context() -> OpenHCSAgentContext:
    """Create the self-contained catalog authority used by hosted MCP."""
    return HostedOpenHCSAgentContext(
        path_policy=AgentPathPolicy.from_environment(),
        session_transport_config=Application.active().zmq_config,
    )
