"""OpenHCS's agent context: the services its capabilities run against."""

from __future__ import annotations

from functools import cached_property

from arraypipe.agent.context import AgentContext
from arraypipe.agent.path_policy import AgentPathPolicy
from arraypipe.agent.services.function_catalog_service_base import (
    FunctionCatalogServiceABC,
)
from arraypipe.application import Application

import openhcs.agent.services.llm_context_service  # noqa: F401  (registers OpenHCS authoring context sections)
import openhcs.agent.ui_bridge_application  # noqa: F401  (declares the OpenHCS bridge application)
from openhcs.agent.services.function_catalog_service import FunctionCatalogService
from openhcs.agent.services.plate_inspection_service import PlateInspectionService
from openhcs.agent.services.plate_streaming_service import PlateStreamingService
from openhcs.agent.services.selected_plate_service import SelectedPlateService
from openhcs.agent.services.synthetic_plate_service import (
    SyntheticPlateGenerationService,
)
from openhcs.application.zmq_config import OpenHCSZMQConfig
from openhcs.pyqt_gui.config import load_cached_ui_execution_endpoint_sync


class OpenHCSAgentContext(AgentContext):
    """OpenHCS's microscopy agent services on top of ArrayPipe's AgentContext."""

    @classmethod
    def coerce_optional(cls, value: object) -> OpenHCSAgentContext | None:
        return value if isinstance(value, cls) else None

    def execution_endpoint(self) -> OpenHCSZMQConfig:
        """The running GUI's execution endpoint, as its UI config last published it."""
        return load_cached_ui_execution_endpoint_sync()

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
    def selected_plate_service(self) -> SelectedPlateService:
        return SelectedPlateService(
            self.ui_bridge_service,
            self.plate_inspection_service,
            self.plate_streaming_service,
        )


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
