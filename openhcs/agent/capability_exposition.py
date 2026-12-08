"""Agent capability exposition, workflow taxonomy, and summary records."""

from __future__ import annotations

import dataclasses
from collections.abc import Mapping
from dataclasses import dataclass, fields as dataclass_fields
from enum import Enum

from openhcs.core.util.jsonable import Jsonable


class CapabilityKind(Enum):
    RESOURCE = "resource"
    TOOL = "tool"
    PROMPT = "prompt"


class CapabilityWorkflowGroup(Enum):
    """Agent-facing workflow group for capability exposition."""

    DISCOVERY = "discovery"
    KNOWLEDGE = "knowledge"
    FUNCTION_AUTHORING = "function_authoring"
    PIPELINE_AUTHORING = "pipeline_authoring"
    PLATE_DATA = "plate_data"
    UI_SELECTED_PLATE = "ui_selected_plate"
    HEADLESS_EXECUTION = "headless_execution"
    RUNTIME_DIAGNOSTICS = "runtime_diagnostics"
    UI_CONTROL = "ui_control"
    UI_STATE_EDITING = "ui_state_editing"
    VIEWER_REVIEW = "viewer_review"
    BENCHMARKING = "benchmarking"

    @property
    def title(self) -> str:
        return _enum_member_title(self)


class CapabilityWorkflowStage(Enum):
    """Workflow stage occupied by one agent capability."""

    DISCOVERY = "discovery"
    CONTEXT = "context"
    AUTHORING = "authoring"
    DATA_PREPARATION = "data_preparation"
    VALIDATION = "validation"
    EXECUTION = "execution"
    STATUS = "status"
    INSPECTION = "inspection"
    CONTROL = "control"
    STATE_EDITING = "state_editing"
    DIAGNOSTIC = "diagnostic"


class CapabilityTargetContext(Enum):
    """Runtime or data authority targeted by an agent capability."""

    SERVER = "server"
    KNOWLEDGE_BASE = "knowledge_base"
    ARCHITECTURE_MODEL = "architecture_model"
    FUNCTION_REGISTRY = "function_registry"
    CONFIG_DRAFT = "config_draft"
    PIPELINE_DRAFT = "pipeline_draft"
    PLATE_PATH = "plate_path"
    UI_SELECTED_PLATE = "ui_selected_plate"
    HEADLESS_SESSION = "headless_session"
    RUNTIME_SERVER = "runtime_server"
    UI_BRIDGE = "ui_bridge"
    UI_WINDOW = "ui_window"
    UI_OBJECT_STATE = "ui_object_state"
    UI_CODE_DOCUMENT = "ui_code_document"
    VIEWER_WINDOW = "viewer_window"
    BENCHMARK_RUN = "benchmark_run"


class CapabilityVisibility(Enum):
    """Default audience visibility for grouped capability projections."""

    BEGINNER = "beginner"
    STANDARD = "standard"
    EXPERT = "expert"


class CapabilityRole(Enum):
    """Capability role inside an agent-facing workflow group."""

    PRIMARY = "primary"
    MODE_VARIANT = "mode_variant"
    FALLBACK = "fallback"
    DIAGNOSTIC = "diagnostic"
    EXPERT = "expert"


@dataclass(frozen=True, kw_only=True)
class WorkflowGroupWorkflowStageMixin:
    """Shared workflow_group, workflow_stage, target_context declarations."""

    __slots__ = ()

    workflow_group: CapabilityWorkflowGroup
    workflow_stage: CapabilityWorkflowStage
    target_context: CapabilityTargetContext
    visibility: CapabilityVisibility


@dataclass(frozen=True, slots=True, kw_only=True)
class AgentCapabilityExposition(WorkflowGroupWorkflowStageMixin):
    """Complete nominal exposition contract for one agent capability."""

    role: CapabilityRole = CapabilityRole.PRIMARY

    def as_jsonable(self) -> Mapping[str, str]:
        """Project every declared exposition facet through its enum owner."""

        return {
            declared_field.name: getattr(self, declared_field.name).value
            for declared_field in dataclass_fields(self)
        }

    def refine(
        self,
        *,
        workflow_group: CapabilityWorkflowGroup | None = None,
        workflow_stage: CapabilityWorkflowStage | None = None,
        target_context: CapabilityTargetContext | None = None,
        visibility: CapabilityVisibility | None = None,
        role: CapabilityRole | None = None,
    ) -> AgentCapabilityExposition:
        """Return a typed refinement owned by an inherited capability family."""
        return AgentCapabilityExposition(
            workflow_group=(
                self.workflow_group if workflow_group is None else workflow_group
            ),
            workflow_stage=(
                self.workflow_stage if workflow_stage is None else workflow_stage
            ),
            target_context=(
                self.target_context if target_context is None else target_context
            ),
            visibility=self.visibility if visibility is None else visibility,
            role=self.role if role is None else role,
        )


def _enum_member_title(value: Enum) -> str:
    return " ".join(
        token if token.isupper() and len(token) <= 3 else token.lower().title()
        for token in value.name.split("_")
    )


@dataclass(frozen=True, slots=True, kw_only=True)
class AgentCapabilitySummary(WorkflowGroupWorkflowStageMixin):
    """Compact task-routing projection constructed by the declaration."""

    name: str
    kind: CapabilityKind
    title: str
    description: str
    role: CapabilityRole
    read_only: bool
    side_effects: tuple[str, ...]
    requires_network: bool
    required_extras: tuple[str, ...]
    runtime_requirements: tuple[str, ...]
    data_exposure: tuple[str, ...]
    security_requirements: tuple[str, ...]
    input_type: str | None
    output_type: str | None


@dataclass(frozen=True, slots=True)
class AgentCapabilityGroup(Jsonable):
    workflow_group: CapabilityWorkflowGroup
    capability_names: tuple[str, ...]
    tool_count: int
    resource_count: int

    @property
    def title(self) -> str:
        return self.workflow_group.title

    def to_jsonable(self) -> dict[str, object]:
        return {
            **{
                field.name: getattr(
                    self,
                    field.name,
                )
                for field in dataclasses.fields(
                    AgentCapabilityGroup
                )
            },
            "workflow_group": self.workflow_group.value,
            "title": self.title,
            "capability_names": list(self.capability_names),
        }
