from __future__ import annotations

import dataclasses
from abc import ABC, abstractmethod
from argparse import ArgumentParser, Namespace
from collections.abc import Callable, Mapping
from dataclasses import dataclass, fields as dataclass_fields
from enum import Enum
from functools import cache
from importlib.metadata import distributions
from inspect import Parameter
from types import UnionType
from typing import TypeAlias, get_args, get_type_hints

from python_introspect import JsonValue, to_jsonable

from openhcs.agent.dto.config import ConfigPatch


class CapabilityCliProjection(ABC):
    """The dev-client argument primitives a capability invocation composes into its command."""

    @staticmethod
    @abstractmethod
    def configure_ui_connection(parser: ArgumentParser) -> None:
        ...

    @staticmethod
    @abstractmethod
    def ui_connection_arguments(args: Namespace) -> dict[str, JsonValue]:
        ...

    @staticmethod
    @abstractmethod
    def ui_timeout_seconds(args: Namespace, timeout_seconds: float) -> float:
        ...

    @staticmethod
    @abstractmethod
    def configure_viewer_connection(parser: ArgumentParser) -> None:
        ...

    @staticmethod
    @abstractmethod
    def viewer_connection_arguments(args: Namespace) -> dict[str, JsonValue]:
        ...

    @staticmethod
    @abstractmethod
    def configure_request(parser: ArgumentParser, request_type: type) -> None:
        ...

    @staticmethod
    @abstractmethod
    def request_tool_arguments(args: Namespace, request_type: type) -> dict[str, JsonValue]:
        ...


class CapabilityKind(Enum):
    RESOURCE = "resource"
    TOOL = "tool"
    PROMPT = "prompt"


class CapabilityTransportSemanticsABC(ABC):
    """Nominal owner of one MCP transport's server-facing semantics."""

    @abstractmethod
    def server_instructions(self) -> str:
        """Render instructions for the capability surface exposed here."""
        raise NotImplementedError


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


@dataclass(frozen=True, slots=True)
class AgentScalarInputContract:
    """Nominal contract for a scalar transport field without a request DTO."""

    field_name: str
    default_value: str | None = None

    @property
    def schema_name(self) -> str:
        return self.field_name

    def for_contract_configure_cli(self, parser) -> None:
        """Handle contract presence for AgentScalarInputMixin.configure_cli."""
        if self.default_value is None:
            parser.add_argument(self.field_name)
        else:
            parser.add_argument(self.field_name, nargs='?', default=self.default_value)

    def for_contract_tool_parameters(self):
        """Handle contract presence for AgentScalarInputMixin.tool_parameters."""
        return Parameter.empty if self.default_value is None else self.default_value


@dataclass(frozen=True, slots=True)
class AgentResultFamilyContract:
    """Actual producer alternatives and their existing external nominal identity.

    MCP's advertised owner is an external metadata fact, not the entire result
    family. Keep those questions distinct while deriving decode membership from
    the producer's declared union. No presentation roster owns that membership.
    """

    advertised_contract: type
    producer: Callable[..., object]

    @property
    def result_type(self) -> UnionType:
        return get_type_hints(self.producer, include_extras=True)["return"]

    @property
    def result_types(self) -> tuple[type, ...]:
        return get_args(self.result_type)

    @property
    def schema_name(self) -> str:
        return self.advertised_contract.__name__


AgentContract: TypeAlias = type | AgentScalarInputContract | AgentResultFamilyContract


def _enum_member_title(value: Enum) -> str:
    return " ".join(
        token if token.isupper() and len(token) <= 3 else token.lower().title()
        for token in value.name.split("_")
    )


class ContractPresence(ABC):
    """Presence family for contract in _contract_schema_name."""

    def for_contract_contract_schema_name(self) -> str | None:
        """Apply contract presence in _contract_schema_name."""
        pass

    @classmethod
    def from_optional(cls, value: AgentContract | None) -> ContractPresence:
        return AbsentContractPresence() if value is None else HeldContractPresence(value)


@dataclass(frozen=True)
class AbsentContractPresence(ContractPresence):
    """Absent `ContractPresence` carrying no value."""


@dataclass(frozen=True)
class HeldContractPresence(ContractPresence):
    """Held `ContractPresence` carrying its present value."""

    value: AgentContract

    def for_contract_contract_schema_name(self) -> str | None:
        if isinstance(self.value, type):
            return self.value.__name__
        return self.value.schema_name


def _contract_schema_name(contract: ContractPresence) -> str | None:
    return contract.for_contract_contract_schema_name()


def require_agent_type_contract(contract: AgentContract | None) -> type:
    if isinstance(contract, AgentResultFamilyContract):
        return contract.advertised_contract
    if not isinstance(contract, type):
        raise TypeError(f"Expected agent type contract, got {contract!r}.")
    return contract


def _keyword_parameter(name: str, annotation: object, default: object) -> Parameter:
    return Parameter(name, Parameter.KEYWORD_ONLY, default=default, annotation=annotation)


class AgentConfigPatchInputMixin:
    """``ConfigPatch`` input with its values supplied as one JSON object."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        config_type_field, values_field = dataclass_fields(ConfigPatch)
        return (
            _keyword_parameter(config_type_field.name, str, Parameter.empty),
            _keyword_parameter(values_field.name, dict | None, None),
            *super().tool_parameters(declaration, binder),
        )

    def call_arguments(self, declaration, binder, arguments):
        config_type_field, values_field = dataclass_fields(ConfigPatch)
        values = arguments[values_field.name]
        return (
            ConfigPatch(
                config_type=arguments[config_type_field.name],
                values={} if values is None else dict(values),
            ),
            *super().call_arguments(declaration, binder, arguments),
        )


class AgentUiConnectionMixin:
    """Running-UI bridge connection resolved from the MCP connection request."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        return (
            *super().tool_parameters(declaration, binder),
            binder.ui_connection_parameter(),
        )

    def call_arguments(self, declaration, binder, arguments):
        return (
            *super().call_arguments(declaration, binder, arguments),
            binder.ui_connection(arguments),
        )

    def configure_cli(self, declaration, parser, cli):
        cli.configure_ui_connection(parser)
        super().configure_cli(declaration, parser, cli)

    def cli_tool_arguments(self, declaration, args, cli):
        return {
            **super().cli_tool_arguments(declaration, args, cli),
            **cli.ui_connection_arguments(args),
        }

    def cli_timeout_seconds(self, args, timeout_seconds, cli):
        return cli.ui_timeout_seconds(args, timeout_seconds)


class AgentCompactActionsProjectionMixin:
    """MCP-side action compaction owned by the widget-tree result DTO."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        return (
            *super().tool_parameters(declaration, binder),
            _keyword_parameter("compact_actions", bool, True),
        )

    def invoke(self, declaration, binder, arguments):
        return super().invoke(declaration, binder, arguments).as_jsonable(
            compact_actions=bool(arguments["compact_actions"]),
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
class AgentCapabilityGroup:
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


@to_jsonable.register(AgentCapabilityGroup)
def _jsonable_agent_capability_group(value: AgentCapabilityGroup) -> dict[str, object]:
    return value.to_jsonable()


TOPIC_ID_INPUT = AgentScalarInputContract("topic_id", default_value="pipeline_model")


SYMBOL_ID_INPUT = AgentScalarInputContract("symbol_id")


_CAPABILITY_EXTENSION_ENTRY_POINT_GROUP = "openhcs.agent.capability_extensions"


@cache
def _load_capability_extensions() -> None:
    """Load optional capability declarations from the package-owned boundary."""
    extensions = tuple(
        extension
        for distribution in distributions()
        for extension in distribution.entry_points
        if extension.group == _CAPABILITY_EXTENSION_ENTRY_POINT_GROUP
    )
    for extension in extensions:
        try:
            extension.load()
        except ModuleNotFoundError as error:
            extension_root = extension.module.partition(".")[0]
            missing_root = (error.name or "").partition(".")[0]
            if missing_root != extension_root:
                raise


def _capability_attribute_name(name: str) -> str:
    """Return a Python attribute generated from one final capability ABI name."""
    if name.startswith("openhcs://"):
        name = name.removeprefix("openhcs://")
    elif name.startswith("openhcs_"):
        name = name.removeprefix("openhcs_")
    return name.replace("/", "_").replace("-", "_").replace(":", "_")
