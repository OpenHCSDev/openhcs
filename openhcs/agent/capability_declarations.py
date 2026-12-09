"""Base capability declarations, invocation mixins, and registry for the OpenHCS agent surface."""

from __future__ import annotations

import asyncio
import dataclasses
from abc import ABC, abstractmethod
from argparse import ArgumentParser, Namespace
from collections.abc import Callable, Mapping
from dataclasses import MISSING, dataclass, field, fields as dataclass_fields
from enum import Enum
from inspect import Parameter, signature as inspect_signature
from math import isfinite
from typing import ClassVar, Self, get_type_hints

from arraypipe.registry import KeyedAutoRegistry
from arraypipe.util.jsonable import Jsonable, JsonableTypeMeta
from python_introspect import JsonValue, to_jsonable

from formbridge.bridge.dto import UiBridgeConnectionSpec
from formbridge.contracts import AGENT_PARAMETER_DESCRIPTION_METADATA_KEY
from openhcs.agent.authoring_contexts import AuthoringContextDeclaration
from openhcs.agent.capability_exposition import (
    AgentCapabilityExposition,
    AgentCapabilityGroup,
    AgentCapabilitySummary,
    CapabilityKind,
    CapabilityRole,
    CapabilityTargetContext,
    CapabilityVisibility,
    CapabilityWorkflowGroup,
    CapabilityWorkflowStage,
)
from openhcs.agent.capability_transport import (
    AgentContract,
    AgentResultFamilyContract,
    AgentUiConnectionMixin,
    CapabilityCliProjection,
    CapabilityTransportSemanticsABC,
    _capability_attribute_name,
    _contract_schema_name,
    _keyword_parameter,
    _load_capability_extensions,
    require_agent_type_contract,
)
from openhcs.agent.dto.viewer_window_control_request import ViewerWindowControlRequest


class CapabilityMcpBinder(ABC):
    """The MCP transport primitives a capability invocation composes into its tool or resource."""

    context: object
    """What the invocation executes against (its execute(context, ...) takes it as is)."""

    @property
    @abstractmethod
    def selected_registry(self) -> AgentCapabilityRegistry:
        ...

    @abstractmethod
    def register_tool(self, declaration: type[AgentCapabilityDeclaration], invocation: AgentCapabilityInvocation) -> None:
        ...

    @abstractmethod
    def register_resource(self, declaration: type[AgentCapabilityDeclaration], invocation: AgentCapabilityInvocation) -> None:
        ...

    @staticmethod
    @abstractmethod
    def request_annotation(request_type: type, parameter_name: str, annotation):
        ...

    @staticmethod
    @abstractmethod
    def ui_connection_parameter() -> Parameter:
        ...

    @abstractmethod
    def ui_connection(self, arguments: Mapping[str, JsonValue]) -> UiBridgeConnectionSpec:
        ...

    @staticmethod
    @abstractmethod
    def viewer_connection_parameters() -> tuple[Parameter, ...]:
        ...

    @staticmethod
    @abstractmethod
    def viewer_control(arguments: Mapping[str, JsonValue]) -> ViewerWindowControlRequest:
        ...


class LocalStdioCapabilityTransportSemantics(CapabilityTransportSemanticsABC):
    """Instructions for a local agent controlling the desktop and local runtime."""

    def server_instructions(self) -> str:

        authoring_context_kinds = ", ".join(
            AuthoringContextDeclaration.allowed_values()
        )
        return (
            "OpenHCS tools inspect, author, compile, execute, and validate high-content "
            "microscopy workflows. "
            f"Call {agent_capabilities.health_check.name} first. If OpenHCS is unfamiliar, call "
            f"{agent_capabilities.get_authoring_context.name} with kind='first_use' before choosing "
            "tools. That context is a compact orientation and intent router: follow it with the one "
            "task-specific context relevant to the request instead of loading every guide. "
            "For multisite image assembly or image-result quality control, use the registered "
            "image_analysis_workflow context as the canonical operating guide rather than "
            "reconstructing its rules from onboarding text. "
            "Return to these operating guides after a handoff or when the task changes; "
            "they are useful beyond first use. Then call "
            f"{agent_capabilities.search_capabilities.name} with task-relevant workflow, target, "
            "or text filters; its registry-owned workflow groups, target contexts, side effects, "
            "and security metadata are the authority for selecting the safe tool for that route. "
            f"Use {agent_capabilities.list_capabilities.name} only when the complete selected "
            "surface is required. Registered context "
            f"kinds are: {authoring_context_kinds}. "
            "Start read-only. Inspect the source model and take bounded representative samples "
            "before authoring or loading image data. Keep ingestion and semantic selection "
            "separate: recognized HCS layouts retain their native handler; CZI, OME-TIFF, and "
            "other supported rich containers retain Bio-Formats/store decoding. "
            "SourceBindingsConfig may name or select the planes emitted after discovery; "
            "SourceBindingsSource is the fallback ingestion owner only for an otherwise "
            "unrecognized arbitrary-file folder. "
            "Choose the state owner from user intent. A UI-visible request uses capabilities for "
            "the already-running OpenHCS GUI; use a headless route only when UI visibility is not "
            "required. Both routes project the same typed declarations. "
            "Use exposed MCP capabilities for UI and viewer interaction; do not inject "
            "keyboard or mouse input through operating-system automation or a viewer console. "
            "When an operation is missing, search the capability registry and record the "
            "missing contract. During authorised engineering work, extend the existing "
            "declaration-owned MCP/viewer control path in its owning package and validate "
            "the running endpoint. Do not add a bypass or mirror metadata or state. "
            "One pipeline is a PipelineDocument containing PipelineConfig and an ordered "
            "list[FunctionStep]. Use "
            f"{agent_capabilities.describe_config_schema.name} to obtain authoritative nested "
            "configuration fields and valid values. Search/read focused knowledge with "
            f"{agent_capabilities.search_knowledge.name} and "
            f"{agent_capabilities.get_knowledge_document.name} before inventing pipeline "
            "structure. Review the target mutation, refresh revision/request tokens, compile "
            "before running, then validate structured execution results and bounded viewer "
            "evidence. Local file access remains restricted by AgentPathPolicy."
        )


class HostedHttpCapabilityTransportSemantics(CapabilityTransportSemanticsABC):
    """Instructions for the audited read-only hosted capability surface."""

    def server_instructions(self) -> str:
        return (
            "OpenHCS hosted tools expose only the capability declarations audited for "
            "server-side use. Call "
            f"{agent_capabilities.search_capabilities.name} with task-relevant filters before "
            f"choosing a tool; use {agent_capabilities.list_capabilities.name} only for the "
            "complete selected surface. This "
            "surface provides read-only packaged knowledge, architecture, processing-function, "
            "and configuration-schema discovery. It cannot access client-local files, GUI "
            "bridges, viewer windows, runtime processes, draft state, or execution sessions."
        )


class CapabilityTransport(Enum):
    """MCP exposure boundary carrying its nominal server semantics."""

    _semantics_type: type[CapabilityTransportSemanticsABC]

    LOCAL_STDIO = ("local_stdio", LocalStdioCapabilityTransportSemantics)
    HOSTED_STREAMABLE_HTTP = (
        "hosted_streamable_http",
        HostedHttpCapabilityTransportSemantics,
    )

    def __new__(
        cls,
        wire_value: str,
        semantics_type: type[CapabilityTransportSemanticsABC],
    ) -> Self:
        member = object.__new__(cls)
        member._value_ = wire_value
        member._semantics_type = semantics_type
        return member

    def server_instructions(self) -> str:
        """Render instructions through this member's nominal leaf."""
        return self._semantics_type().server_instructions()


class LocalCapabilitySurfaceProfile(KeyedAutoRegistry, registry_key="name"):
    """Registered local MCP surface policy over declared exposition metadata."""

    __registry__: ClassVar[dict[str, type[LocalCapabilitySurfaceProfile]]] = {}
    title: ClassVar[str]
    distribution_base_extras: ClassVar[tuple[str, ...]] = ("mcp",)

    @classmethod
    def for_name(cls, name: str) -> LocalCapabilitySurfaceProfile:
        try:
            return cls.__registry__[name]()
        except KeyError as exc:
            raise ValueError(f"Unknown local MCP surface profile: {name!r}.") from exc

    @classmethod
    def names(cls) -> tuple[str, ...]:
        return tuple(cls.__registry__)

    @classmethod
    def names_including(
        cls,
        capability: type[AgentCapabilityDeclaration],
    ) -> tuple[str, ...]:
        """Return registered surface names that include one capability."""

        return tuple(
            name
            for name in cls.names()
            if capability.supports_surface_profile(cls.for_name(name))
        )

    def includes(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        """Return whether this profile includes one nominal capability."""
        del capability
        return True

    def distribution_extras(
        self,
        capabilities: tuple[type[AgentCapabilityDeclaration], ...],
    ) -> tuple[str, ...]:
        """Return package extras required by this selected local surface."""
        extras = dict.fromkeys(self.distribution_base_extras)
        for capability in capabilities:
            if self.includes(capability):
                extras.update(dict.fromkeys(capability.required_extras))
        return tuple(extras)


class FullLocalCapabilitySurfaceProfile(LocalCapabilitySurfaceProfile):
    name: ClassVar[str] = "full"
    title = "Full local development surface"


class AgentCapabilityInvocation(ABC):
    """Execution shape of one capability.

    The shape owns everything a transport needs to expose the capability: its
    ``execute``, the MCP parameters and their decoding into call arguments, its
    MCP registration, and its CLI projection. Leaves compose an input mixin and
    optionally a connection mixin over an execute owner; parameters and call
    arguments accumulate along the MRO, so the composition order is the public
    parameter order. Transport primitives arrive as ports: the MCP binder owned
    by ``openhcs.mcp.server`` and the CLI projection owned by the dev client.
    """

    __slots__ = ()

    kind: ClassVar[CapabilityKind] = CapabilityKind.TOOL
    allow_stale_server: ClassVar[bool] = False

    @abstractmethod
    def execute(self, context: object, *arguments: object) -> object:
        """Run the capability against its execution context."""

    def tool_parameters(
        self,
        declaration: type[AgentCapabilityDeclaration],
        binder: CapabilityMcpBinder,
    ) -> tuple[Parameter, ...]:
        return ()

    def call_arguments(
        self,
        declaration: type[AgentCapabilityDeclaration],
        binder: CapabilityMcpBinder,
        arguments: Mapping[str, object],
    ) -> tuple[object, ...]:
        return ()

    def execution_context(self, binder: CapabilityMcpBinder) -> object:
        """Select the execution context supplied to ``execute``."""
        return binder.context

    def invoke(
        self,
        declaration: type[AgentCapabilityDeclaration],
        binder: CapabilityMcpBinder,
        arguments: Mapping[str, object],
    ) -> object:
        return self.execute(
            self.execution_context(binder),
            *self.call_arguments(declaration, binder, arguments),
        )

    def bind_mcp(
        self,
        declaration: type[AgentCapabilityDeclaration],
        binder: CapabilityMcpBinder,
    ) -> None:
        binder.register_tool(declaration, self)

    def configure_cli(
        self,
        declaration: type[AgentCapabilityDeclaration],
        parser: ArgumentParser,
        cli: CapabilityCliProjection,
    ) -> None:
        """Add the CLI arguments this shape's inputs require."""

    def cli_tool_arguments(
        self,
        declaration: type[AgentCapabilityDeclaration],
        args: Namespace,
        cli: CapabilityCliProjection,
    ) -> dict[str, object]:
        return {}

    def cli_timeout_seconds(
        self,
        args: Namespace,
        timeout_seconds: float,
        cli: CapabilityCliProjection,
    ) -> float:
        return timeout_seconds


@dataclass(frozen=True, slots=True)
class AgentServiceInvocation(AgentCapabilityInvocation):
    """Execute one method of a service resolved from the agent context."""

    service: Callable[[object], object]
    method: Callable[..., object]

    def execute(self, context: object, *arguments: object) -> object:
        return self.method(self.service(context), *arguments)


class AgentRequestInputMixin:
    """A typed request DTO declared as the capability's input contract."""

    __slots__ = ()

    @staticmethod
    def request_type(declaration: type[AgentCapabilityDeclaration]) -> type:
        return require_agent_type_contract(declaration.input_contract)

    def configure_cli(self, declaration, parser, cli):
        cli.configure_request(parser, self.request_type(declaration))
        super().configure_cli(declaration, parser, cli)

    def cli_tool_arguments(self, declaration, args, cli):
        return {
            **cli.request_tool_arguments(args, self.request_type(declaration)),
            **super().cli_tool_arguments(declaration, args, cli),
        }


class AgentFromFieldsInputMixin(AgentRequestInputMixin):
    """Request DTO whose public parameters are its ``from_fields`` factory."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        request_type = self.request_type(declaration)
        factory = request_type.from_fields
        type_hints = get_type_hints(factory, include_extras=True)
        return (
            *(
                _keyword_parameter(
                    parameter.name,
                    binder.request_annotation(
                        request_type, parameter.name, type_hints[parameter.name]
                    ),
                    parameter.default,
                )
                for parameter in inspect_signature(factory).parameters.values()
            ),
            *super().tool_parameters(declaration, binder),
        )

    def call_arguments(self, declaration, binder, arguments):
        factory = self.request_type(declaration).from_fields
        return (
            factory(
                **{
                    parameter_name: arguments[parameter_name]
                    for parameter_name in inspect_signature(factory).parameters
                }
            ),
            *super().call_arguments(declaration, binder, arguments),
        )


class AgentDataclassInputMixin(AgentRequestInputMixin):
    """Dataclass request DTO whose fields are the public parameters."""

    __slots__ = ()

    def tool_parameters(self, declaration, binder):
        request_type = self.request_type(declaration)
        type_hints = get_type_hints(request_type)
        parameters = []
        for request_field in dataclass_fields(request_type):
            if request_field.default_factory is not MISSING:
                raise TypeError(
                    f"{declaration.__name__} cannot expose default_factory field "
                    f"{request_field.name!r} as a direct MCP parameter."
                )
            parameters.append(
                _keyword_parameter(
                    request_field.name,
                    binder.request_annotation(
                        request_type,
                        request_field.name,
                        type_hints[request_field.name],
                    ),
                    (
                        Parameter.empty
                        if request_field.default is MISSING
                        else request_field.default
                    ),
                )
            )
        return (*parameters, *super().tool_parameters(declaration, binder))

    def call_arguments(self, declaration, binder, arguments):
        request_type = self.request_type(declaration)
        return (
            request_type(
                **{
                    request_field.name: arguments[request_field.name]
                    for request_field in dataclass_fields(request_type)
                }
            ),
            *super().call_arguments(declaration, binder, arguments),
        )


class AgentConnectionRequestServiceInvocation(
    AgentUiConnectionMixin,
    AgentFromFieldsInputMixin,
    AgentServiceInvocation,
):
    __slots__ = ()


@dataclass(frozen=True, slots=True)
class AgentCapabilitySearchRequest:
    """Bounded registry query over declaration-owned capability metadata."""

    DEFAULT_LIMIT: ClassVar[int] = 12
    MAXIMUM_LIMIT: ClassVar[int] = 50

    text: str | None = field(
        default=None,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                "Whitespace-separated terms matched across declared capability name, "
                "title, description, service, workflow metadata, side effects, "
                "requirements, and data exposure."
            )
        },
    )
    kind: CapabilityKind | None = None
    workflow_group: CapabilityWorkflowGroup | None = None
    workflow_stage: CapabilityWorkflowStage | None = None
    target_context: CapabilityTargetContext | None = None
    visibility: CapabilityVisibility | None = None
    role: CapabilityRole | None = None
    has_side_effects: bool | None = field(
        default=None,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                "True selects declarations with side effects; false selects "
                "declarations whose side-effect tuple is empty."
            )
        },
    )
    side_effect_contains: str | None = field(
        default=None,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                "Case-insensitive substring matched against each declaration-owned "
                "side-effect value."
            )
        },
    )
    offset: int = field(
        default=0,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                "Zero-based offset applied after every task filter."
            )
        },
    )
    limit: int = field(
        default=DEFAULT_LIMIT,
        metadata={
            AGENT_PARAMETER_DESCRIPTION_METADATA_KEY: (
                f"Maximum summaries returned in one page (1..{MAXIMUM_LIMIT})."
            )
        },
    )

    def __post_init__(self) -> None:
        if self.offset < 0:
            raise ValueError("Capability search offset must be non-negative.")
        if not 1 <= self.limit <= self.MAXIMUM_LIMIT:
            raise ValueError(
                f"Capability search limit must be between 1 and {self.MAXIMUM_LIMIT}."
            )

    def matches(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        """Return whether one canonical capability matches every query facet."""

        exposition = capability.exposition
        exact_facets = (
            (self.kind, capability.kind),
            (self.workflow_group, exposition.workflow_group),
            (self.workflow_stage, exposition.workflow_stage),
            (self.target_context, exposition.target_context),
            (self.visibility, exposition.visibility),
            (self.role, exposition.role),
        )
        if any(
            requested is not None and requested is not actual
            for requested, actual in exact_facets
        ):
            return False
        if (
            self.has_side_effects is not None
            and bool(capability.side_effects) is not self.has_side_effects
        ):
            return False
        side_effect_needle = (
            None
            if self.side_effect_contains is None
            else self.side_effect_contains.strip().casefold()
        )
        if side_effect_needle and not any(
            side_effect_needle in side_effect.casefold()
            for side_effect in capability.side_effects
        ):
            return False
        search_terms = (
            () if self.text is None else tuple(self.text.strip().casefold().split())
        )
        if not search_terms:
            return True
        searchable_text = "\n".join(
            value.casefold() for value in self._searchable_metadata(capability) if value
        )
        return all(term in searchable_text for term in search_terms)

    @staticmethod
    def _searchable_metadata(
        capability: type[AgentCapabilityDeclaration],
    ) -> tuple[str, ...]:
        """Project text search input directly from one canonical capability."""

        return (
            capability.name,
            capability.title,
            capability.description,
            capability.service,
            capability.kind.value,
            *capability.exposition.as_jsonable().values(),
            *capability.side_effects,
            *capability.required_extras,
            *capability.runtime_requirements,
            *capability.data_exposure,
            *capability.security_requirements,
        )


@dataclass(frozen=True, slots=True)
class AgentCapabilitySearchResult:
    """Bounded task-specific view over one selected capability registry."""

    schema_version: str
    surface_profile: str
    query: AgentCapabilitySearchRequest
    matched_count: int
    returned_count: int
    next_offset: int | None
    capabilities: tuple[AgentCapabilitySummary, ...]


@dataclass(frozen=True, slots=True)
class AgentCapabilitySurfaceSelection:
    """Transport and local-profile policy used by every capability consumer."""

    transport: CapabilityTransport | None = None
    local_profile: LocalCapabilitySurfaceProfile = field(
        default_factory=FullLocalCapabilitySurfaceProfile
    )

    def includes(self, capability: type[AgentCapabilityDeclaration]) -> bool:
        return (
            self.transport is None or capability.supports_transport(self.transport)
        ) and capability.supports_surface_profile(self.local_profile)


class AgentCapabilityDeclarationMeta(JsonableTypeMeta):
    """Facets every capability derives from its own declared attributes."""

    def to_jsonable(cls) -> dict[str, object]:
        return cls.as_jsonable()

    def __init__(cls, name, bases, namespace, **kwargs) -> None:
        super().__init__(name, bases, namespace, **kwargs)
        if cls.name is None:
            return
        try:
            invocation = cls.invocation
            exposition = cls.exposition
        except AttributeError as exc:
            raise TypeError(
                f"{cls.__name__} must declare its invocation and exposition."
            ) from exc
        if not isinstance(invocation, AgentCapabilityInvocation):
            raise TypeError(
                f"{cls.__name__}.invocation must be an AgentCapabilityInvocation."
            )
        if not isinstance(exposition, AgentCapabilityExposition):
            raise TypeError(
                f"{cls.__name__}.exposition must be an AgentCapabilityExposition."
            )
        if not cls.transport_availability or len(cls.transport_availability) != len(
            set(cls.transport_availability)
        ):
            raise ValueError(
                f"Capability {cls.name!r} must declare distinct transports."
            )
        if cls.mutating is not bool(cls.side_effects):
            raise ValueError(
                f"Capability {cls.name!r} must declare side_effects exactly when "
                "it is mutating."
            )
        if cls.progress_heartbeat_seconds is not None and (
            not isfinite(cls.progress_heartbeat_seconds)
            or cls.progress_heartbeat_seconds <= 0
        ):
            raise ValueError("progress_heartbeat_seconds must be positive and finite.")

    @property
    def kind(cls) -> CapabilityKind:
        """The wire kind of the capability's invocation shape."""
        return cls.invocation.kind

    @property
    def read_only(cls) -> bool:
        """Return the declaration-owned mutation classification."""
        return not cls.mutating and not cls.side_effects

    @property
    def input_type(cls) -> str | None:
        return (
            None
            if cls.input_contract is None
            else _contract_schema_name(cls.input_contract)
        )

    @property
    def output_type(cls) -> str | None:
        return (
            None
            if cls.output_contract is None
            else _contract_schema_name(cls.output_contract)
        )

    @property
    def output_contract_types(cls) -> tuple[type, ...]:
        return AgentResultFamilyContract.contract_result_types(cls.output_contract)


class AgentCapabilityDeclaration(
    KeyedAutoRegistry,
    registry_key="name",
    metaclass=AgentCapabilityDeclarationMeta,
):
    """Registered declaration for one agent-facing capability.

    The declaration class is the capability: transports, the registry and the
    CLI read it directly. Its execution shape is the declared ``invocation``.
    """

    title: ClassVar[str]

    __registry__: ClassVar[dict[str, type[AgentCapabilityDeclaration]]] = {}
    description: ClassVar[str]
    service: ClassVar[str]
    cli_command: ClassVar[str | None] = None
    cli_aliases: ClassVar[tuple[str, ...]] = ()
    transport_availability: ClassVar[tuple[CapabilityTransport, ...]] = (
        CapabilityTransport.LOCAL_STDIO,
    )
    mutating: ClassVar[bool] = False
    side_effects: ClassVar[tuple[str, ...]] = ()
    requires_network: ClassVar[bool] = False
    required_extras: ClassVar[tuple[str, ...]] = ()
    runtime_requirements: ClassVar[tuple[str, ...]] = ()
    data_exposure: ClassVar[tuple[str, ...]] = ()
    security_requirements: ClassVar[tuple[str, ...]] = ()
    progress_heartbeat_seconds: ClassVar[float | None] = None
    progress_worker_thread_safe: ClassVar[bool] = True
    input_contract: ClassVar[AgentContract | None] = None
    output_contract: ClassVar[AgentContract | None] = None
    exposition: ClassVar[AgentCapabilityExposition]
    invocation: ClassVar[AgentCapabilityInvocation]

    @classmethod
    def has_cli_command(cls) -> bool:
        """Whether this capability exposes a generated dev CLI command."""
        return cls.cli_command is not None

    @classmethod
    def declares_progress_heartbeat(cls) -> bool:
        """Whether this capability emits MCP progress heartbeats."""
        return cls.progress_heartbeat_seconds is not None

    @classmethod
    def supports_transport(cls, transport: CapabilityTransport) -> bool:
        """Return whether this declaration permits registration on ``transport``."""
        return transport in cls.transport_availability

    @classmethod
    def supports_surface_profile(cls, profile: LocalCapabilitySurfaceProfile) -> bool:
        """Return whether the profile permits this declared visibility tier."""
        return profile.includes(cls)

    @classmethod
    async def invoke_sync_with_progress(cls, dispatcher, fn, *args, **kwargs):
        """Run synchronous capability work off the event loop while reporting progress."""
        return await asyncio.to_thread(fn, *args, **kwargs)

    @classmethod
    def as_jsonable(cls) -> dict[str, object]:
        return {
            "name": cls.name,
            "kind": cls.kind.value,
            "title": cls.title,
            "description": cls.description,
            "service": cls.service,
            "cli_command": cls.cli_command,
            "cli_aliases": list(cls.cli_aliases),
            "transport_availability": [
                transport.value for transport in cls.transport_availability
            ],
            "mutating": cls.mutating,
            "side_effects": list(cls.side_effects),
            "requires_network": cls.requires_network,
            "required_extras": list(cls.required_extras),
            "runtime_requirements": list(cls.runtime_requirements),
            "data_exposure": list(cls.data_exposure),
            "security_requirements": list(cls.security_requirements),
            "progress_heartbeat_seconds": cls.progress_heartbeat_seconds,
            "progress_worker_thread_safe": cls.progress_worker_thread_safe,
            "input_type": cls.input_type,
            "output_type": cls.output_type,
            **cls.exposition.as_jsonable(),
        }

    @classmethod
    def compact_summary(cls) -> AgentCapabilitySummary:
        """Project task-routing metadata at the canonical capability owner."""

        exposition = cls.exposition
        return AgentCapabilitySummary(
            name=cls.name,
            kind=cls.kind,
            title=cls.title,
            description=cls.description,
            workflow_group=exposition.workflow_group,
            workflow_stage=exposition.workflow_stage,
            target_context=exposition.target_context,
            visibility=exposition.visibility,
            role=exposition.role,
            read_only=cls.read_only,
            side_effects=cls.side_effects,
            requires_network=cls.requires_network,
            required_extras=cls.required_extras,
            runtime_requirements=cls.runtime_requirements,
            data_exposure=cls.data_exposure,
            security_requirements=cls.security_requirements,
            input_type=cls.input_type,
            output_type=cls.output_type,
        )

    @classmethod
    def for_capability_generated_mcp_dev_command_specs(cls, explicit_capabilities) -> bool:
        """Handle capability presence for generated_mcp_dev_command_specs."""
        return cls.cli_command is not None and cls not in explicit_capabilities

    @classmethod
    def project_mcp_transport_result(
        cls,
        result,
        selection: AgentCapabilitySurfaceSelection,
    ):
        """Project transport-sensitive nominal results for MCP transport."""
        del selection
        return result

    @classmethod
    def for_declaration_request_parameter_annotation(cls):
        """Handle declaration presence for _request_parameter_annotation."""
        if cls.name is not None:
            yield cls.name


class ProgressAcknowledgedCapability(AgentCapabilityDeclaration):
    """Operations acknowledge activity before the client idle limit."""

    progress_heartbeat_seconds = 1.0


class MainThreadProgressCapability(ProgressAcknowledgedCapability):
    """Compose progress with Qt/ObjectState's original main-thread affinity."""

    progress_worker_thread_safe = False

    @classmethod
    async def invoke_sync_with_progress(cls, dispatcher, fn, *args, **kwargs):
        """Run synchronous capability work on Qt's main-thread dispatcher."""
        return await dispatcher.invoke(lambda: fn(*args, **kwargs))


@dataclass(frozen=True, slots=True)
class AgentCapabilityRegistry(Jsonable):
    schema_version: str
    capabilities: tuple[type[AgentCapabilityDeclaration], ...]
    groups: tuple[AgentCapabilityGroup, ...] = ()
    surface_profile: str = FullLocalCapabilitySurfaceProfile.name

    def to_jsonable(self) -> dict[str, object]:
        return {
            **{
                field.name: getattr(
                    self,
                    field.name,
                )
                for field in dataclasses.fields(
                    AgentCapabilityRegistry
                )
            },
            "capabilities": [to_jsonable(capability) for capability in self.capabilities],
            "groups": [group.to_jsonable() for group in self.groups],
        }

    @property
    def non_read_only_tools(self) -> tuple[type[AgentCapabilityDeclaration], ...]:
        """Return tools whose declarations permit mutation or side effects."""
        return tuple(
            capability
            for capability in self.capabilities
            if capability.kind is CapabilityKind.TOOL and not capability.read_only
        )

    def search(
        self,
        request: AgentCapabilitySearchRequest,
    ) -> AgentCapabilitySearchResult:
        """Filter and page this selected canonical registry."""

        matched = tuple(
            capability
            for capability in self.capabilities
            if request.matches(capability)
        )
        selected = matched[request.offset : request.offset + request.limit]
        returned_end = request.offset + len(selected)
        return AgentCapabilitySearchResult(
            schema_version=self.schema_version,
            surface_profile=self.surface_profile,
            query=request,
            matched_count=len(matched),
            returned_count=len(selected),
            next_offset=returned_end if returned_end < len(matched) else None,
            capabilities=tuple(capability.compact_summary() for capability in selected),
        )


class AgentCapabilityNamespace:
    """Attribute namespace generated from declared capability ABI names."""

    def __getattr__(self, name: str) -> type[AgentCapabilityDeclaration]:
        """Resolve one generated attribute name to its declaration."""
        for declaration in agent_capability_declarations():
            if _capability_attribute_name(declaration.name) == name:
                return declaration
        raise AttributeError(f"Unknown OpenHCS agent capability attribute: {name}")

    def __setattr__(self, name: str, value: object) -> None:
        raise AttributeError(f"{type(self).__name__} is immutable.")


def agent_capability_declarations() -> tuple[type[AgentCapabilityDeclaration], ...]:
    _load_capability_extensions()
    return tuple(AgentCapabilityDeclaration.__registry__.values())


agent_capabilities = AgentCapabilityNamespace()
