from __future__ import annotations

from abc import ABC, abstractmethod
from argparse import ArgumentParser, Namespace
from collections.abc import Callable
from dataclasses import dataclass, fields as dataclass_fields
from functools import cache
from importlib.metadata import distributions
from inspect import Parameter
from types import UnionType
from typing import TypeAlias, get_args, get_type_hints

from arraypipe.application import Application
from python_introspect import JsonValue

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


class CapabilityTransportSemanticsABC(ABC):
    """Nominal owner of one MCP transport's server-facing semantics."""

    @abstractmethod
    def server_instructions(self) -> str:
        """Render instructions for the capability surface exposed here."""
        raise NotImplementedError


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

    @classmethod
    def contract_result_types(cls, contract: object) -> tuple[type, ...]:
        """Return concrete output types declared by one capability output contract."""
        if contract is None:
            return ()
        if isinstance(contract, cls):
            return contract.result_types
        return (require_agent_type_contract(contract),)


AgentContract: TypeAlias = type | AgentScalarInputContract | AgentResultFamilyContract


def _contract_schema_name(contract: AgentContract) -> str:
    if isinstance(contract, type):
        return contract.__name__
    return contract.schema_name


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


TOPIC_ID_INPUT = AgentScalarInputContract("topic_id", default_value="pipeline_model")


SYMBOL_ID_INPUT = AgentScalarInputContract("symbol_id")


def tool_name(suffix: str) -> str:
    """The wire name of one tool, under the active application's prefix."""
    return f"{Application.active().name}_{suffix}"


def resource_name(path: str) -> str:
    """The URI of one resource, under the active application's scheme."""
    return f"{Application.active().name}://{path}"


@cache
def _load_capability_extensions() -> None:
    """Load optional capability declarations from the application's entry-point group."""
    group = f"{Application.active().name}.agent.capability_extensions"
    extensions = tuple(
        extension
        for distribution in distributions()
        for extension in distribution.entry_points
        if extension.group == group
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
    application = Application.active().name
    if name.startswith(f"{application}://"):
        name = name.removeprefix(f"{application}://")
    elif name.startswith(f"{application}_"):
        name = name.removeprefix(f"{application}_")
    return name.replace("/", "_").replace("-", "_").replace(":", "_")
