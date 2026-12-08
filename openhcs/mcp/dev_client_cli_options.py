"""CLI option builders and typed argument parsers for the MCP dev client."""

from __future__ import annotations

import argparse
import inspect
import json
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, is_dataclass
from pathlib import Path
from typing import ClassVar, Generic, TypeVar, cast, get_type_hints

from python_introspect import (
    JsonObject,
    JsonValue,
    is_enum_type,
    optional_member_type,
    signature_analysis_target,
)
from zmqruntime.config import TransportMode

from formbridge.bridge.dto import (
    AllFields,
    DefaultDiffFields,
    DirtyFields,
    InheritedFields,
    RawResolvedFields,
    SemanticFields,
    UiBridgeOperationWaitRequest,
    UiObjectStateFieldFilter,
    UiStateSurfaceRequest,
)
from formbridge.contracts import AgentCliRequest
from openhcs._presence import OptionalPresence
from openhcs.agent.capabilities import get_agent_capability
from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    LocalCapabilitySurfaceProfile,
)
from openhcs.agent.dto.ui_bridge import (
    UiSelectedPlateWorkflowKind,
    UiSelectedPlateWorkflowRequest,
)
from openhcs.agent.dto.viewer import VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.axes.component_filters import ComponentFilters
from openhcs.core.plate.plate_file_inventory import ALL_PLATE_FILE_KINDS
from openhcs.mcp.control_timeout import (
    McpControlTimeoutPolicy,
    McpUiBridgeTimeoutPolicy,
    McpViewerTimeoutPolicy,
)

AliasValueT = TypeVar("AliasValueT")


class McpDevCliUsageError(argparse.ArgumentTypeError, ValueError):
    """Local command-line validation failure before an MCP call is made."""


@dataclass(frozen=True, slots=True)
class PositionalOptionAlias(Generic[AliasValueT]):
    """Resolve one CLI positional/option convenience pair without duplicating semantics."""

    positional: AliasValueT | None
    option: AliasValueT | None
    default: AliasValueT | None
    value_name: str
    option_name: str

    def resolve(self) -> AliasValueT | None:
        if self.option is not None:
            if self.positional is not None and self.positional != self.option:
                raise McpDevCliUsageError(
                    f"Cannot pass both positional {self.value_name} and "
                    f"{self.option_name} with different values."
                )
            return self.option
        return self.positional if self.positional is not None else self.default


@dataclass(frozen=True, slots=True)
class McpDevToolCall:
    """One MCP tool invocation issued against a fresh stdio server."""

    name: str
    arguments: dict[str, JsonValue]

    def require_surface_profile(
        self,
        profile: LocalCapabilitySurfaceProfile,
    ) -> None:
        """Reject a call absent from the selected declaration-derived surface."""

        try:
            capability = get_agent_capability(self.name)
        except KeyError as exc:
            raise McpDevCliUsageError(
                f"{self.name!r} is not a declared current-source OpenHCS capability."
            ) from exc
        if capability.supports_surface_profile(profile):
            return
        supported_profiles = LocalCapabilitySurfaceProfile.names_including(capability)
        surface_options = ", ".join(
            f"--surface {surface_name}" for surface_name in supported_profiles
        )
        raise McpDevCliUsageError(
            f"{self.name!r} is not available on the {profile.name!r} MCP surface. "
            f"Use one of: {surface_options}."
        )


class McpToolArgumentRecord(ABC):
    """Nominal record that can project to MCP tool arguments."""

    @abstractmethod
    def as_tool_arguments(self) -> dict[str, JsonValue]:
        """Return the sparse JSON object passed to an MCP tool."""


class McpToolArguments:
    """Project typed command payloads to MCP tool argument mappings."""

    @staticmethod
    def from_payload(payload: JsonValue) -> dict[str, JsonValue]:
        if not isinstance(payload, dict):
            raise TypeError("MCP tool arguments must project to a JSON object.")
        return payload

    @classmethod
    def from_record(
        cls,
        payload: McpToolArgumentRecord,
    ) -> dict[str, JsonValue]:
        return cls.from_payload(payload.as_tool_arguments())


class McpTimeoutValidatedArguments:
    """Shared CLI-side timeout validation for MCP control argument records."""

    timeout_policy: ClassVar[type[McpControlTimeoutPolicy]]
    timeout_option_name: ClassVar[str] = "--timeout-ms"
    timeout_ms: int | None

    def __post_init__(self) -> None:
        if self.timeout_ms is not None:
            try:
                resolved = self.timeout_policy.validate(self.timeout_ms)
            except ValueError as exc:
                raise McpDevCliUsageError(f"{self.timeout_option_name}: {exc}") from exc
            object.__setattr__(self, "timeout_ms", resolved)


@dataclass(frozen=True, slots=True)
class ViewerConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for viewer control tools."""

    timeout_policy = McpViewerTimeoutPolicy

    port: int
    host: str
    transport_mode: TransportMode | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        allow_positional_value_after_port_option: bool = False,
    ) -> ViewerConnectionArguments:
        return cls(
            port=viewer_port_argument(
                args,
                allow_positional_value_after_port_option=(
                    allow_positional_value_after_port_option
                ),
            ),
            host=args.host,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            timeout_ms=args.timeout_ms,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {
            "port": self.port,
            "host": self.host,
        }
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload

    @property
    def window_control_timeout_ms(self) -> int:
        return (
            VIEWER_WINDOW_CONTROL_TIMEOUT_MS_DEFAULT
            if self.timeout_ms is None
            else self.timeout_ms
        )


@dataclass(frozen=True, slots=True)
class UiConnectionArguments(McpTimeoutValidatedArguments, McpToolArgumentRecord):
    """Typed connection arguments for UI bridge tools."""

    timeout_policy = McpUiBridgeTimeoutPolicy

    host: str | None
    port: int | None
    transport_mode: TransportMode | None
    auth_token: str | None
    descriptor_file_path: str | None
    bridge_instance_id: str | None
    timeout_ms: int | None

    @classmethod
    def from_args(
        cls,
        args: argparse.Namespace,
        *,
        timeout_ms: int | None,
    ) -> UiConnectionArguments:
        return cls(
            host=args.host,
            port=args.port,
            transport_mode=TransportMode.optional_from_text(args.transport_mode),
            auth_token=args.auth_token,
            descriptor_file_path=args.descriptor_file_path,
            bridge_instance_id=args.bridge_instance_id,
            timeout_ms=timeout_ms,
        )

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        payload: dict[str, JsonValue] = {}
        if self.host is not None:
            payload["host"] = self.host
        if self.port is not None:
            payload["port"] = self.port
        if self.transport_mode is not None:
            payload["transport_mode"] = TransportMode.optional_to_text(
                self.transport_mode
            )
        if self.auth_token is not None:
            payload["auth_token"] = self.auth_token
        if self.descriptor_file_path is not None:
            payload["descriptor_file_path"] = self.descriptor_file_path
        if self.bridge_instance_id is not None:
            payload["bridge_instance_id"] = self.bridge_instance_id
        if self.timeout_ms is not None:
            payload["timeout_ms"] = self.timeout_ms
        return payload


@dataclass(frozen=True, slots=True)
class UiToolArguments(McpToolArgumentRecord):
    """Typed top-level arguments for UI bridge tools that only need connection."""

    connection: UiConnectionArguments

    def as_tool_arguments(self) -> dict[str, JsonValue]:
        return {"connection": self.connection.as_tool_arguments()}


def parse_json_object(argument_text: str) -> dict[str, JsonValue]:
    """Parse a JSON object for MCP tool arguments."""
    try:
        value = cast(JsonValue, json.loads(argument_text))
    except json.JSONDecodeError as exc:
        raise McpDevCliUsageError(
            f"MCP tool arguments must be valid JSON: {exc}"
        ) from exc
    if not isinstance(value, dict):
        raise McpDevCliUsageError("MCP tool arguments must be a JSON object.")
    return value


def request_field_parameter(
    request_type: type,
    field_name: str,
) -> inspect.Parameter:
    """Return one DTO from_fields parameter used by CLI projection."""
    return request_factory_parameter(request_type.from_fields, field_name)


def request_factory_parameter(
    request_factory,
    field_name: str,
) -> inspect.Parameter:
    """Return one DTO factory parameter used by CLI projection."""
    return inspect.signature(request_factory).parameters[field_name]


def request_factory_argument_type(
    request_factory,
    field_name: str,
) -> Callable[[str], object] | None:
    """Return an argparse text decoder from the declared DTO annotation."""

    annotation = get_type_hints(
        inspect.unwrap(signature_analysis_target(request_factory))
    )[field_name]
    annotation = optional_member_type(annotation) or annotation
    if annotation in {str, int, float} or is_enum_type(annotation):
        return cast(type, annotation)
    if is_dataclass(annotation):
        return parse_json_object
    return None


def request_field_argument_type(
    request_type: type,
    field_name: str,
) -> Callable[[str], object] | None:
    """Return a primitive argparse type from a DTO from_fields annotation."""
    return request_factory_argument_type(request_type.from_fields, field_name)


def request_field_bool_default(request_type: type, field_name: str) -> bool:
    """Return a bool argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if type(default) is not bool:
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not a bool")
    return default


def request_field_int_default(request_type: type, field_name: str) -> int:
    """Return an int argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if type(default) is not int:
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not an int")
    return default


def request_field_string_default(request_type: type, field_name: str) -> str:
    """Return a string argparse default from a DTO from_fields parameter."""
    default = request_field_parameter(request_type, field_name).default
    if not isinstance(default, str):
        raise TypeError(f"{request_type.__qualname__}.{field_name} is not a string")
    return default


def plate_file_stream_kind_argument(
    request_type: type,
    requested_kind: OptionalPresence[str],
    file_paths: Sequence[str],
) -> str:
    """Resolve the CLI stream-kind default through the request DTO."""
    for kind in requested_kind:
        return kind
    if file_paths:
        return ALL_PLATE_FILE_KINDS
    return request_field_string_default(request_type, "kind")


def add_request_field_option(
    parser: argparse.ArgumentParser,
    request_type: type,
    field_name: str,
    *flags: str,
    **kwargs,
) -> None:
    """Add a CLI option whose default/type comes from a request DTO field."""
    parameter = request_field_parameter(request_type, field_name)
    if "default" not in kwargs and parameter.default is not inspect.Parameter.empty:
        kwargs["default"] = parameter.default
    if "type" not in kwargs and "action" not in kwargs:
        argument_type = request_field_argument_type(request_type, field_name)
        if argument_type is not None:
            kwargs["type"] = argument_type
    parser.add_argument(*flags, **kwargs)


def add_component_filter_option(parser: argparse.ArgumentParser) -> None:
    """Add the repeatable ``--filter axis=value`` option for component filters."""

    parser.add_argument(
        "--filter",
        dest="component_filters",
        action="append",
        default=[],
        metavar="AXIS=VALUE",
        help="Keep files whose AXIS holds VALUE; repeat for more values or axes.",
    )


def component_filter_argument(args: argparse.Namespace) -> dict[str, list[str]]:
    """Read ``--filter`` assignments into the request's component_filters."""


    return ComponentFilters.from_assignments(args.component_filters).as_mapping()


def add_request_factory_option(
    parser: argparse.ArgumentParser,
    request_factory,
    field_name: str,
    *flags: str,
    **kwargs,
) -> None:
    """Add a CLI option whose default/type comes from a request factory field."""
    parameter = request_factory_parameter(request_factory, field_name)
    if "dest" not in kwargs and flags and all(flag.startswith("-") for flag in flags):
        kwargs["dest"] = field_name
    if "default" not in kwargs and parameter.default is not inspect.Parameter.empty:
        kwargs["default"] = parameter.default
    if "type" not in kwargs and "action" not in kwargs:
        argument_type = request_factory_argument_type(request_factory, field_name)
        if argument_type is not None:
            kwargs["type"] = argument_type
    parser.add_argument(*flags, **kwargs)


def parse_cli_json_value(argument_text: str) -> JsonValue:
    """Parse a CLI scalar/container value, falling back to a string literal."""
    try:
        return cast(JsonValue, json.loads(argument_text))
    except json.JSONDecodeError:
        return argument_text


def parse_optional_json_object(
    argument_text: OptionalPresence[str],
) -> dict[str, JsonValue] | None:
    for text in argument_text:
        return parse_json_object(text)
    return None


def require_json_object_payload(value: JsonValue) -> JsonObject:
    """Require a top-level JSON object after shared agent serialization."""
    if not isinstance(value, Mapping):
        raise TypeError(
            "MCP dev-client responses must serialize to a JSON object; "
            f"received {type(value).__name__}."
        )
    return cast(JsonObject, value)


def viewer_connection_arguments(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        ViewerConnectionArguments.from_args(
            args,
            allow_positional_value_after_port_option=(
                allow_positional_value_after_port_option
            ),
        )
    )


def parse_axis_indices(
    value: OptionalPresence[str],
) -> tuple[int, ...] | dict[str, int] | None:
    for raw in value:
        if not raw.strip():
            return ()
        parts = tuple(
            part.strip()
            for part in raw.replace("/", ",").split(",")
            if part.strip()
        )
        if any("=" in part for part in parts):
            if not all("=" in part for part in parts):
                raise McpDevCliUsageError(
                    "Viewer axis indices must be all positional integers or all NAME=INDEX assignments."
                )
            return parse_navigation_axis_indices(parts)
        try:
            return tuple(int(part.strip()) for part in raw.split(",") if part.strip())
        except ValueError as exc:
            raise McpDevCliUsageError(
                "Viewer axis indices must be comma-separated integers."
            ) from exc
    return None


def axis_indices_tool_argument(
    value: str | None,
    axis_index_values: Sequence[str] | None = None,
) -> list[int] | dict[str, int] | None:
    parsed = parse_axis_indices(OptionalPresence.from_optional(value))
    semantic_indices = parse_navigation_axis_indices(axis_index_values)
    if isinstance(parsed, tuple) and semantic_indices:
        raise McpDevCliUsageError(
            "Cannot combine positional --axis-indices with semantic --axis-index assignments."
        )
    if isinstance(parsed, dict):
        parsed = {**parsed, **semantic_indices}
    elif parsed is None and semantic_indices:
        parsed = semantic_indices
    if parsed is None:
        return None
    if isinstance(parsed, dict):
        return parsed
    return list(parsed)


def axis_indices_wire_argument(
    value: str | None,
    axis_index_values: Sequence[str] | None = None,
) -> tuple[int, ...] | dict[str, int] | None:
    parsed = parse_axis_indices(OptionalPresence.from_optional(value))
    semantic_indices = parse_navigation_axis_indices(axis_index_values)
    if isinstance(parsed, tuple) and semantic_indices:
        raise McpDevCliUsageError(
            "Cannot combine positional --axis-indices with semantic --axis-index assignments."
        )
    if isinstance(parsed, dict):
        return {**parsed, **semantic_indices}
    if semantic_indices:
        return semantic_indices
    return parsed


def optional_route_key_argument(
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    if (
        positional_route_key
        and option_route_key
        and positional_route_key != option_route_key
    ):
        raise McpDevCliUsageError(
            "Cannot pass both positional route_key and --route-key with different values."
        )
    return option_route_key or positional_route_key


def parse_required_axis_labels(values: Sequence[str] | None) -> list[str]:
    if not values:
        return []
    labels: list[str] = []
    seen: set[str] = set()
    for value in values:
        for label in value.replace("/", ",").split(","):
            normalized = label.strip()
            if normalized and normalized not in seen:
                labels.append(normalized)
                seen.add(normalized)
    return labels


def extend_required_component_labels(
    values: Sequence[str] | None,
    *,
    require_all_components: bool,
) -> list[str]:
    labels = parse_required_axis_labels(values)
    if not require_all_components:
        return labels
    seen = set(labels)
    for component in AxisFamily.active().axes:
        label = component.name
        if label not in seen:
            labels.append(label)
            seen.add(label)
    return labels


def parse_navigation_axis_indices(values: Sequence[str] | None) -> dict[str, int]:
    if not values:
        return {}
    axis_indices: dict[str, int] = {}
    for value in values:
        assignments = tuple(
            assignment.strip()
            for assignment in value.replace("/", ",").split(",")
            if assignment.strip()
        )
        for assignment in assignments:
            axis_name, separator, index_text = assignment.partition("=")
            if not separator or not axis_name.strip():
                raise McpDevCliUsageError(
                    "Viewer navigation axis indices must use NAME=INDEX, "
                    f"received {value!r}."
                )
            try:
                axis_indices[axis_name.strip()] = int(index_text.strip())
            except ValueError as exc:
                raise McpDevCliUsageError(
                    "Viewer navigation axis indices must use integer INDEX values, "
                    f"received {value!r}."
                ) from exc
    return axis_indices


def add_viewer_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    parser.add_argument("--timeout-ms", type=int)


def add_viewer_port_argument(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("port", nargs="?")
    parser.add_argument(
        "--port",
        dest="port_option",
        type=int,
        help="Viewer control port; alias for the positional port argument.",
    )


def _optional_int_text(value: str) -> int | None:
    try:
        return int(value)
    except ValueError:
        return None


def viewer_positional_value_after_port_option(args: argparse.Namespace) -> str | None:
    positional_value = args.port
    if args.port_option is None or positional_value is None:
        return None
    if _optional_int_text(positional_value) is not None:
        return None
    return positional_value


def viewer_port_argument(
    args: argparse.Namespace,
    *,
    allow_positional_value_after_port_option: bool = False,
) -> int:
    positional_port = args.port
    option_port = args.port_option
    if positional_port is None and option_port is None:
        raise McpDevCliUsageError("Viewer command requires a port argument or --port.")
    positional_port_value = (
        None if positional_port is None else _optional_int_text(positional_port)
    )
    if positional_port is not None and positional_port_value is None:
        if allow_positional_value_after_port_option and option_port is not None:
            return option_port
        raise McpDevCliUsageError("Viewer positional port must be an integer.")
    if (
        positional_port_value is not None
        and option_port is not None
        and positional_port_value != option_port
    ):
        raise McpDevCliUsageError(
            "Viewer positional port and --port must match when both are set."
        )
    return option_port if option_port is not None else positional_port_value


def viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str | None:
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    return optional_route_key_argument(
        port_alias_route_key or positional_route_key,
        option_route_key,
    )


def required_viewer_route_key_argument(
    args: argparse.Namespace,
    positional_route_key: str | None,
    option_route_key: str | None,
) -> str:
    route_key = viewer_route_key_argument(args, positional_route_key, option_route_key)
    if route_key is None:
        raise McpDevCliUsageError(
            "Viewer command requires a route key argument or --route-key."
        )
    return route_key


def viewer_visible_route_keys_argument(args: argparse.Namespace) -> list[str]:
    route_keys = list(args.visible_route_keys)
    port_alias_route_key = viewer_positional_value_after_port_option(args)
    if port_alias_route_key is not None:
        route_keys.insert(0, port_alias_route_key)
    if not route_keys:
        raise McpDevCliUsageError(
            "Viewer isolation requires at least one visible route key."
        )
    return route_keys


def add_runtime_connection_options(
    parser: argparse.ArgumentParser,
    *,
    include_port: bool,
) -> None:
    if include_port:
        parser.add_argument("port", type=int)
    parser.add_argument("--host", default="localhost")
    parser.add_argument("--transport-mode")
    persistence = parser.add_mutually_exclusive_group()
    persistence.add_argument(
        "--persistent",
        dest="persistent",
        action="store_true",
        default=True,
    )
    persistence.add_argument(
        "--non-persistent",
        dest="persistent",
        action="store_false",
    )
    parser.add_argument("--timeout-ms", type=int)


def add_ui_connection_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--host")
    parser.add_argument("--port", type=int)
    parser.add_argument("--transport-mode")
    parser.add_argument("--auth-token")
    parser.add_argument("--descriptor-file-path")
    parser.add_argument("--bridge-instance-id")
    parser.add_argument("--timeout-ms", type=int)


def ui_connection_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiConnectionArguments.from_args(args, timeout_ms=timeout_ms)
    )


def ui_tool_arguments(
    args: argparse.Namespace,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    return McpToolArguments.from_record(
        UiToolArguments(
            connection=UiConnectionArguments.from_args(
                args,
                timeout_ms=timeout_ms,
            )
        )
    )


def add_code_document_source_options(parser: argparse.ArgumentParser) -> None:
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--source-file",
        help="Read code-document source from this path, or '-' for stdin.",
    )
    source.add_argument(
        "--source-text",
        help="Inline code-document source text.",
    )


def code_document_source_from_args(args: argparse.Namespace) -> str:
    if args.source_text is not None:
        return args.source_text
    return Path(args.source_file).read_text(encoding="utf-8")


def add_object_state_field_filter_options(parser: argparse.ArgumentParser) -> None:
    filter_group = parser.add_mutually_exclusive_group()
    parser.set_defaults(field_filter=AllFields.name)
    filter_group.add_argument(
        "--field-filter",
        choices=tuple(UiObjectStateFieldFilter.__registry__),
        help="Return fields matching one ObjectState semantic filter.",
    )
    filter_group.add_argument(
        "--dirty-only",
        dest="field_filter",
        action="store_const",
        const=DirtyFields.name,
        help="Only return unsaved ObjectState fields marked with * semantics.",
    )
    filter_group.add_argument(
        "--changed-only",
        "--semantic-only",
        dest="field_filter",
        action="store_const",
        const=SemanticFields.name,
        help=(
            "Only return dirty, default-diff, inherited, or raw/resolved-none "
            "semantic fields."
        ),
    )
    filter_group.add_argument(
        "--default-diff-only",
        dest="field_filter",
        action="store_const",
        const=DefaultDiffFields.name,
        help="Only return fields that differ from constructor/default code mode.",
    )
    filter_group.add_argument(
        "--inherited-only",
        dest="field_filter",
        action="store_const",
        const=InheritedFields.name,
        help="Only return inherited/resolved ObjectState fields.",
    )
    filter_group.add_argument(
        "--raw-resolved-only",
        dest="field_filter",
        action="store_const",
        const=RawResolvedFields.name,
        help="Only return fields whose raw None/resolved None state differs.",
    )


def add_pipeline_source_options(parser: argparse.ArgumentParser) -> None:
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--source-file",
        help="Read pycodified pipeline source from this path, or '-' for stdin.",
    )
    source.add_argument(
        "--source-text",
        help="Inline pycodified pipeline source text.",
    )


def pipeline_source_from_args(args: argparse.Namespace) -> str:
    if args.source_text is not None:
        return args.source_text
    return Path(args.source_file).read_text(encoding="utf-8")


def selected_workflow_tool_arguments(
    args: argparse.Namespace,
) -> dict[str, JsonValue]:
    request = UiSelectedPlateWorkflowRequest.from_fields(
        workflow=UiSelectedPlateWorkflowKind(args.workflow),
        require_confirmation=args.require_confirmation,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def ui_request_tool_arguments(
    args: argparse.Namespace,
    request: AgentCliRequest,
    *,
    timeout_ms: int | None,
) -> dict[str, JsonValue]:
    """Add a UI connection envelope to request-owned MCP arguments."""

    arguments = McpToolArguments.from_payload(request.as_tool_arguments())
    arguments["connection"] = ui_connection_arguments(
        args,
        timeout_ms=timeout_ms,
    )
    return arguments


def workflow_operation_receipt_tool_arguments(
    args: argparse.Namespace,
    *,
    operation_id: str,
) -> dict[str, JsonValue]:
    """Project one accepted workflow's declared bridge-receipt request."""

    receipt_request = UiBridgeOperationWaitRequest.from_fields(
        operation_id=operation_id,
        timeout_seconds=min(max(args.poll_timeout_seconds, 0.0), 120.0),
        poll_interval_seconds=min(max(args.poll_interval_seconds, 0.05), 5.0),
    )
    return ui_request_tool_arguments(
        args,
        timeout_ms=args.timeout_ms,
        request=receipt_request,
    )


def state_surface_tool_arguments(
    args: argparse.Namespace,
    *,
    surface_id: str,
    selection_mode: str,
    base_revision_token: str | None = None,
) -> dict[str, JsonValue]:
    request = UiStateSurfaceRequest.from_fields(
        surface_id=surface_id,
        selection_mode=selection_mode,
        base_revision_token=base_revision_token,
    )
    return ui_request_tool_arguments(
        args,
        request,
        timeout_ms=args.timeout_ms,
    )


def mcp_dev_command_key(
    name: str,
    command_spec_type: type,
) -> str | None:
    """Return the declared CLI command key for a dev-client command spec."""
    del name
    declared_command = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "command", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_command, str):
        return declared_command
    declared_capability = next(
        (
            declared
            for _, declared in command_spec_type.own_declarations(
                "capability", (command_spec_type,)
            )
        ),
        None,
    )
    if isinstance(declared_capability, type) and issubclass(
        declared_capability, AgentCapabilityDeclaration
    ):
        return declared_capability.cli_command
    return None
