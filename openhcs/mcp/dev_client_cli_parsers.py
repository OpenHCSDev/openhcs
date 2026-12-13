from __future__ import annotations

import argparse
import inspect
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import is_dataclass
from pathlib import Path
from typing import cast, get_type_hints

from arraypipe.axes.axis_declarations import AxisFamily
from arraypipe.axes.component_filters import ComponentFilters
from arraypipe.mcp.dev_client_call_models import McpDevCliUsageError
from python_introspect import (
    JsonObject,
    JsonValue,
    is_enum_type,
    optional_member_type,
    signature_analysis_target,
)

from formbridge.bridge.dto import (
    AllFields,
    DefaultDiffFields,
    DirtyFields,
    InheritedFields,
    RawResolvedFields,
    SemanticFields,
    UiObjectStateFieldFilter,
)
from openhcs.domains.microscopy.plate.plate_file_inventory import (
    AllFileSelection,
    PlateFileSelection,
)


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


def plate_file_stream_kind_default(
    request_type: type,
    file_paths: Sequence[str],
) -> type[PlateFileSelection]:
    """Resolve the CLI stream-kind default through the request DTO."""
    if file_paths:
        return AllFileSelection
    return request_field_parameter(request_type, "kind").default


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


REPEATED_ARGUMENT_ACTIONS = frozenset({"append", "extend"})
"""argparse actions that accumulate onto their default."""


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
    if kwargs.get("action") in REPEATED_ARGUMENT_ACTIONS:
        # argparse appends onto a default list, so a repeated option starts absent
        # and the request factory's own default applies when it is never given.
        kwargs.setdefault("default", argparse.SUPPRESS)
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


def require_json_object_payload(value: JsonValue) -> JsonObject:
    """Require a top-level JSON object after shared agent serialization."""
    if not isinstance(value, Mapping):
        raise TypeError(
            "MCP dev-client responses must serialize to a JSON object; "
            f"received {type(value).__name__}."
        )
    return cast(JsonObject, value)


def parse_axis_indices(
    value: str,
) -> tuple[int, ...] | dict[str, int]:
    if not value.strip():
        return ()
    parts = tuple(
        part.strip()
        for part in value.replace("/", ",").split(",")
        if part.strip()
    )
    if any("=" in part for part in parts):
        if not all("=" in part for part in parts):
            raise McpDevCliUsageError(
                "Viewer axis indices must be all positional integers or all NAME=INDEX assignments."
            )
        return parse_navigation_axis_indices(parts)
    try:
        return tuple(int(part.strip()) for part in value.split(",") if part.strip())
    except ValueError as exc:
        raise McpDevCliUsageError(
            "Viewer axis indices must be comma-separated integers."
        ) from exc


def axis_indices_tool_argument(
    args: argparse.Namespace,
) -> list[int] | dict[str, int] | None:
    parsed = axis_indices_wire_argument(args)
    if isinstance(parsed, tuple):
        return list(parsed)
    return parsed


def axis_indices_wire_argument(
    args: argparse.Namespace,
) -> tuple[int, ...] | dict[str, int] | None:
    raw_value: str | None = args.axis_indices
    parsed = None if raw_value is None else parse_axis_indices(raw_value)
    semantic_indices = parse_navigation_axis_indices(args.axis_index)
    if isinstance(parsed, tuple) and semantic_indices:
        raise McpDevCliUsageError(
            "Cannot combine positional --axis-indices with semantic --axis-index assignments."
        )
    if isinstance(parsed, dict):
        return {**parsed, **semantic_indices}
    if semantic_indices:
        return semantic_indices
    return parsed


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
