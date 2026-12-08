from __future__ import annotations

import json
from collections.abc import Mapping
from dataclasses import fields, is_dataclass
from difflib import get_close_matches
from pathlib import Path
from types import UnionType
from typing import Union, get_args, get_origin, get_type_hints

from metaclass_registry import AutoRegisterMeta
from python_introspect import (
    JsonValue,
    coerce_enum_member,
    declared_annotation_choices,
    declared_enum_type,
    registered_class_from_key,
    resolve_optional,
)

from openhcs.agent.dto.config import ConfigFieldSchema
from openhcs.agent.exceptions import AgentErrorHintAgentFacingErrorMixin
from openhcs.agent.services.config_schema_inspection import (
    _unwrap_annotated,
    _unwrap_registered_nominal_type,
)
from openhcs.core.axes.axis_declarations import AxisFamily, GroupingDeclaration
from openhcs.core.dataset_sources.source import DatasetSourceChoices
from openhcs.core.util.stated_types import is_auto_register_family


class ConfigPatchUnknownFieldError(AgentErrorHintAgentFacingErrorMixin, ValueError):
    """One config-patch key is absent from the selected authoring schema."""

    agent_error_code = "config_patch_unknown_field"

    def __init__(
        self,
        *,
        config_type: str,
        authoring_path: str,
        requested_path: tuple[str, ...],
        candidate_paths: tuple[tuple[str, ...], ...],
    ) -> None:
        requested_field = requested_path[-1]
        path_by_field = {
            candidate_path[-1]: candidate_path for candidate_path in candidate_paths
        }
        closest_fields = get_close_matches(
            requested_field,
            tuple(path_by_field),
            n=3,
            cutoff=0.6,
        )
        suggestion = ""
        if closest_fields:
            suggested_paths = ", ".join(
                _format_config_authoring_path(
                    authoring_path,
                    path_by_field[field_name],
                )
                for field_name in closest_fields
            )
            suggestion = (
                f" Nearest accepted authoring_value_path(s): {suggested_paths}."
            )
        self._agent_error_hint = (
            "Call openhcs_describe_config_schema with "
            f"config_type={config_type!r}, then submit the nested JSON shape from "
            f"its authoring_value_path entries.{suggestion}"
        )
        requested_authoring_path = _format_config_authoring_path(
            authoring_path,
            requested_path,
        )
        super().__init__(
            f"Unknown config patch key at {requested_authoring_path}.",
            path=requested_authoring_path,
        )


def _validate_config_patch_authoring_shape(
    values: Mapping[str, JsonValue],
    *,
    schema_fields: tuple[ConfigFieldSchema, ...],
    config_type: str,
    authoring_path: str,
    parent_path: tuple[str, ...] = (),
) -> None:
    """Validate object keys against the reflected nested authoring paths."""

    schema_paths = tuple(field.authoring_value_path for field in schema_fields)
    candidate_paths = tuple(
        dict.fromkeys(
            path[: len(parent_path) + 1]
            for path in schema_paths
            if len(path) > len(parent_path)
            and path[: len(parent_path)] == parent_path
            and path[len(parent_path)] != "[]"
        )
    )
    candidate_names = frozenset(path[-1] for path in candidate_paths)
    for field_name, value in values.items():
        requested_path = (*parent_path, field_name)
        if field_name not in candidate_names:
            raise ConfigPatchUnknownFieldError(
                config_type=config_type,
                authoring_path=authoring_path,
                requested_path=requested_path,
                candidate_paths=candidate_paths,
            )

        next_segments = tuple(
            dict.fromkeys(
                path[len(requested_path)]
                for path in schema_paths
                if len(path) > len(requested_path)
                and path[: len(requested_path)] == requested_path
            )
        )
        if isinstance(value, Mapping) and any(
            segment != "[]" for segment in next_segments
        ):
            _validate_config_patch_authoring_shape(
                value,
                schema_fields=schema_fields,
                config_type=config_type,
                authoring_path=authoring_path,
                parent_path=requested_path,
            )
        elif isinstance(value, list) and "[]" in next_segments:
            item_path = (*requested_path, "[]")
            for item in value:
                if isinstance(item, Mapping):
                    _validate_config_patch_authoring_shape(
                        item,
                        schema_fields=schema_fields,
                        config_type=config_type,
                        authoring_path=authoring_path,
                        parent_path=item_path,
                    )


def _format_config_authoring_path(
    root: str,
    path: tuple[str, ...],
) -> str:
    return "".join(
        (
            root,
            *(
                "[]" if segment == "[]" else f"[{json.dumps(segment)}]"
                for segment in path
            ),
        )
    )


def coerce_dataclass_patch_values(
    cls: type,
    values: Mapping[str, JsonValue],
) -> dict[str, object]:
    field_by_name = {field.name: field for field in fields(cls)}
    resolved_types = get_type_hints(cls)
    annotated_types = get_type_hints(cls, include_extras=True)
    coerced: dict[str, object] = {}
    for name, value in values.items():
        if name not in field_by_name:
            coerced[name] = value
            continue
        source_choices = (
            DatasetSourceChoices.coerce_optional(
                declared_annotation_choices(annotated_types[name])
            )
            if isinstance(value, str)
            else None
        )
        if source_choices is not None:
            coerced[name] = source_choices.choice_for_label(value)
        else:
            coerced[name] = _coerce_patch_value(
                resolved_types.get(name, field_by_name[name].type),
                value,
            )
    return coerced


def _coerce_patch_value(field_type, value: JsonValue) -> object:
    unwrapped_type = _unwrap_annotated(field_type)
    if value is None:
        return None

    collection_handled, collection_value = _coerce_collection_patch_value(
        unwrapped_type,
        value,
    )
    if collection_handled:
        return collection_value

    dataclass_type = _dataclass_type(unwrapped_type)
    if dataclass_type is not None and isinstance(value, Mapping):
        return dataclass_type(**coerce_dataclass_patch_values(dataclass_type, value))

    enum_type = declared_enum_type(unwrapped_type)
    if enum_type is not None:
        return coerce_enum_member(enum_type, value)

    if isinstance(value, str) and _is_grouping_declaration_type(
        resolve_optional(unwrapped_type)
    ):
        return AxisFamily.active().grouping_named(value)

    family = _registered_family(resolve_optional(unwrapped_type))
    if family is not None and isinstance(value, str):
        return registered_class_from_key(family, value)

    path_type = _unwrap_path_type(unwrapped_type)
    if path_type is not None and isinstance(value, str):
        return path_type(value)

    registered_type = _unwrap_registered_nominal_type(unwrapped_type)
    return value if registered_type is None else registered_type.coerce(value)


def _is_grouping_declaration_type(field_type) -> bool:
    """Whether a field holds an axis or grouping declaration (``type[...]``)."""

    if get_origin(field_type) is not type:
        return False
    (bound,) = get_args(field_type)
    return isinstance(bound, type) and issubclass(bound, GroupingDeclaration)


def _coerce_collection_patch_value(field_type, value: JsonValue) -> tuple[bool, object]:
    field_type = _unwrap_annotated(field_type)
    origin = get_origin(field_type)
    if origin in (Union, UnionType):
        for arg in get_args(field_type):
            if arg is type(None):
                continue
            handled, coerced = _coerce_collection_patch_value(arg, value)
            if handled:
                return True, coerced
        return False, value
    if origin is list and isinstance(value, list):
        item_type = get_args(field_type)[0] if get_args(field_type) else object
        return True, [_coerce_patch_value(item_type, item) for item in value]
    if origin is tuple and isinstance(value, (list, tuple)):
        args = get_args(field_type)
        if len(args) == 2 and args[1] is Ellipsis:
            coerced = tuple(_coerce_patch_value(args[0], item) for item in value)
        elif args and len(args) == len(value):
            coerced = tuple(
                _coerce_patch_value(item_type, item)
                for item_type, item in zip(args, value, strict=True)
            )
        else:
            coerced = tuple(value)
        return True, coerced
    if origin in (set, frozenset) and isinstance(value, (list, tuple, set, frozenset)):
        item_type = get_args(field_type)[0] if get_args(field_type) else object
        coerced = (_coerce_patch_value(item_type, item) for item in value)
        return True, origin(coerced)
    if origin in (dict, Mapping) and isinstance(value, Mapping):
        args = get_args(field_type)
        key_type, item_type = args if len(args) == 2 else (object, object)
        return True, {
            _coerce_patch_value(key_type, key): _coerce_patch_value(item_type, item)
            for key, item in value.items()
        }
    return False, value


def _registered_family(field_type) -> AutoRegisterMeta | None:
    """The family a ``type[Family]`` field holds a member of, if it is registered."""

    if get_origin(field_type) is not type:
        return None
    (bound,) = get_args(field_type)
    return bound if is_auto_register_family(bound) else None


def _dataclass_type(field_type) -> type | None:
    field_type = _unwrap_annotated(field_type)
    if isinstance(field_type, type) and is_dataclass(field_type):
        return field_type
    origin = get_origin(field_type)
    if origin not in (Union, UnionType):
        return None
    for arg in get_args(field_type):
        nested_type = _dataclass_type(arg)
        if nested_type is not None:
            return nested_type
    return None


def _unwrap_path_type(field_type) -> type[Path] | None:
    field_type = _unwrap_annotated(field_type)
    if isinstance(field_type, type) and issubclass(field_type, Path):
        return field_type
    origin = get_origin(field_type)
    if origin not in (Union, UnionType):
        return None
    for member_type in get_args(field_type):
        path_type = _unwrap_path_type(member_type)
        if path_type is not None:
            return path_type
    return None
