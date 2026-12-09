from __future__ import annotations

from collections.abc import Iterator
from dataclasses import fields, is_dataclass
from types import UnionType
from typing import Annotated, Union, get_args, get_origin, get_type_hints

from objectstate import get_base_type_for_lazy

from openhcs.agent.dto.config import (
    ConfigFieldSchema,
    ConfigRegisteredType,
    ConfigRegistrySchema,
)
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.config.streaming_config_base import StreamingConfig


def _unwrap_annotated(field_type):
    if get_origin(field_type) is Annotated:
        return get_args(field_type)[0]
    return field_type


def _unwrap_registered_nominal_type(field_type) -> type[ArtifactType] | None:
    field_type = _unwrap_annotated(field_type)
    if get_origin(field_type) is not type:
        return None
    type_args = get_args(field_type)
    if len(type_args) != 1:
        return None
    nominal_root = type_args[0]
    if isinstance(nominal_root, type) and issubclass(nominal_root, ArtifactType):
        return nominal_root
    return None


def _nested_dataclass_types(
    field_type,
) -> tuple[tuple[tuple[str, ...], type], ...]:
    """Return dataclass nodes reachable through one config field annotation."""
    field_type = _unwrap_annotated(field_type)
    lazy_base = _lazy_base_type(field_type)
    if lazy_base is not None:
        return (((), lazy_base),)
    if isinstance(field_type, type) and is_dataclass(field_type):
        return (((), field_type),)
    origin = get_origin(field_type)
    if origin in (Union, UnionType):
        return tuple(
            dict.fromkeys(
                nested
                for member_type in get_args(field_type)
                if member_type is not type(None)
                for nested in _nested_dataclass_types(member_type)
            )
        )
    if origin in (list, tuple, set, frozenset):
        item_types = get_args(field_type)
        if len(item_types) == 2 and item_types[1] is Ellipsis:
            item_types = item_types[:1]
        return tuple(
            dict.fromkeys(
                (("[]", *path_suffix), nested_type)
                for item_type in item_types
                for path_suffix, nested_type in _nested_dataclass_types(item_type)
            )
        )
    return ()


def _dataclass_schema_types(
    cls: type,
    *,
    ancestors: tuple[type, ...] = (),
) -> tuple[type, ...]:
    source_cls = _lazy_base_type(cls) or cls
    if source_cls in ancestors or not is_dataclass(source_cls):
        return ()
    next_ancestors = (*ancestors, source_cls)
    try:
        resolved_types = get_type_hints(source_cls)
    except (NameError, TypeError):
        resolved_types = {}
    nested_types = tuple(
        nested_type
        for config_field in fields(source_cls)
        for _, nested_type in _nested_dataclass_types(
            resolved_types.get(config_field.name, config_field.type)
        )
    )
    dataclass_bases = tuple(
        candidate
        for candidate in source_cls.__mro__[1:]
        if candidate is not object and is_dataclass(candidate)
    )
    return tuple(
        dict.fromkeys(
            (
                source_cls,
                *dataclass_bases,
                *(
                    schema_type
                    for nested_type in nested_types
                    for schema_type in _dataclass_schema_types(
                        nested_type,
                        ancestors=next_ancestors,
                    )
                ),
            )
        )
    )


def _lazy_base_type(field_type) -> type | None:
    if not isinstance(field_type, type):
        return None
    return get_base_type_for_lazy(field_type)


def _type_repr(field_type) -> str:
    if isinstance(field_type, type):
        return f"{field_type.__module__}.{field_type.__qualname__}"
    return str(field_type)


def _registered_type_values(field_type) -> tuple[str, ...]:
    nominal_root = _unwrap_registered_nominal_type(field_type)
    if nominal_root is None:
        return ()
    return tuple(str(key) for key in nominal_root.__registry__)


def _config_registry_schemas(
    selected_fields: tuple[ConfigFieldSchema, ...],
) -> Iterator[ConfigRegistrySchema]:
    registered_types = tuple(
        ConfigRegisteredType(
            key=config_key,
            type_repr=_type_repr(StreamingConfig.config_type_for_key(config_key)),
        )
        for config_key in StreamingConfig.supported_config_keys()
    )
    registered_type_names = {
        type_name
        for config_key in StreamingConfig.supported_config_keys()
        for registered_config_type in (StreamingConfig.config_type_for_key(config_key),)
        for type_name in (
            _type_repr(registered_config_type),
            _type_repr(
                _lazy_base_type(registered_config_type) or registered_config_type
            ),
        )
    }
    if not any(
        field.value_type_repr in registered_type_names for field in selected_fields
    ):
        return
    yield ConfigRegistrySchema(
        owner_type=_type_repr(StreamingConfig),
        registered_types=registered_types,
    )
