from __future__ import annotations

import inspect
from collections.abc import Iterator, Mapping
from dataclasses import MISSING, fields, is_dataclass
from enum import Enum
from pathlib import Path
from types import UnionType
from typing import Annotated, Union, get_args, get_origin, get_type_hints

from objectstate import get_base_type_for_lazy
from python_introspect import enum_input_values

from formbridge.services.parameter_help_service import (
    dataclass_parameter_descriptions,
    parameter_description_from_target,
)
from openhcs.agent.dto.config import (
    ConfigFieldSchema,
    ConfigRegisteredType,
    ConfigRegistrySchema,
)
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.config.pipeline_config import StreamingConfig
from openhcs.core.steps.abstract import AbstractStep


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


def _field_schema(cls: type) -> tuple[ConfigFieldSchema, ...]:
    if not is_dataclass(cls):
        raise TypeError(f"{cls.__name__} is not a dataclass config type")
    return _field_schema_tree(
        cls,
        path_prefix="",
        authoring_path_prefix=(),
        ancestors=(),
        inherited_from_lazy_scope=False,
    )


def _function_step_config_field_schema() -> tuple[ConfigFieldSchema, ...]:
    """Reflect step override keys without copying AbstractStep's parameters."""

    signature = inspect.signature(AbstractStep.__init__)
    direct_fields: list[ConfigFieldSchema] = []
    nested_fields: list[ConfigFieldSchema] = []
    for (
        field_name,
        declared_type,
    ) in AbstractStep.config_classes_by_field_name().items():
        parameter = signature.parameters[field_name]
        source_type = _lazy_base_type(declared_type) or declared_type
        direct_fields.append(
            ConfigFieldSchema(
                path=field_name,
                authoring_value_path=(field_name,),
                type_repr=_type_repr(declared_type),
                value_type_repr=_type_repr(source_type),
                default_repr=_parameter_default_repr(parameter),
                required=parameter.default is inspect.Parameter.empty,
                description=parameter_description_from_target(
                    AbstractStep.__init__,
                    field_name,
                ),
                lazy=_lazy_base_type(declared_type) is not None,
                declaring_type=_type_repr(AbstractStep),
                default_origin=(
                    None
                    if parameter.default is inspect.Parameter.empty
                    else "parameter_default"
                ),
                nested_schema_path=field_name,
            )
        )
        nested_fields.extend(
            _field_schema_tree(
                source_type,
                path_prefix=f"{field_name}.",
                authoring_path_prefix=(field_name,),
                ancestors=(AbstractStep,),
                inherited_from_lazy_scope=True,
            )
        )
    return tuple((*direct_fields, *nested_fields))


def _field_schema_tree(
    cls: type,
    *,
    path_prefix: str,
    authoring_path_prefix: tuple[str, ...],
    ancestors: tuple[type, ...],
    inherited_from_lazy_scope: bool,
) -> tuple[ConfigFieldSchema, ...]:
    """Reflect one dataclass tree without maintaining a parallel config catalog."""
    field_descriptions = dataclass_parameter_descriptions(cls)
    try:
        resolved_types = get_type_hints(cls)
        declared_types = get_type_hints(cls, include_extras=True)
    except (NameError, TypeError):
        resolved_types = {}
        declared_types = {}
    direct_fields: list[ConfigFieldSchema] = []
    nested_fields: list[ConfigFieldSchema] = []
    next_ancestors = (*ancestors, cls)
    for config_field in fields(cls):
        field_type = resolved_types.get(config_field.name, config_field.type)
        field_path = f"{path_prefix}{config_field.name}"
        authoring_value_path = (*authoring_path_prefix, config_field.name)
        direct_fields.append(
            _schema_for_field(
                config_field,
                field_descriptions,
                declaring_cls=cls,
                field_type=field_type,
                declared_type=declared_types.get(config_field.name, field_type),
                field_path=field_path,
                authoring_value_path=authoring_value_path,
                inheritable=inherited_from_lazy_scope,
            )
        )
        for path_suffix, nested_type in _nested_dataclass_types(field_type):
            if nested_type in next_ancestors:
                continue
            nested_fields.extend(
                _field_schema_tree(
                    nested_type,
                    path_prefix=f"{field_path}{''.join(path_suffix)}.",
                    authoring_path_prefix=(
                        *authoring_value_path,
                        *path_suffix,
                    ),
                    ancestors=next_ancestors,
                    inherited_from_lazy_scope=(
                        inherited_from_lazy_scope
                        or _lazy_base_type(field_type) is not None
                    ),
                )
            )
    return tuple((*direct_fields, *nested_fields))


def _schema_for_field(
    field,
    field_descriptions: Mapping[str, str],
    *,
    declaring_cls: type,
    field_type=None,
    declared_type=None,
    field_path: str | None = None,
    authoring_value_path: tuple[str, ...] | None = None,
    inheritable: bool = False,
) -> ConfigFieldSchema:
    field_type = field.type if field_type is None else field_type
    lazy_base = _lazy_base_type(field_type)
    source_type = lazy_base or field_type
    nested_types = _nested_dataclass_types(field_type)
    ui_hidden = False
    if "ui_hidden" in field.metadata:
        ui_hidden = bool(field.metadata["ui_hidden"])
    default_repr, default_origin = _default_schema(field)
    return ConfigFieldSchema(
        path=field.name if field_path is None else field_path,
        authoring_value_path=(
            (field.name,) if authoring_value_path is None else authoring_value_path
        ),
        type_repr=_type_repr(field_type),
        value_type_repr=_type_repr(source_type),
        default_repr=default_repr,
        required=_is_required(field),
        description=field_descriptions.get(field.name),
        enum_values=enum_input_values(
            source_type if declared_type is None else declared_type
        ),
        registry_values=_registered_type_values(source_type),
        ui_hidden=ui_hidden,
        lazy=lazy_base is not None,
        inheritable=(
            inheritable
            or "_inherited_default" in field.metadata
            or "_inherited_default_factory" in field.metadata
        ),
        declaring_type=_type_repr(_field_declaring_type(declaring_cls, field.name)),
        default_origin=default_origin,
        nested_schema_path=(
            (field.name if field_path is None else field_path) if nested_types else None
        ),
    )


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


def _default_schema(field) -> tuple[str | None, str | None]:
    inherited_default = field.metadata.get("_inherited_default", MISSING)
    inherited_factory = field.metadata.get("_inherited_default_factory", MISSING)
    if inherited_default is not MISSING:
        return _default_value_repr(inherited_default), "inherited_default"
    if inherited_factory is not MISSING:
        return _factory_default_repr(inherited_factory), "inherited_factory"
    if field.default is not MISSING:
        return _default_value_repr(field.default), "field_default"
    if field.default_factory is not MISSING:
        return _factory_default_repr(field.default_factory), "default_factory"
    return None, None


def _factory_default_repr(factory) -> str:
    """Return the value produced by a dataclass field's zero-argument factory."""

    return _default_value_repr(factory())


def _default_value_repr(value: object) -> str:
    """Render one declared default without leaking implementation-only factories."""

    if is_dataclass(value):
        return f"{_type_repr(type(value))}()"
    if isinstance(value, Enum):
        return f"{type(value).__name__}.{value.name}"
    if isinstance(value, Path):
        return f"Path({str(value)!r})"
    return repr(value)


def _parameter_default_repr(parameter: inspect.Parameter) -> str | None:
    value = parameter.default
    if value is inspect.Parameter.empty:
        return None
    return _default_value_repr(value)


def _field_declaring_type(cls: type, field_name: str) -> type:
    source_cls = _lazy_base_type(cls) or cls
    inherited_metadata = frozenset(("_inherited_default", "_inherited_default_factory"))
    fallback = source_cls
    for candidate in source_cls.__mro__:
        if field_name not in candidate.__dict__.get("__annotations__", {}):
            continue
        fallback = candidate
        if not is_dataclass(candidate):
            continue
        candidate_field = next(
            (item for item in fields(candidate) if item.name == field_name),
            None,
        )
        if candidate_field is None:
            continue
        if not inherited_metadata.intersection(candidate_field.metadata):
            return candidate
    return fallback


def _is_required(field) -> bool:
    return field.default is MISSING and field.default_factory is MISSING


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
