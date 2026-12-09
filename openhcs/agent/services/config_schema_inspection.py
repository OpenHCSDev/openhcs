from __future__ import annotations

import inspect
from collections.abc import Mapping
from dataclasses import MISSING, fields, is_dataclass
from enum import Enum
from pathlib import Path
from typing import get_type_hints

from python_introspect import enum_input_values

from formbridge.services.parameter_help_service import (
    dataclass_parameter_descriptions,
    parameter_description_from_target,
)
from openhcs.agent.dto.config import ConfigFieldSchema
from openhcs.agent.services.config_schema_types import (
    _lazy_base_type,
    _nested_dataclass_types,
    _registered_type_values,
    _type_repr,
)
from openhcs.core.steps.abstract import AbstractStep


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
