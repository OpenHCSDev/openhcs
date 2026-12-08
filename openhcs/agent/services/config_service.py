"""Config reflection and draft storage for OpenHCS agent integrations."""

from __future__ import annotations

import inspect
import json
from abc import ABC, abstractmethod
from collections.abc import Callable, Iterator, Mapping
from dataclasses import MISSING, dataclass, fields, is_dataclass
from difflib import get_close_matches
from enum import Enum
from itertools import count
from pathlib import Path
from types import UnionType
from typing import (
    Annotated,
    ClassVar,
    TypeAlias,
    Union,
    get_args,
    get_origin,
    get_type_hints,
)

from metaclass_registry import AutoRegisterMeta
from objectstate import get_base_type_for_lazy
from formbridge.services.parameter_help_service import (
    class_docstring_text,
    dataclass_parameter_descriptions,
    parameter_description_from_target,
)
from python_introspect import (
    declared_annotation_choices,
    JsonValue,
    coerce_enum_member,
    declared_enum_type,
    enum_input_values,
    registered_class_from_key,
    resolve_optional,
)

from formbridge.contracts import AgentError
from openhcs.agent.dto.common import RenderedSource, SCHEMA_VERSION
from openhcs.agent.dto.config import (
    ConfigFieldSchema,
    ConfigPatch,
    ConfigRegisteredType,
    ConfigRef,
    ConfigRegistrySchema,
    ConfigSchema,
    ConfigSchemaRequest,
    ConfigTypeSchema,
    ConfigValidationResult,
)
from openhcs.agent.exceptions import (
    AgentErrorHintAgentFacingErrorMixin,
    AgentFacingErrorMixin,
)
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.config.pipeline_config import (
    GlobalPipelineConfig,
    PipelineConfig,
    StreamingConfig,
)
from openhcs.core.config.config_document import ConfigDocumentCodec
from openhcs.core.dataset_sources.source import DatasetSourceChoices
from openhcs.core.steps.abstract import AbstractStep
from openhcs.core.steps.function_step import FunctionStep
from openhcs.core.axes.axis_declarations import AxisFamily, GroupingDeclaration
from openhcs.pyqt_gui.config import UIConfig

AgentConfig: TypeAlias = GlobalPipelineConfig | PipelineConfig


class AgentConfigDeclaration(ABC, metaclass=AutoRegisterMeta):
    """Typed agent-facing declaration for one owner-derived authoring schema."""

    __registry_key__ = "config_name"
    __skip_if_no_key__ = True

    config_name: ClassVar[str | None] = None
    config_type: ClassVar[type | None] = None
    config_type_loader: ClassVar[Callable[[], type] | None] = None
    aliases: ClassVar[tuple[str, ...]] = ()
    authoring_path: ClassVar[str] = "ConfigPatch.values"
    draftable: ClassVar[bool] = True

    @classmethod
    def declared_config_type(cls) -> type:
        """Return the config owner, loading an optional UI boundary lazily."""

        if cls.config_type is not None:
            return cls.config_type
        if cls.config_type_loader is None:
            raise TypeError(f"{cls.__name__} does not declare a config type")
        return cls.config_type_loader()

    @classmethod
    def accepted_names(cls) -> tuple[str, ...]:
        config_type = cls.declared_config_type()
        return tuple(
            dict.fromkeys(
                (
                    config_type.__name__,
                    config_type.__name__.casefold(),
                    *cls.aliases,
                )
            )
        )

    @classmethod
    def matches(cls, requested: str) -> bool:
        normalized = requested.casefold()
        return any(alias.casefold() == normalized for alias in cls.accepted_names())

    @classmethod
    def display_name(cls) -> str:
        return cls.declared_config_type().__name__

    @classmethod
    def reflected_fields(cls) -> tuple[ConfigFieldSchema, ...]:
        return _field_schema(cls.declared_config_type())

    @classmethod
    def reflected_types(cls) -> tuple[type, ...]:
        return _dataclass_schema_types(cls.declared_config_type())

    @classmethod
    def answer_draftable(cls) -> tuple[type[AgentConfigDeclaration], ...]:
        """Answer draftable branch on openhcs.agent.services.config_service.AgentConfigDeclaration."""
        return (cls,)


class GlobalPipelineAgentConfigDeclaration(AgentConfigDeclaration):
    config_name = GlobalPipelineConfig.__name__
    config_type = GlobalPipelineConfig
    aliases = ("global",)


class PipelineAgentConfigDeclaration(AgentConfigDeclaration):
    config_name = PipelineConfig.__name__
    config_type = PipelineConfig
    aliases = ("pipeline",)


class AnswerDraftableAgentConfigDeclaration(AgentConfigDeclaration):
    """Shared answer_draftable override beneath AgentConfigDeclaration."""

    draftable = False

    @classmethod
    def answer_draftable(cls) -> tuple[type[AgentConfigDeclaration], ...]:
        return ()


class FunctionStepAgentConfigDeclaration(AnswerDraftableAgentConfigDeclaration):
    """Project step config keys directly from the FunctionStep base signature."""

    config_name = FunctionStep.__name__
    config_type = FunctionStep
    aliases = ("step", "function_step")
    authoring_path = "FunctionStepAddRequest.step_config_overrides"

    @classmethod
    def reflected_fields(cls) -> tuple[ConfigFieldSchema, ...]:
        return _function_step_config_field_schema()

    @classmethod
    def reflected_types(cls) -> tuple[type, ...]:
        return tuple(
            dict.fromkeys(
                (
                    AbstractStep,
                    *(
                        schema_type
                        for config_type in AbstractStep.config_classes_by_field_name().values()
                        for schema_type in _dataclass_schema_types(config_type)
                    ),
                )
            )
        )


def _ui_config_type() -> type:
    """Load the Qt-free UI declaration only when its schema is requested."""


    return UIConfig


class UiAgentConfigDeclaration(AnswerDraftableAgentConfigDeclaration):
    """Expose UIConfig for help/reference without making it a draft config."""

    config_name = "UIConfig"
    config_type_loader = _ui_config_type
    aliases = ("ui", "ui_config")
    authoring_path = "ObjectState[openhcs.pyqt_gui.config.UIConfig]"


def agent_config_declarations() -> tuple[type[AgentConfigDeclaration], ...]:
    return tuple(AgentConfigDeclaration.__registry__.values())


def agent_config_class_from_request(config_type: str) -> type[AgentConfig]:
    declarations = tuple(_item for declaration in agent_config_declarations() for _item in declaration.answer_draftable())
    for declaration in declarations:
        if declaration.matches(config_type):
            return declaration.declared_config_type()
    accepted = ", ".join(declaration.display_name() for declaration in declarations)
    aliases = ", ".join(
        alias
        for declaration in declarations
        for alias in declaration.accepted_names()
        if alias != declaration.display_name()
    )
    raise ValueError(
        f"config_type must be one of: {accepted}; accepted aliases: {aliases}"
    )


def agent_config_declaration_from_request(
    config_type: str,
) -> type[AgentConfigDeclaration]:
    declarations = agent_config_declarations()
    for declaration in declarations:
        if declaration.matches(config_type):
            return declaration
    accepted = ", ".join(
        alias for declaration in declarations for alias in declaration.accepted_names()
    )
    raise ValueError(f"config_type must select a declared schema: {accepted}")


class PathPrefixPresence(ABC):
    """Presence family for path_prefix in ConfigService.describe_schema."""

    def for_path_prefix_describe_schema(self) -> str | None:
        """Apply path_prefix presence in ConfigService.describe_schema."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> PathPrefixPresence:
        return AbsentPathPrefixPresence() if value is None else HeldPathPrefixPresence(value)


@dataclass(frozen=True)
class AbsentPathPrefixPresence(PathPrefixPresence):
    """Absent `PathPrefixPresence` carrying no value."""


@dataclass(frozen=True)
class HeldPathPrefixPresence(PathPrefixPresence):
    """Held `PathPrefixPresence` carrying its present value."""

    value: str

    def for_path_prefix_describe_schema(self) -> str | None:
        normalized = self.value.strip().strip('.')
        if not normalized:
            return None
        return normalized


class ConfigService:
    """Reflect and create OpenHCS config objects without PyQt dependencies."""

    def __init__(self) -> None:
        self._configs: dict[str, AgentConfig] = {}
        self._counter = count(1)

    def describe_schema(
        self,
        config_type: str,
        path_prefix: PathPrefixPresence = AbsentPathPrefixPresence(),
    ) -> ConfigSchema:
        declaration = agent_config_declaration_from_request(config_type)
        normalized_prefix = _normalized_schema_path_prefix(path_prefix)
        reflected_fields = declaration.reflected_fields()
        selected_fields = _selected_schema_fields(
            reflected_fields,
            PathPrefixPresence2.from_optional(normalized_prefix),
        )
        return ConfigSchema(
            schema_version=SCHEMA_VERSION,
            config_type=declaration.display_name(),
            fields=selected_fields,
            path_prefix=normalized_prefix,
            authoring_path=declaration.authoring_path,
            registries=_config_registry_schemas(selected_fields),
            types=_selected_config_type_schemas(
                declaration.reflected_types(),
                selected_fields,
            ),
        )

    def describe_schema_request(self, request: ConfigSchemaRequest) -> ConfigSchema:
        return self.describe_schema(request.config_type, PathPrefixPresence.from_optional(request.path_prefix))

    def create(
        self,
        config_type: str,
        patch: ConfigPatch | None = None,
    ) -> ConfigRef:
        cls = self._config_class(config_type)
        values = _patch_values(cls, patch)
        instance = cls(**values)
        config_id = f"config-{next(self._counter)}"
        self._configs[config_id] = instance
        return ConfigRef(
            config_id=config_id,
            config_type=cls.__name__,
            uri=f"openhcs://configs/{config_id}",
        )

    def validate_patch(
        self,
        config_type: str,
        patch: ConfigPatch,
    ) -> ConfigValidationResult:
        try:
            config_ref = self.create(config_type, patch)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            error = (
                exc.to_agent_error()
                if isinstance(exc, AgentFacingErrorMixin)
                else AgentError.from_exception("config_patch_invalid", exc)
            )
            return ConfigValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                errors=(error,),
            )
        return ConfigValidationResult(
            schema_version=SCHEMA_VERSION,
            valid=True,
            config_ref=config_ref,
        )

    def resolve_ref(self, config_ref: ConfigRef | str) -> AgentConfig:
        config_id = (
            config_ref.config_id if isinstance(config_ref, ConfigRef) else config_ref
        )
        try:
            return self._configs[config_id]
        except KeyError as exc:
            raise KeyError(f"Unknown OpenHCS config_id: {config_id}") from exc

    def render_source(
        self,
        config_ref: ConfigRef | str,
        *,
        clean: bool = True,
    ) -> RenderedSource:
        instance = self.resolve_ref(config_ref)
        return RenderedSource(
            schema_version=SCHEMA_VERSION,
            title=f"{type(instance).__name__} source",
            source=ConfigDocumentCodec.render(
                instance,
                expected_config_type=type(instance),
                clean_mode=clean,
            ),
        )

    def _config_class(self, config_type: str) -> type[AgentConfig]:
        return agent_config_class_from_request(config_type)


def _patch_values(
    cls: type[AgentConfig],
    patch: ConfigPatch | None,
) -> dict[str, object]:
    if patch is None:
        return {}
    if not is_dataclass(cls):
        return dict(patch.values)
    authoring_path = f"{ConfigPatch.__name__}.{ConfigPatch.values.__name__}"
    _validate_config_patch_authoring_shape(
        patch.values,
        schema_fields=_field_schema(cls),
        config_type=cls.__name__,
        authoring_path=authoring_path,
    )
    return coerce_dataclass_patch_values(cls, patch.values)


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
    return {
        name: (
            _coerce_choice_label(annotated_types[name], value)
            if name in field_by_name
            and isinstance(value, str)
            and isinstance(
                declared_annotation_choices(annotated_types[name]),
                DatasetSourceChoices,
            )
            else _coerce_patch_value(
                resolved_types.get(name, field_by_name[name].type),
                value,
            )
            if name in field_by_name
            else value
        )
        for name, value in values.items()
    }


def _coerce_choice_label(field_type, label: str) -> object:
    """Decode a choice field's boundary label through its declared choices."""
    return declared_annotation_choices(field_type).choice_for_label(label)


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
    if registered_type is not None:
        return registered_type.coerce(value)

    return value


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
    return bound if isinstance(bound, AutoRegisterMeta) else None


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


def _unwrap_annotated(field_type):
    if get_origin(field_type) is Annotated:
        return get_args(field_type)[0]
    return field_type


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


def _normalized_schema_path_prefix(path_prefix: PathPrefixPresence) -> str | None:
    return path_prefix.for_path_prefix_describe_schema()


class PathPrefixPresence2(ABC):
    """Presence family for path_prefix in _selected_schema_fields."""

    @abstractmethod
    def for_path_prefix_selected_schema_fields(self, reflected_fields: tuple[ConfigFieldSchema, ...]) -> tuple[ConfigFieldSchema, ...]:
        """Apply path_prefix presence in _selected_schema_fields."""
        ...

    @classmethod
    def from_optional(cls, value: object) -> PathPrefixPresence2:
        return AbsentPathPrefixPresence2() if value is None else HeldPathPrefixPresence2(value)


@dataclass(frozen=True)
class AbsentPathPrefixPresence2(PathPrefixPresence2):
    """Absent `PathPrefixPresence2` carrying no value."""

    def for_path_prefix_selected_schema_fields(self, reflected_fields: tuple[ConfigFieldSchema, ...]) -> tuple[ConfigFieldSchema, ...]:
        return tuple((field for field in reflected_fields if '.' not in field.path and '[]' not in field.path))


@dataclass(frozen=True)
class HeldPathPrefixPresence2(PathPrefixPresence2):
    """Held `PathPrefixPresence2` carrying its present value."""

    value: str

    def for_path_prefix_selected_schema_fields(self, reflected_fields: tuple[ConfigFieldSchema, ...]) -> tuple[ConfigFieldSchema, ...]:
        selected = tuple((field for field in reflected_fields if field.path == self.value or field.path.startswith(f'{self.value}.') or field.path.startswith(f'{self.value}[]')))
        if not selected:
            raise ValueError(f'Unknown config schema path_prefix: {self.value!r}')
        return selected


def _selected_schema_fields(
    reflected_fields: tuple[ConfigFieldSchema, ...],
    path_prefix: PathPrefixPresence2,
) -> tuple[ConfigFieldSchema, ...]:
    return path_prefix.for_path_prefix_selected_schema_fields(reflected_fields)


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


def _selected_config_type_schemas(
    schema_types: tuple[type, ...],
    selected_fields: tuple[ConfigFieldSchema, ...],
) -> tuple[ConfigTypeSchema, ...]:
    selected_type_names = {
        type_name
        for field in selected_fields
        for type_name in (field.declaring_type, field.value_type_repr)
        if type_name is not None
    }
    return tuple(
        ConfigTypeSchema(
            type_repr=_type_repr(schema_type),
            description=class_docstring_text(schema_type),
            base_types=tuple(
                _type_repr(base_type)
                for base_type in schema_type.__bases__
                if base_type is not object
            ),
        )
        for schema_type in schema_types
        if _type_repr(schema_type) in selected_type_names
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


class ConfigRegistrySchemasResult(ABC):
    """Presence family returned by _config_registry_schemas."""

    def __iter__(self) -> Iterator[ConfigRegistrySchema]:
        return iter(())


@dataclass(frozen=True)
class AbsentConfigRegistrySchemasResult(ConfigRegistrySchemasResult):
    """Absent `ConfigRegistrySchemasResult` carrying no value."""


@dataclass(frozen=True)
class HeldConfigRegistrySchemasResult(ConfigRegistrySchemasResult):
    """Held `ConfigRegistrySchemasResult` carrying its present value."""

    value: ConfigRegistrySchema

    def __iter__(self) -> Iterator[ConfigRegistrySchema]:
        yield self.value


def _config_registry_schemas(
    selected_fields: tuple[ConfigFieldSchema, ...],
) -> ConfigRegistrySchemasResult:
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
        return AbsentConfigRegistrySchemasResult()
    return HeldConfigRegistrySchemasResult(ConfigRegistrySchema(
            owner_type=_type_repr(StreamingConfig),
            registered_types=registered_types,
        ))
