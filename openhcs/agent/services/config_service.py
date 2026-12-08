"""Config reflection and draft storage for OpenHCS agent integrations."""

from __future__ import annotations

from abc import ABC
from collections.abc import Callable
from dataclasses import is_dataclass
from itertools import count
from typing import (
    ClassVar,
    TypeAlias,
)

from metaclass_registry import AutoRegisterMeta
from openhcs.agent.services.config_patch_coercion import (
    _validate_config_patch_authoring_shape,
    coerce_dataclass_patch_values,
)
from openhcs.agent.services.config_schema_inspection import (
    _config_registry_schemas,
    _dataclass_schema_types,
    _field_schema,
    _function_step_config_field_schema,
    _type_repr,
)
from formbridge.services.parameter_help_service import class_docstring_text

from formbridge.contracts import AgentError
from openhcs.agent.dto.common import RenderedSource, SCHEMA_VERSION
from openhcs.agent.dto.config import (
    ConfigFieldSchema,
    ConfigPatch,
    ConfigRef,
    ConfigSchema,
    ConfigSchemaRequest,
    ConfigTypeSchema,
    ConfigValidationResult,
)
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.core.config.pipeline_config import (
    GlobalPipelineConfig,
    PipelineConfig,
)
from openhcs.core.config.config_document import ConfigDocumentCodec
from openhcs.core.steps.abstract import AbstractStep
from openhcs.core.steps.function_step import FunctionStep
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


class ConfigService:
    """Reflect and create OpenHCS config objects without PyQt dependencies."""

    def __init__(self) -> None:
        self._configs: dict[str, AgentConfig] = {}
        self._counter = count(1)

    def describe_schema(
        self,
        config_type: str,
        path_prefix: str | None = None,
    ) -> ConfigSchema:
        declaration = agent_config_declaration_from_request(config_type)
        normalized_prefix = (
            None
            if path_prefix is None
            else _normalized_schema_path_prefix(path_prefix)
        )
        reflected_fields = declaration.reflected_fields()
        selected_fields = (
            _root_schema_fields(reflected_fields)
            if normalized_prefix is None
            else _selected_schema_fields(reflected_fields, normalized_prefix)
        )
        return ConfigSchema(
            schema_version=SCHEMA_VERSION,
            config_type=declaration.display_name(),
            fields=selected_fields,
            path_prefix=normalized_prefix,
            authoring_path=declaration.authoring_path,
            registries=tuple(_config_registry_schemas(selected_fields)),
            types=_selected_config_type_schemas(
                declaration.reflected_types(),
                selected_fields,
            ),
        )

    def describe_schema_request(self, request: ConfigSchemaRequest) -> ConfigSchema:
        return self.describe_schema(request.config_type, request.path_prefix)

    def create(
        self,
        config_type: str,
        patch: ConfigPatch,
    ) -> ConfigRef:
        cls = self._config_class(config_type)
        return self._store_instance(cls, cls(**_patch_values(cls, patch)))

    def create_default(self, config_type: str) -> ConfigRef:
        cls = self._config_class(config_type)
        return self._store_instance(cls, cls())

    def _store_instance(
        self,
        cls: type[AgentConfig],
        instance: AgentConfig,
    ) -> ConfigRef:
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
        except AgentFacingErrorMixin as exc:
            return ConfigValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                errors=(exc.to_agent_error(),),
            )
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return ConfigValidationResult(
                schema_version=SCHEMA_VERSION,
                valid=False,
                errors=(AgentError.from_exception("config_patch_invalid", exc),),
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
    patch: ConfigPatch,
) -> dict[str, object]:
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


def _normalized_schema_path_prefix(path_prefix: str) -> str | None:
    return path_prefix.strip().strip(".") or None


def _root_schema_fields(
    reflected_fields: tuple[ConfigFieldSchema, ...],
) -> tuple[ConfigFieldSchema, ...]:
    return tuple(
        field
        for field in reflected_fields
        if "." not in field.path and "[]" not in field.path
    )


def _selected_schema_fields(
    reflected_fields: tuple[ConfigFieldSchema, ...],
    path_prefix: str,
) -> tuple[ConfigFieldSchema, ...]:
    selected = tuple(
        field
        for field in reflected_fields
        if field.path == path_prefix
        or field.path.startswith(f"{path_prefix}.")
        or field.path.startswith(f"{path_prefix}[]")
    )
    if not selected:
        raise ValueError(f"Unknown config schema path_prefix: {path_prefix!r}")
    return selected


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
