from __future__ import annotations

from abc import ABC
from collections.abc import Callable
from typing import ClassVar, TypeAlias

from metaclass_registry import AutoRegisterMeta

from openhcs.agent.dto.config import ConfigFieldSchema
from openhcs.agent.services.config_schema_inspection import (
    _field_schema,
    _function_step_config_field_schema,
)
from openhcs.agent.services.config_schema_types import _dataclass_schema_types
from openhcs.core.config.pipeline_config import GlobalPipelineConfig, PipelineConfig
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
