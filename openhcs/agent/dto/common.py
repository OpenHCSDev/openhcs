"""Shared DTOs for the headless OpenHCS agent API."""

from __future__ import annotations

from dataclasses import dataclass

from formbridge.contracts import AgentCliRequest


SCHEMA_VERSION = "openhcs.agent.v1"


@dataclass(frozen=True, slots=True)
class RenderedSource:
    schema_version: str
    title: str
    source: str
    mime_type: str = "text/x-python"


@dataclass(frozen=True, kw_only=True)
class ImageSampleWindowFields:
    """Shared spatial sample window bounds and element cap across plate/viewer DTOs."""

    y: int = 0
    x: int = 0
    height: int = 32
    width: int = 32
    max_array_elements: int = 4096


@dataclass(frozen=True, kw_only=True)
class DescriptionFields:
    """Shared optional description field for agent DTOs."""

    description: str | None = None


@dataclass(frozen=True, kw_only=True)
class NamedDescriptionFields(DescriptionFields):
    """Shared name and optional description fields for agent DTOs."""

    name: str


@dataclass(frozen=True, kw_only=True)
class StepDescriptionPauseFields(DescriptionFields):
    """Shared optional description and debug-pause toggle for step DTOs."""

    debug_pause: bool = False


@dataclass(frozen=True, kw_only=True)
class NamedStepDescriptorFields(NamedDescriptionFields, StepDescriptionPauseFields):
    """Shared name, description, and debug-pause toggle for declared pipeline steps."""


@dataclass(frozen=True, kw_only=True)
class EnabledStepOptionsFields(StepDescriptionPauseFields):
    """Shared enabled flag alongside description and debug-pause options."""

    enabled: bool = True


class FromCliFieldsAgentCliRequest(AgentCliRequest):
    """Agent CLI request whose CLI constructor is ``from_cli_fields``."""

    @classmethod
    def agent_cli_factory(cls):
        return cls.from_cli_fields
