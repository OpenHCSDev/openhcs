"""Shared DTOs for the headless OpenHCS agent API."""

from __future__ import annotations

from dataclasses import dataclass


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
