"""Canonical runtime identifier normalization."""

from __future__ import annotations

import re
from abc import ABC
from dataclasses import dataclass
from functools import lru_cache

_IDENTIFIER_INITIALISM_BOUNDARY_RE = re.compile(r"([A-Z]+)([A-Z][a-z])")
_IDENTIFIER_LOWER_UPPER_BOUNDARY_RE = re.compile(r"([a-z0-9])([A-Z])")
_IDENTIFIER_ALPHA_NUMBER_BOUNDARY_RE = re.compile(r"([A-Za-z])([0-9])")
_IDENTIFIER_NUMBER_ALPHA_BOUNDARY_RE = re.compile(r"([0-9])([A-Za-z])")
_IDENTIFIER_NON_ALNUM_RE = re.compile(r"[^A-Za-z0-9]+")


def normalize_runtime_identifier(value: object) -> str:
    """Return OpenHCS' canonical identifier token for runtime comparison."""
    return _normalize_identifier_text(str(value).strip())


class SourceNamePresence2(ABC):
    """Presence family for source_name in normalize_runtime_source_name."""

    def for_source_name_normalize_runtime_source_name(self) -> str | None:
        """Apply source_name presence in normalize_runtime_source_name."""
        pass

    @classmethod
    def from_optional(cls, value: str | None) -> SourceNamePresence2:
        return AbsentSourceNamePresence2() if value is None else HeldSourceNamePresence2(value)


@dataclass(frozen=True)
class AbsentSourceNamePresence2(SourceNamePresence2):
    """Absent `SourceNamePresence2` carrying no value."""


@dataclass(frozen=True)
class HeldSourceNamePresence2(SourceNamePresence2):
    """Held `SourceNamePresence2` carrying its present value."""

    value: str

    def for_source_name_normalize_runtime_source_name(self) -> str | None:
        normalized = '__'.join((part for part in (normalize_runtime_identifier(part) for part in str(self.value).split('__')) if part))
        return normalized or None


def normalize_runtime_source_name(source_name: SourceNamePresence2) -> str | None:
    """Return canonical source-image identity for runtime comparison."""
    return source_name.for_source_name_normalize_runtime_source_name()


def runtime_source_name_tokens(source_name: str | None) -> tuple[str, ...]:
    """Return canonical source-name tokens used by measurement dialects."""
    normalized = normalize_runtime_source_name(SourceNamePresence2.from_optional(source_name))
    if normalized is None:
        return ()
    return tuple(
        token for part in normalized.split("__") for token in part.split("_") if token
    )


@lru_cache(maxsize=32768)
def _normalize_identifier_text(text: str) -> str:
    text = _IDENTIFIER_INITIALISM_BOUNDARY_RE.sub(r"\1_\2", text)
    text = _IDENTIFIER_LOWER_UPPER_BOUNDARY_RE.sub(r"\1_\2", text)
    text = _IDENTIFIER_ALPHA_NUMBER_BOUNDARY_RE.sub(r"\1_\2", text)
    text = _IDENTIFIER_NUMBER_ALPHA_BOUNDARY_RE.sub(r"\1_\2", text)
    text = _IDENTIFIER_NON_ALNUM_RE.sub("_", text)
    return text.strip("_").lower()
