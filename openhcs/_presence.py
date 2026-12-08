"""Nominal zero-or-one presence container."""

from __future__ import annotations

from abc import ABC
from collections.abc import Iterator
from dataclasses import dataclass
from typing import Generic, TypeVar

_T = TypeVar("_T")


class OptionalPresence(ABC, Generic[_T]):
    """Zero-or-one presence family yielding its held value when present."""

    def __iter__(self) -> Iterator[_T]:
        return iter(())

    @classmethod
    def from_optional(cls, value: _T | None) -> OptionalPresence[_T]:
        return AbsentPresence() if value is None else HeldPresence(value)


@dataclass(frozen=True, slots=True)
class AbsentPresence(OptionalPresence[_T]):
    """Absent presence carrying no value."""


@dataclass(frozen=True, slots=True)
class HeldPresence(OptionalPresence[_T]):
    """Present value wrapper yielding its single held value."""

    value: _T

    def __iter__(self) -> Iterator[_T]:
        yield self.value
