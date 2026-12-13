"""Lightweight nominal geometry field mixins for microscopy domain models."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, kw_only=True)
class SpatialExtentYXFields:
    """Shared two-dimensional pixel height and width fields."""

    __slots__ = ()

    height: int
    width: int


@dataclass(frozen=True, kw_only=True)
class GridIndexFields:
    """Shared integer row and column grid index fields."""

    __slots__ = ()

    row: int
    column: int
