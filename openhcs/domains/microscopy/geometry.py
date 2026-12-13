"""Lightweight nominal geometry field mixins for microscopy domain models."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, kw_only=True)
class SpatialExtentYXFields:
    """Shared two-dimensional pixel height and width fields."""

    __slots__ = ()

    height: int
    width: int
