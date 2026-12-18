from __future__ import annotations
from functools import singledispatch
from openhcs.core.boundary_coercion import coerce_float

from collections.abc import Sequence

from matplotlib.colors import CSS4_COLORS, to_rgb


def _parse_rgb_color_parts(value: str | Sequence[float]) -> tuple[float, ...]:
    if isinstance(value, str):
        literal = value.strip()
        lowered = literal.lower()
        if lowered in CSS4_COLORS:
            return to_rgb(lowered)
        if literal.startswith("#") and len(literal) in {4, 7}:
            hex_digits = literal[1:]
            if len(hex_digits) == 3:
                hex_digits = "".join(channel * 2 for channel in hex_digits)
            return (
                int(hex_digits[0:2], 16),
                int(hex_digits[2:4], 16),
                int(hex_digits[4:6], 16),
            )
        if "," in literal:
            return tuple(float(part.strip()) for part in literal.split(","))
        raise ValueError(f"Unsupported CellProfiler color literal: {value!r}")
    if isinstance(value, Sequence):
        return tuple(float(part) for part in value)
    raise ValueError(f"Unsupported CellProfiler color literal: {value!r}")


def coerce_rgb_color(value: str | Sequence[float]) -> tuple[float, float, float]:
    """Parse a CellProfiler color literal into an RGB tuple in 0-1 space."""
    parts = _parse_rgb_color_parts(value)
    if len(parts) != 3:
        raise ValueError(f"CellProfiler color must have three channels, got {parts!r}.")
    scale = 255.0 if max(parts) > 1.0 else 1.0
    return (parts[0] / scale, parts[1] / scale, parts[2] / scale)


@singledispatch
def coerce_bound_rgb_color(value: object) -> tuple[float, float, float]:
    raise TypeError(f"Expected RGB color str or 3-sequence, got {type(value).__name__}")


@coerce_bound_rgb_color.register(str)
def _(value: str) -> tuple[float, float, float]:
    return coerce_rgb_color(value)


@coerce_bound_rgb_color.register(tuple | list)
def _(value: Sequence[object]) -> tuple[float, float, float]:
    return coerce_rgb_color(tuple(coerce_float(c) for c in value))
