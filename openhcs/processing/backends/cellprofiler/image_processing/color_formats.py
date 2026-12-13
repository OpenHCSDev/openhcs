from __future__ import annotations

from abc import abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass

from arraypipe.registry import KeyedAutoRegistry
from matplotlib.colors import CSS4_COLORS, to_rgb


@dataclass(frozen=True, slots=True)
class CellProfilerColorFormat(KeyedAutoRegistry, registry_key="format_key"):
    """Nominal parser family for CellProfiler RGB color literals."""

    value: str | Sequence[float]

    @classmethod
    def for_value(cls, value: str | Sequence[float]) -> CellProfilerColorFormat:
        for format_type in cls.__registry__.values():
            if format_type.matches(value):
                return format_type(value)
        raise ValueError(f"Unsupported CellProfiler color literal: {value!r}")

    @classmethod
    @abstractmethod
    def matches(cls, value: str | Sequence[float]) -> bool:
        """Return whether this parser owns the color literal."""

    @abstractmethod
    def color_parts(self) -> tuple[float, float, float]:
        """Return RGB channel values, possibly in 0-255 space."""


@dataclass(frozen=True, slots=True)
class NamedCellProfilerColorFormat(CellProfilerColorFormat):
    """Named CellProfiler colors."""

    format_key = "named"

    @classmethod
    def matches(cls, value: str | Sequence[float]) -> bool:
        return isinstance(value, str) and value.strip().lower() in CSS4_COLORS

    def color_parts(self) -> tuple[float, float, float]:
        return to_rgb(str(self.value).strip().lower())


@dataclass(frozen=True, slots=True)
class HexCellProfilerColorFormat(CellProfilerColorFormat):
    """Hex CellProfiler colors such as #0800F7."""

    format_key = "hex"

    @classmethod
    def matches(cls, value: str | Sequence[float]) -> bool:
        if not isinstance(value, str):
            return False
        literal = value.strip()
        return literal.startswith("#") and len(literal) in {4, 7}

    def color_parts(self) -> tuple[float, float, float]:
        literal = str(self.value).strip().lstrip("#")
        if len(literal) == 3:
            literal = "".join((channel * 2 for channel in literal))
        return (int(literal[0:2], 16), int(literal[2:4], 16), int(literal[4:6], 16))


@dataclass(frozen=True, slots=True)
class DelimitedCellProfilerColorFormat(CellProfilerColorFormat):
    """Comma-delimited RGB triples."""

    format_key = "delimited"

    @classmethod
    def matches(cls, value: str | Sequence[float]) -> bool:
        return isinstance(value, str) and "," in value

    def color_parts(self) -> tuple[float, float, float]:
        return tuple((float(part.strip()) for part in str(self.value).split(",")))


@dataclass(frozen=True, slots=True)
class SequenceCellProfilerColorFormat(CellProfilerColorFormat):
    """Already-structured RGB channel sequences."""

    format_key = "sequence"

    @classmethod
    def matches(cls, value: str | Sequence[float]) -> bool:
        return not isinstance(value, str) and isinstance(value, Sequence)

    def color_parts(self) -> tuple[float, float, float]:
        return tuple((float(part) for part in self.value))


def coerce_rgb_color(value: str | Sequence[float]) -> tuple[float, float, float]:
    """Parse a CellProfiler color literal into an RGB tuple in 0-1 space."""
    parts = CellProfilerColorFormat.for_value(value).color_parts()
    if len(parts) != 3:
        raise ValueError(f"CellProfiler color must have three channels, got {parts!r}.")
    scale = 255.0 if max(parts) > 1.0 else 1.0
    return (parts[0] / scale, parts[1] / scale, parts[2] / scale)
