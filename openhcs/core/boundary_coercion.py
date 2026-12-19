"""Shared typed boundary decoders for untyped JSON, CLI, and foreign payloads."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from functools import singledispatch
from numbers import Integral
from python_introspect import JsonValue
from pathlib import Path
from typing import SupportsFloat, SupportsIndex, SupportsInt, TypeVar

_T = TypeVar("_T")


def require_instance(value: object, expected_type: type[_T], label: str = "value") -> _T:
    if isinstance(value, expected_type):
        return value
    raise TypeError(f"Expected {expected_type.__qualname__} for {label}, got {type(value).__name__}")


@singledispatch
def coerce_float(value: object, label: str = "value") -> float:
    raise TypeError(f"Expected float-compatible value for {label}, got {type(value).__name__}")

@coerce_float.register(float)
def _(value: float, label: str = "value") -> float:
    return value

@coerce_float.register(int)
def _(value: int, label: str = "value") -> float:
    if value is True or value is False:
        raise TypeError(f"Boolean is not a valid float boundary value for {label}")
    return float(value)

@coerce_float.register(str)
def _(value: str, label: str = "value") -> float:
    return float(value)


def coerce_numeric_float(value: object, label: str = "value") -> float:
    """Decode a numeric measurement cell using Python's float conversion."""
    if isinstance(value, (str, bytes, bytearray, memoryview, SupportsFloat, SupportsIndex)):
        return float(value)
    raise TypeError(f"Expected numeric measurement value for {label}, got {type(value).__name__}")


@singledispatch
def coerce_opt_float(value: object, label: str = "value") -> float | None:
    return coerce_float(value, label)

@coerce_opt_float.register(type(None))
def _(value: None, label: str = "value") -> None:
    return None


@singledispatch
def coerce_int(value: object, label: str = "value") -> int:
    raise TypeError(f"Expected int-compatible value for {label}, got {type(value).__name__}")

@coerce_int.register(int)
def _(value: int, label: str = "value") -> int:
    if value is True or value is False:
        raise TypeError(f"Boolean is not a valid int boundary value for {label}")
    return value

@coerce_int.register(Integral)
def _(value: Integral, label: str = "value") -> int:
    return int(value)


@coerce_int.register(str)
def _(value: str, label: str = "value") -> int:
    return int(value)


def coerce_numeric_int(value: object, label: str = "value") -> int:
    """Decode a numeric measurement cell without losing integer precision."""
    if isinstance(value, (str, bytes, bytearray, memoryview, SupportsInt, SupportsIndex)):
        return int(value)
    raise TypeError(f"Expected integer measurement value for {label}, got {type(value).__name__}")


@singledispatch
def coerce_opt_int(value: object, label: str = "value") -> int | None:
    return coerce_int(value, label)

@coerce_opt_int.register(type(None))
def _(value: None, label: str = "value") -> None:
    return None


@singledispatch
def coerce_str(value: object, label: str = "value") -> str:
    raise TypeError(f"Expected str boundary value for {label}, got {type(value).__name__}")

@coerce_str.register(str)
def _(value: str, label: str = "value") -> str:
    return value


def coerce_nonempty_str(value: object, label: str = "value") -> str:
    text = coerce_str(value, label).strip()
    if not text:
        raise ValueError(f"Expected non-empty string for {label}")
    return text


@singledispatch
def coerce_opt_str(value: object, label: str = "value") -> str | None:
    raise TypeError(f"Expected optional str boundary value for {label}, got {type(value).__name__}")

@coerce_opt_str.register(str | type(None))
def _(value: str | None, label: str = "value") -> str | None:
    return value


@singledispatch
def coerce_path(value: object, label: str = "value") -> Path:
    raise TypeError(f"Expected Path or str boundary value for {label}, got {type(value).__name__}")

@coerce_path.register(Path)
def _(value: Path, label: str = "value") -> Path:
    return value

@coerce_path.register(str)
def _(value: str, label: str = "value") -> Path:
    return Path(value)


@singledispatch
def coerce_mapping(value: object, label: str = "value") -> dict[str, object]:
    raise TypeError(f"Expected mapping boundary value for {label}, got {type(value).__name__}")

@coerce_mapping.register(Mapping)
def _(value: Mapping[object, object], label: str = "value") -> dict[str, object]:
    return {coerce_str(k, label): v for k, v in value.items()}


@singledispatch
def coerce_opt_mapping(value: object, label: str = "value") -> dict[str, object] | None:
    return coerce_mapping(value, label)

@coerce_opt_mapping.register(type(None))
def _(value: None, label: str = "value") -> None:
    return None


@singledispatch
def coerce_sequence(value: object, label: str = "value") -> Sequence[object]:
    raise TypeError(f"Expected sequence boundary value for {label}, got {type(value).__name__}")

@coerce_sequence.register(str | bytes | bytearray)
def _(value: str | bytes | bytearray, label: str = "value") -> Sequence[object]:
    raise TypeError(f"Expected non-string sequence for {label}, got {type(value).__name__}")

@coerce_sequence.register(Sequence)
def _(value: Sequence[object], label: str = "value") -> Sequence[object]:
    return value


@singledispatch
def coerce_opt_sequence(value: object, label: str = "value") -> Sequence[object] | None:
    return coerce_sequence(value, label)

@coerce_opt_sequence.register(type(None))
def _(value: None, label: str = "value") -> None:
    return None


def coerce_mapping_or_empty(value: object, label: str = "value") -> dict[str, object]:
    return {} if value is None else coerce_mapping(value, label)


def coerce_sequence_or_empty(value: object, label: str = "value") -> Sequence[object]:
    return () if value is None else coerce_sequence(value, label)


@singledispatch
def coerce_json_value(value: object, label: str = "value") -> JsonValue:
    raise TypeError(f"Expected JSON value for {label}, got {type(value).__name__}")


@coerce_json_value.register(type(None) | bool | int | float | str)
def _(value: None | bool | int | float | str, label: str = "value") -> JsonValue:
    return value


@coerce_json_value.register(bytes | bytearray)
def _(value: bytes | bytearray, label: str = "value") -> JsonValue:
    raise TypeError(f"Expected JSON value for {label}, got {type(value).__name__}")


@coerce_json_value.register(Mapping)
def _(value: Mapping[str, object], label: str = "value") -> JsonValue:
    return {str(k): coerce_json_value(v, label) for k, v in value.items()}


@coerce_json_value.register(Sequence)
def _(value: Sequence[object], label: str = "value") -> JsonValue:
    return [coerce_json_value(v, label) for v in value]


def coerce_json_mapping(value: object, label: str = "mapping") -> dict[str, JsonValue]:
    raw = coerce_mapping(value, label)
    return {k: coerce_json_value(v, label) for k, v in raw.items()}
