"""Shared typed boundary decoders for untyped JSON, CLI, and foreign payloads."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from functools import singledispatch
from pathlib import Path
from types import NoneType
from typing import TypeVar

_InstanceT = TypeVar("_InstanceT")


def require_instance(value: object, expected_type: type[_InstanceT]) -> _InstanceT:
    """Validate and narrow a runtime boundary object to ``expected_type``."""
    if isinstance(value, expected_type):
        return value
    raise TypeError(
        f"Expected {expected_type.__qualname__}, got {type(value).__name__}"
    )


@singledispatch
def coerce_float(value: object) -> float:
    raise TypeError(f"Expected float-compatible value, got {type(value).__name__}")


@coerce_float.register(float)
def _(value: float) -> float:
    return value


@coerce_float.register(int)
def _(value: int) -> float:
    if value is True or value is False:
        raise TypeError("Boolean is not a valid float boundary value")
    return float(value)


@coerce_float.register(str)
def _(value: str) -> float:
    return float(value)


@singledispatch
def coerce_int(value: object) -> int:
    raise TypeError(f"Expected int-compatible value, got {type(value).__name__}")


@coerce_int.register(int)
def _(value: int) -> int:
    if value is True or value is False:
        raise TypeError("Boolean is not a valid int boundary value")
    return value


@coerce_int.register(str)
def _(value: str) -> int:
    return int(value)


@singledispatch
def coerce_str(value: object) -> str:
    raise TypeError(f"Expected str boundary value, got {type(value).__name__}")


@coerce_str.register(str)
def _(value: str) -> str:
    return value


@singledispatch
def coerce_opt_str(value: object) -> str | None:
    raise TypeError(f"Expected optional str boundary value, got {type(value).__name__}")


@coerce_opt_str.register(NoneType)
def _(value: None) -> None:
    return None


@coerce_opt_str.register(str)
def _(value: str) -> str:
    return value


@singledispatch
def coerce_path(value: object) -> Path:
    raise TypeError(f"Expected path-compatible value, got {type(value).__name__}")


@coerce_path.register(Path)
def _(value: Path) -> Path:
    return value


@coerce_path.register(str)
def _(value: str) -> Path:
    return Path(value)


@singledispatch
def coerce_mapping(value: object) -> Mapping[str, object]:
    raise TypeError(f"Expected mapping boundary value, got {type(value).__name__}")


@coerce_mapping.register(Mapping)
def _(value: Mapping[str, object]) -> Mapping[str, object]:
    return value


@singledispatch
def coerce_opt_mapping(value: object) -> dict[str, object]:
    raise TypeError(f"Expected optional mapping value, got {type(value).__name__}")


@coerce_opt_mapping.register(NoneType)
def _(value: None) -> dict[str, object]:
    return {}


@coerce_opt_mapping.register(Mapping)
def _(value: Mapping[object, object]) -> dict[str, object]:
    return {str(k): v for k, v in value.items()}


@singledispatch
def coerce_sequence(value: object) -> Sequence[object]:
    raise TypeError(f"Expected sequence boundary value, got {type(value).__name__}")


@coerce_sequence.register(Sequence)
def _(value: Sequence[object]) -> Sequence[object]:
    return value


@coerce_sequence.register(str)
def _(value: str) -> Sequence[object]:
    raise TypeError("String is not a sequence boundary container")


@coerce_sequence.register(bytes)
def _(value: bytes) -> Sequence[object]:
    raise TypeError("Bytes is not a sequence boundary container")


@singledispatch
def coerce_opt_sequence(value: object) -> tuple[object, ...]:
    raise TypeError(f"Expected optional sequence value, got {type(value).__name__}")


@coerce_opt_sequence.register(NoneType)
def _(value: None) -> tuple[object, ...]:
    return ()


@coerce_opt_sequence.register(Sequence)
def _(value: Sequence[object]) -> tuple[object, ...]:
    return tuple(value)


@coerce_opt_sequence.register(str)
def _(value: str) -> tuple[object, ...]:
    raise TypeError("String is not a sequence boundary container")


@coerce_opt_sequence.register(bytes)
def _(value: bytes) -> tuple[object, ...]:
    raise TypeError("Bytes is not a sequence boundary container")
