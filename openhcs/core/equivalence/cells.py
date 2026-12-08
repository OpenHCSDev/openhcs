"""Scalar cell signatures for runtime equivalence."""

from __future__ import annotations

import hashlib
import math
import pickle
import re
from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from functools import lru_cache
from types import MappingProxyType

from metaclass_registry import AutoRegisterMeta

from openhcs.core.equivalence.arrays import (
    canonical_scalar,
    semantic_array_payload,
    semantic_array_shape,
)
from openhcs.core.equivalence.policy import RuntimeEquivalencePolicy

_NAN_NAN_NAN_ROSTER: tuple[str, ...] = ('nan', '+nan', '-nan')


class RuntimeCellValueKind(str, Enum):
    """Canonical scalar families used for exported table comparison."""

    EMPTY = "empty"
    NUMBER = "number"
    TEXT = "text"


@dataclass(frozen=True, slots=True)
class RuntimeCellSignature:
    """Canonical scalar value for exported table comparison."""

    kind: RuntimeCellValueKind
    value: str

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "kind",
            (
                self.kind
            ),
        )

    @property
    def sort_key(self) -> tuple[str, str]:
        """Return a stable ordering key for mixed scalar families."""
        return (self.kind.value, self.value)

    def to_cache_payload(self) -> tuple[str, str]:
        """Return a pickle/JSON-stable semantic cache payload."""
        return (self.kind.value, self.value)

    @classmethod
    def from_cache_payload(cls, payload: object) -> RuntimeCellSignature:
        """Rebuild a cell signature from a semantic cache payload."""
        kind, value = payload  # type: ignore[misc]
        return cls(RuntimeCellValueKind(str(kind)), str(value))


class RuntimeCellMissingStrategy(ABC, metaclass=AutoRegisterMeta):
    """Closed RuntimeCellValueKind strategy for missing-value semantics."""

    __registry_key__ = "kind"
    __skip_if_no_key__ = True
    kind: RuntimeCellValueKind | None = None

    @classmethod
    def for_kind(
        cls,
        kind: RuntimeCellValueKind,
    ) -> RuntimeCellMissingStrategy:
        return _RUNTIME_CELL_MISSING_STRATEGY_BY_KIND[kind]

    @abstractmethod
    def is_missing(self, value: RuntimeCellSignature) -> bool:
        """Return whether this cell signature should be treated as missing."""


class EmptyRuntimeCellMissingStrategy(RuntimeCellMissingStrategy):
    kind = RuntimeCellValueKind.EMPTY

    def is_missing(self, value: RuntimeCellSignature) -> bool:
        return True


class NumberRuntimeCellMissingStrategy(RuntimeCellMissingStrategy):
    kind = RuntimeCellValueKind.NUMBER

    def is_missing(self, value: RuntimeCellSignature) -> bool:
        try:
            return math.isnan(float(value.value))
        except ValueError:
            return False


class TextRuntimeCellMissingStrategy(RuntimeCellMissingStrategy):
    kind = RuntimeCellValueKind.TEXT

    def is_missing(self, value: RuntimeCellSignature) -> bool:
        return False


_RUNTIME_CELL_MISSING_STRATEGY_BY_KIND = MappingProxyType(
    {
        kind: strategy_type()
        for kind, strategy_type in RuntimeCellMissingStrategy.__registry__.items()
    }
)
if set(_RUNTIME_CELL_MISSING_STRATEGY_BY_KIND) != set(RuntimeCellValueKind):
    missing_kinds = sorted(
        set(RuntimeCellValueKind) - set(_RUNTIME_CELL_MISSING_STRATEGY_BY_KIND),
        key=lambda kind: kind.value,
    )
    extra_kinds = sorted(
        set(_RUNTIME_CELL_MISSING_STRATEGY_BY_KIND) - set(RuntimeCellValueKind),
        key=lambda kind: kind.value,
    )
    raise ValueError(
        "Runtime cell missing strategies must cover RuntimeCellValueKind exactly: "
        f"missing={missing_kinds!r}, extra={extra_kinds!r}."
    )


def runtime_cell_signature(
    value: str,
    policy: RuntimeEquivalencePolicy,
) -> RuntimeCellSignature:
    """Return a canonical scalar signature for runtime table comparison."""
    text = value.strip()
    if not text:
        return RuntimeCellSignature(RuntimeCellValueKind.EMPTY, "")
    try:
        numeric = float(text)
    except ValueError:
        return RuntimeCellSignature(RuntimeCellValueKind.TEXT, text)
    return _runtime_numeric_cell_signature(numeric, policy.numeric_decimal_places)


def measurement_table_cell_payload(value: object) -> object:
    """Return a hashable exact payload for measurement-table cells."""
    value = canonical_scalar(value)
    if value is None:
        return None
    if isinstance(value, str):
        return ("str", value)
    if isinstance(value, bool):
        return ("bool", value)
    if isinstance(value, int):
        return ("int", value)
    if isinstance(value, float) and math.isnan(value):
        return ("float", "nan")
    if isinstance(value, float):
        return ("float", repr(value))
    if isinstance(value, Mapping):
        return (
            "mapping",
            tuple(
                (
                    measurement_table_cell_payload(key),
                    measurement_table_cell_payload(nested_value),
                )
                for key, nested_value in value.items()
            ),
        )
    if isinstance(value, (tuple, list)):
        return (
            type(value).__name__,
            tuple(measurement_table_cell_payload(item) for item in value),
        )
    array_payload = semantic_array_payload(value)
    return (type(value).__name__, repr(value)) if array_payload is None else array_payload


@lru_cache(maxsize=256)
def _runtime_value_type_is_mapping(value_type: type[object]) -> bool:
    return issubclass(value_type, Mapping)


def runtime_value_is_mapping(value: object) -> bool:
    return _runtime_value_type_is_mapping(type(value))


_RUNTIME_NUMERIC_TEXT_RE = re.compile(
    r"^[+-]?(?:(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?|inf(?:inity)?|nan)$",
    re.IGNORECASE,
)


def runtime_numeric_text_value(text: str) -> float | None:
    stripped = text.strip()
    if not stripped or _RUNTIME_NUMERIC_TEXT_RE.fullmatch(stripped) is None:
        return None
    return float(stripped)


def _runtime_numeric_cell_signature(
    numeric: float,
    numeric_decimal_places: int,
) -> RuntimeCellSignature:
    if math.isnan(numeric):
        return RuntimeCellSignature(RuntimeCellValueKind.NUMBER, "nan")
    if math.isinf(numeric):
        return RuntimeCellSignature(
            RuntimeCellValueKind.NUMBER,
            "inf" if numeric > 0 else "-inf",
        )
    rounded = round(numeric, numeric_decimal_places)
    return RuntimeCellSignature(
        RuntimeCellValueKind.NUMBER,
        repr(0.0 if rounded == 0 else rounded),
    )


def runtime_measurement_cell_signature(
    value: object,
    policy: RuntimeEquivalencePolicy,
) -> RuntimeCellSignature:
    """Project one runtime measurement payload into a cell signature directly."""
    value = canonical_scalar(value)
    if value is None or isinstance(value, (str, bool, int, float)):
        text = str(value).strip()
        numeric = runtime_numeric_text_value(text)
        if numeric is None:
            return RuntimeCellSignature(
                RuntimeCellValueKind.EMPTY if not text else RuntimeCellValueKind.TEXT,
                text,
            )
        return _runtime_numeric_cell_signature(
            numeric,
            policy.numeric_decimal_places,
        )
    array_payload = semantic_array_payload(value)
    if array_payload is not None:
        dtype, shape, digest = array_payload[1:]
        return RuntimeCellSignature(
            RuntimeCellValueKind.TEXT,
            f"array:{dtype}:{'x'.join(str(axis) for axis in shape)}:{digest}",
        )
    if runtime_value_is_mapping(value) or isinstance(value, (tuple, list)):
        value_digest = hashlib.blake2b(
            pickle.dumps(
                measurement_table_cell_payload(value),
                protocol=pickle.HIGHEST_PROTOCOL,
            ),
            digest_size=32,
        )
        return RuntimeCellSignature(
            RuntimeCellValueKind.TEXT,
            f"{type(value).__name__}:{value_digest.hexdigest()}",
        )
    return runtime_cell_signature(str(value), policy)


def runtime_measurement_cell_signature_if_present(
    value: object,
    policy: RuntimeEquivalencePolicy,
) -> RuntimeCellSignature | None:
    """Return a direct cell signature, or None for runtime-missing values."""
    value = canonical_scalar(value)
    if value is None:
        return None
    if isinstance(value, (str, bool, int, float)):
        text = str(value).strip()
        if not text:
            return None
        numeric = runtime_numeric_text_value(text)
        if numeric is None:
            return RuntimeCellSignature(RuntimeCellValueKind.TEXT, text)
        if math.isnan(numeric):
            return None
        return _runtime_numeric_cell_signature(
            numeric,
            policy.numeric_decimal_places,
        )
    array_payload = semantic_array_payload(value)
    if array_payload is not None:
        dtype, shape, digest = array_payload[1:]
        if not any(axis > 0 for axis in shape):
            return None
        return RuntimeCellSignature(
            RuntimeCellValueKind.TEXT,
            f"array:{dtype}:{'x'.join(str(axis) for axis in shape)}:{digest}",
        )
    if runtime_value_is_mapping(value) or isinstance(value, (tuple, list)):
        if not value:
            return None
        return runtime_measurement_cell_signature(value, policy)
    text = str(value).strip()
    if not text:
        return None
    numeric = runtime_numeric_text_value(text)
    if numeric is None:
        return RuntimeCellSignature(RuntimeCellValueKind.TEXT, text)
    if math.isnan(numeric):
        return None
    return _runtime_numeric_cell_signature(numeric, policy.numeric_decimal_places)


@dataclass(frozen=True, slots=True)
class RuntimeMeasurementCellSignatureProjection:
    """Project runtime measurement payloads into comparison cell signatures."""

    value: object
    policy: RuntimeEquivalencePolicy

    def signature(self) -> RuntimeCellSignature:
        return runtime_measurement_cell_signature(self.value, self.policy)


def runtime_measurement_cell_is_present(value: object) -> bool:
    """Return presence semantics for one runtime measurement cell payload."""
    value = canonical_scalar(value)
    if value is None:
        return False
    if isinstance(value, str):
        text = value.strip()
        return bool(text) and text.lower() not in _NAN_NAN_NAN_ROSTER
    if isinstance(value, (bool, int)):
        return True
    if isinstance(value, float):
        return not math.isnan(value)
    array_shape = semantic_array_shape(value)
    if array_shape is not None:
        return any(axis > 0 for axis in array_shape)
    if runtime_value_is_mapping(value) or isinstance(value, (tuple, list)):
        return bool(value)
    text = str(value).strip()
    if not text:
        return False
    return text.lower() not in _NAN_NAN_NAN_ROSTER


def runtime_measurement_value_is_present(value: object) -> bool:
    """Return presence semantics for scalar or nested runtime measurement values."""
    if runtime_value_is_mapping(value):
        return any(
            runtime_measurement_value_is_present(nested) for nested in value.values()
        )
    return runtime_measurement_cell_is_present(value)


def measurement_numeric_runtime_value(
    value: object,
    policy: RuntimeEquivalencePolicy,
) -> float | None:
    numeric_value = runtime_numeric_text_value(str(value))
    if numeric_value is None:
        return None
    if math.isnan(numeric_value):
        return None
    if math.isfinite(numeric_value):
        return float(round(numeric_value, policy.numeric_decimal_places))
    return numeric_value


def cell_signature_numeric_value(value: RuntimeCellSignature) -> float | None:
    if value.kind is not RuntimeCellValueKind.NUMBER:
        return None
    numeric_value = float(value.value)
    if math.isnan(numeric_value):
        return None
    return numeric_value
