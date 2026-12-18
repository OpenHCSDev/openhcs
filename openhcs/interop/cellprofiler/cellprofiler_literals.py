"""CellProfiler escaped setting-name/value literal decoding."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from enum import Enum
from functools import singledispatch
from typing import Self, TypeVar
import warnings

from openhcs.core.boundary_coercion import coerce_str

CellProfilerEnumT = TypeVar("CellProfilerEnumT", bound=Enum)


@singledispatch
def _extra_cellprofiler_literals(member: object) -> tuple[str, ...]:
    return ()


@singledispatch
def _enum_member_value_text(member: object) -> str:
    return str(member)


@_enum_member_value_text.register(Enum)
def _(member: Enum) -> str:
    return str(member.value)


def _registered_member_literals(member: CellProfilerLiteralEnumMixin) -> tuple[str, ...]:
    return member.cellprofiler_literals


_LITERAL_ALIAS_GETTERS: dict[type, Callable[[], Mapping[str, object] | None]] = {}


class CellProfilerLiteralEnumMixin:
    """Nominal mixin for enums that attach extra CellProfiler UI setting literals."""

    cellprofiler_literals: tuple[str, ...] = ()

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        _extra_cellprofiler_literals.register(cls, _registered_member_literals)
        _LITERAL_ALIAS_GETTERS[cls] = cls._literal_aliases

    @classmethod
    def literals_for(cls, member: Enum) -> tuple[str, ...]:
        """Return extra CellProfiler literals declared on ``member``."""
        return _extra_cellprofiler_literals(member)

    @classmethod
    def _literal_aliases(cls) -> Mapping[str, Self] | None:
        return None

    @classmethod
    def from_literal(cls, value: Self | str) -> Self:
        """Return the enum member matching a CellProfiler UI literal."""
        if isinstance(value, cls):
            return value
        raw_text = str(value)
        normalized = raw_text.strip().casefold()
        aliases = cls._literal_aliases()
        if aliases is not None and normalized in aliases:
            return aliases[normalized]
        for candidate in cls.__dict__.values():
            if not isinstance(candidate, cls):
                continue
            if normalized == _enum_member_value_text(candidate).casefold() or any(
                normalized == literal.strip().casefold()
                for literal in candidate.cellprofiler_literals
            ):
                return candidate
        raise ValueError(
            f"Unsupported {cls.__name__} CellProfiler literal {raw_text!r}."
        )

    @classmethod
    def coerce_literal(cls, value: object) -> Self:
        """Validate and decode an untyped boundary value into this Enum."""
        if isinstance(value, cls):
            return value
        return cls.from_literal(coerce_str(value))


def decode_cellprofiler_setting_literal(value: str) -> str:
    """Decode escaped CellProfiler setting labels and values.

    Some official CP3 example files store text as escaped byte literals, including
    UTF-16LE strings with BOMs.  The converter should expose normalized Python
    text before semantic matching sees the setting.
    """
    if "\\" not in value:
        return value
    decoded = _decode_escape_sequences(value)
    return _decode_utf16_text(decoded)


def _decode_escape_sequences(value: str) -> str:
    value = value.replace(r"\\\\g<", r"\g<")
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        return bytes(value, "utf-8").decode("unicode_escape")


def _decode_utf16_text(value: str) -> str:
    if not value.startswith(("\xff\xfe", "\xfe\xff")):
        return value
    try:
        return value.encode("latin-1").decode("utf-16")
    except UnicodeError:
        return value


def cellprofiler_enum_from_literal(
    enum_type: type[CellProfilerEnumT],
    value: str,
    *,
    aliases: Mapping[str, CellProfilerEnumT] | None = None,
) -> CellProfilerEnumT:
    """Return an enum member matched by CellProfiler UI literal text."""
    normalized = value.strip().casefold()
    if aliases is not None and normalized in aliases:
        return aliases[normalized]
    alias_getter = _LITERAL_ALIAS_GETTERS.get(enum_type)
    raw_aliases = None if alias_getter is None else alias_getter()
    if raw_aliases is not None and normalized in raw_aliases:
        alias_target = raw_aliases[normalized]
        for member in enum_type:
            if member == alias_target:
                return member
    for member in enum_type:
        if normalized == str(member.value).casefold() or any(
            normalized == literal.strip().casefold()
            for literal in CellProfilerLiteralEnumMixin.literals_for(member)
        ):
            return member
    raise ValueError(
        f"Unsupported {enum_type.__name__} CellProfiler literal {value!r}."
    )


def cellprofiler_setting_literal(value: object) -> str:
    """Return a CellProfiler setting-row literal for a Python value."""
    if value is None:
        return "None"
    if isinstance(value, bool):
        return "Yes" if value else "No"
    if isinstance(value, str):
        return value.encode("unicode_escape").decode("ascii")
    if isinstance(value, (list, tuple)):
        return ", ".join(cellprofiler_setting_literal(item) for item in value)
    if isinstance(value, Enum) and isinstance(value.value, str):
        return value.value
    return str(value)
