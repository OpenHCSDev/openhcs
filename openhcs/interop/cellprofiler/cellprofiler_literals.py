"""CellProfiler escaped setting-name/value literal decoding."""

from __future__ import annotations

from enum import Enum
from typing import ClassVar, Self, TypeVar, cast
import warnings

CellProfilerEnumT = TypeVar("CellProfilerEnumT", bound=Enum)


class CellProfilerLiteralEnumMixin:
    """Nominal mixin for enums that attach extra CellProfiler UI setting literals."""

    cellprofiler_literals: tuple[str, ...] = ()
    _literal_enum_types: ClassVar[set[type]] = set()

    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        CellProfilerLiteralEnumMixin._literal_enum_types.add(cls)

    @classmethod
    def literals_for(cls, member: Enum) -> tuple[str, ...]:
        """Return extra CellProfiler literals declared on ``member``."""
        if type(member) in cls._literal_enum_types:
            return member.cellprofiler_literals
        return ()

    @classmethod
    def _literal_aliases(cls) -> dict[str, Self] | None:
        return None

    @classmethod
    def from_literal(cls, value: Self | str) -> Self:
        """Return the enum member matching a CellProfiler UI literal."""
        if isinstance(value, cls):
            return value
        return cast(
            Self,
            cellprofiler_enum_from_literal(
                cast(type[Enum], cls),
                cast(str, value),
                aliases=cast(dict[str, Enum] | None, cls._literal_aliases()),
            ),
        )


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
    aliases: dict[str, CellProfilerEnumT] | None = None,
) -> CellProfilerEnumT:
    """Return an enum member matched by CellProfiler UI literal text."""
    normalized = value.strip().casefold()
    if aliases is not None and normalized in aliases:
        return aliases[normalized]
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
