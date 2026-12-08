"""Spreadsheet delimiter, NaN, column-selection, and output-directory helpers."""

from __future__ import annotations

import re
from dataclasses import dataclass
from enum import Enum

from openhcs.core.payload.runtime_identifier import normalize_runtime_identifier
from openhcs.interop.cellprofiler.cellprofiler_literals import CellProfilerLiteralEnumMixin

_CELLPROFILER_METADATA_TEMPLATE = re.compile(r"\\g<(?P<name>[A-Za-z_][A-Za-z0-9_]*)>")


class SpreadsheetDelimiter(CellProfilerLiteralEnumMixin, str, Enum):
    """Supported CellProfiler spreadsheet delimiters."""

    COMMA = ","
    TAB = "\t"

    @classmethod
    def from_cellprofiler(cls, value: str) -> SpreadsheetDelimiter:
        """Parse one CellProfiler delimiter setting."""

        normalized = value.strip().casefold()
        for member in cls:
            if normalized in member.cellprofiler_literals:
                return member
        raise ValueError(f"Unsupported spreadsheet delimiter {value!r}.")

    @property
    def default_suffix(self) -> str:
        """Return the conventional suffix for this delimiter."""

        return ".csv" if self is SpreadsheetDelimiter.COMMA else ".txt"


class SpreadsheetNanRepresentation(str, Enum):
    """How non-finite numeric values appear in spreadsheet cells."""

    NAN = "nan"
    NULL = "null"

    @classmethod
    def from_cellprofiler(cls, value: str) -> SpreadsheetNanRepresentation:
        """Parse one CellProfiler NaN/Inf representation setting."""

        normalized = value.strip().casefold()
        if normalized == "nulls":
            return cls.NULL
        try:
            return cls(normalized)
        except ValueError as exc:
            raise ValueError(
                f"Unsupported spreadsheet NaN representation {value!r}."
            ) from exc


@dataclass(frozen=True, slots=True)
class SpreadsheetColumnSelection:
    """One CellProfiler subject/measurement column selection."""

    subject: str
    feature: str

    def __post_init__(self) -> None:
        if not self.subject.strip() or not self.feature.strip():
            raise ValueError(
                "SpreadsheetColumnSelection subject and feature must be non-empty."
            )

    @classmethod
    def from_cellprofiler(
        cls,
        value: str,
    ) -> tuple[SpreadsheetColumnSelection, ...]:
        """Parse CellProfiler's comma-separated ``subject|feature`` value."""

        selections: list[SpreadsheetColumnSelection] = []
        for token in value.split(","):
            token = token.strip()
            if not token:
                continue
            parts = tuple(part.strip() for part in token.split("|", 1))
            if len(parts) != 2:
                raise ValueError(
                    "Spreadsheet measurement selections must use "
                    f"'subject|feature', got {token!r}."
                )
            subject, feature = parts
            if subject.casefold() == "none" and feature.casefold() == "none":
                continue
            selections.append(cls(subject, feature))
        return tuple(selections)

    def matches(self, subject: str, feature: str) -> bool:
        """Return whether this selection addresses one projected column."""

        return normalize_runtime_identifier(
            self.subject
        ) == normalize_runtime_identifier(subject) and normalize_runtime_identifier(
            self.feature
        ) == normalize_runtime_identifier(
            feature
        )


def cellprofiler_metadata_template(value: str) -> str:
    """Translate CellProfiler metadata references into a public string template."""

    return _CELLPROFILER_METADATA_TEMPLATE.sub(
        lambda match: "{" + match.group("name") + "}",
        value.strip(),
    )


def cellprofiler_output_directory(value: str) -> str:
    """Parse a CellProfiler output-folder setting as a relative bundle directory."""

    location, separator, relative = value.partition("|")
    if not separator:
        raise ValueError(
            "Spreadsheet output location must contain a CellProfiler folder choice."
        )
    if location.strip().casefold() not in {
        "default output folder",
        "default output folder sub-folder",
    }:
        raise ValueError(
            "Spreadsheet export supports only Default Output Folder locations, got "
            f"{location!r}."
        )
    normalized = cellprofiler_metadata_template(relative).replace("\\", "/")
    if normalized in {"", "."}:
        return ""
    return normalized.strip("/")
