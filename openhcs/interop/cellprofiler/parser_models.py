from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import Self

from openhcs.core.source.source_binding_roles import ImagePlaneSource
from openhcs.interop.cellprofiler.cellprofiler_literals import decode_cellprofiler_setting_literal

CellProfilerMetadataValue = str | tuple[str, ...]


@dataclass(frozen=True, slots=True)
class _ImagePlaneDetailsTable:
    """Typed image-plane table and the source lines it owns."""

    sources: tuple[ImagePlaneSource, ...]
    line_span: range


@dataclass(frozen=True, slots=True)
class ModuleSetting:
    """One ordered CellProfiler module setting."""

    name: str
    value: str

    def __post_init__(self) -> None:
        normalized_name = decode_cellprofiler_setting_literal(self.name).strip()
        if not normalized_name:
            raise ValueError("ModuleSetting.name cannot be empty.")
        object.__setattr__(self, "name", normalized_name)
        object.__setattr__(
            self,
            "value",
            decode_cellprofiler_setting_literal(self.value).strip(),
        )


@dataclass
class ModuleBlock:
    """Represents a single CellProfiler module from a .cppipe file."""

    name: str  # e.g., "IdentifyPrimaryObjects"
    module_num: int  # Position in pipeline
    enabled: bool = True
    setting_records: list[ModuleSetting] = field(default_factory=list)
    metadata: dict[str, CellProfilerMetadataValue] = field(default_factory=dict)
    cppipe_path: Path | None = None

    @property
    def settings(self) -> Mapping[str, str]:
        """Return a read-only last-value mapping derived from ordered settings."""
        return MappingProxyType(
            {setting.name: setting.value for setting in self.setting_records}
        )

    @property
    def library_module_name(self) -> str:
        """Convert module name to library module filename (lowercase with underscore prefix)."""
        # IdentifyPrimaryObjects -> _identifyprimaryobjects
        return f"_{self.name.lower()}"

    def get_setting(self, key: str, default: str = "") -> str:
        """Get a setting value by key."""
        return self.settings.get(key, default)

    @property
    def variable_revision_number(self) -> int | None:
        """Return the CellProfiler module schema revision when declared."""
        value = self.metadata.get("variable_revision_number")
        if value is None:
            return None
        try:
            return int(value)
        except (TypeError, ValueError):
            return None

    def get_setting_values(self, key: str) -> tuple[str, ...]:
        """Get all values for a setting key in .cppipe order."""
        normalized_key = key.strip()
        return tuple(
            setting.value
            for setting in self.setting_records
            if setting.name == normalized_key
        )

    def iter_settings(self, key: str | None = None) -> tuple[ModuleSetting, ...]:
        """Iterate ordered typed settings, optionally filtered by key."""
        if key is None:
            return tuple(self.setting_records)
        normalized_key = key.strip()
        return tuple(
            setting
            for setting in self.setting_records
            if setting.name == normalized_key
        )


@dataclass(frozen=True)
class _ImagePlaneDetailsRow:
    URL: str | None = None
    Series: str | None = None
    Index: str | None = None
    Channel: str | None = None

    @classmethod
    def from_row(cls, header: list[str], row: list[str]) -> Self:
        values = {
            name: (value.strip() or None)
            for name, value in zip(header, row, strict=False)
        }
        return cls(
            URL=values.get("URL"),
            Series=values.get("Series"),
            Index=values.get("Index"),
            Channel=values.get("Channel"),
        )

    def to_plane_source(self) -> ImagePlaneSource | None:
        if not self.URL:
            return None
        return ImagePlaneSource(
            uri=self.URL,
            series=self.Series,
            index=self.Index,
            colour_sample=self.Channel,
        )
