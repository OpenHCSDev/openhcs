from __future__ import annotations

from abc import ABC
from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any, ClassVar

from metaclass_registry import AutoRegisterMeta

from openhcs.interop.cellprofiler.setting_names import SettingNameFamily, setting_names
from openhcs.interop.cellprofiler_setting_normalization import normalize_cellprofiler_setting_name


@dataclass(frozen=True)
class ModuleSettingRowRecord:
    """Concrete CellProfiler setting row identity and value."""

    module_name: str
    module_num: int
    setting_name: str
    normalized_setting_name: str
    value: Any


@dataclass(frozen=True)
class ModuleSettingCoverageRecord(ModuleSettingRowRecord):
    """Coverage status for one concrete CellProfiler setting row."""

    status: type[ModuleSettingCoverageStatus]


class ModuleSettingCoverageStatus(ABC, metaclass=AutoRegisterMeta):
    """How one CellProfiler setting row was accounted for by import binding.

    Each status is a subclass; ``name`` is its spelling in coverage reports.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True
    __registry__: ClassVar[dict[str, type[ModuleSettingCoverageStatus]]] = {}

    name: ClassVar[str | None] = None
    is_covered: ClassVar[bool] = True
    """The declaration accounted for this setting row."""

    @staticmethod
    def for_setting(
        normalized_name: str,
        *,
        unmapped_kwargs: Mapping[str, Any],
        ignored_setting_names: frozenset[str],
    ) -> type[ModuleSettingCoverageStatus]:
        """Return the status of one setting row after binding."""
        if normalized_name not in unmapped_kwargs:
            return SettingBound
        if normalized_name in ignored_setting_names:
            return SettingIgnored
        return SettingUnmapped


class SettingBound(ModuleSettingCoverageStatus):
    """The row was bound to a function keyword."""

    name = "bound"


class SettingIgnored(ModuleSettingCoverageStatus):
    """The module declaration deliberately ignores the row."""

    name = "ignored"


class SettingUnmapped(ModuleSettingCoverageStatus):
    """No binding accounted for the row."""

    name = "unmapped"
    is_covered = False


@dataclass(frozen=True)
class BoundModuleSettings:
    """Typed module-setting translation result."""

    kwargs: Mapping[str, Any]
    unmapped_kwargs: Mapping[str, Any] = field(default_factory=dict)
    setting_coverage: tuple[ModuleSettingCoverageRecord, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "kwargs", dict(self.kwargs))
        object.__setattr__(self, "unmapped_kwargs", dict(self.unmapped_kwargs))
        object.__setattr__(self, "setting_coverage", tuple(self.setting_coverage))

    def with_kwargs(self, kwargs: Mapping[str, Any]) -> BoundModuleSettings:
        """Return this binding with additional generated function kwargs."""
        return BoundModuleSettings(
            {**self.kwargs, **kwargs},
            self.unmapped_kwargs,
            self.setting_coverage,
        )

    def with_consumed_settings(
        self,
        *settings: str | SettingNameFamily,
    ) -> BoundModuleSettings:
        """Remove rows explicitly consumed by an owning compound parser."""

        consumed_names = {
            normalize_cellprofiler_setting_name(concrete_name)
            for setting in settings
            for concrete_name in setting_names(setting)
        }
        return BoundModuleSettings(
            self.kwargs,
            {
                name: value
                for name, value in self.unmapped_kwargs.items()
                if name not in consumed_names
            },
            self.setting_coverage,
        )

    def with_replaced_kwargs(self, kwargs: Mapping[str, Any]) -> BoundModuleSettings:
        """Return this binding with the function kwargs replaced."""
        return BoundModuleSettings(
            kwargs,
            self.unmapped_kwargs,
            self.setting_coverage,
        )


class UnmappedModuleSettingsError(ValueError):
    """Raised when enabled module settings are not mapped or explicitly ignored."""

    def __init__(self, settings: tuple[ModuleSettingRowRecord, ...]) -> None:
        self.settings = settings
        rendered = "; ".join(
            (
                f"{setting.module_name}({setting.module_num}).{setting.setting_name}={setting.value!r}"
                for setting in settings
            )
        )
        super().__init__(
            f"Enabled CellProfiler modules have unmapped settings. Add a module settings binding hook or an explicit typed ignore: {rendered}"
        )
