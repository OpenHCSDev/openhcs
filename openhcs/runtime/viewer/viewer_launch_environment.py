"""Viewer launch session context and Qt environment policy."""

from __future__ import annotations

import platform
import sys
from abc import ABC
from collections.abc import Mapping, MutableMapping
from dataclasses import dataclass, field
from enum import Enum
from typing import ClassVar, Self


class QtPlatformName(Enum):
    """Qt platform plugin names used by detached viewer processes."""

    COCOA = ("cocoa", True)
    XCB = ("xcb", True)
    OFFSCREEN = ("offscreen", False)

    def __new__(
        cls,
        value: str,
        supports_interactive_viewer: bool,
    ) -> Self:
        member = object.__new__(cls)
        member._value_ = value
        member.supports_interactive_viewer = supports_interactive_viewer
        return member

    def interactive_viewer_platform(
        self,
        default: Self | None,
    ) -> Self | None:
        """Resolve this declared plugin for an interactive viewer launch."""

        return self if self.supports_interactive_viewer else default

    @classmethod
    def resolve_interactive_viewer_platform(
        cls,
        current_value: str,
        default: Self | None,
    ) -> Self | None:
        """Resolve a declared Qt plugin without replacing unknown plugins."""

        try:
            current_platform = cls(current_value)
        except ValueError:
            return None
        return current_platform.interactive_viewer_platform(default)


class ViewerProcessPlatform(Enum):
    """Host platform family for detached viewer launch behavior."""

    WINDOWS = ("win32", None, None, {})
    DARWIN = ("Darwin", "Darwin", QtPlatformName.COCOA, {})
    LINUX = (
        "Linux",
        "Linux",
        QtPlatformName.XCB,
        {
            "QT_X11_NO_MITSHM": "1",
            "vblank_mode": "0",
        },
    )
    OTHER = ("other", None, None, {})

    def __new__(
        cls,
        value: str,
        system_name: str | None,
        qpa_platform: QtPlatformName | None,
        always_set: Mapping[str, str],
    ) -> ViewerProcessPlatform:
        member = object.__new__(cls)
        member._value_ = value
        member.system_name = system_name
        member.qpa_platform = qpa_platform
        member.always_set = dict(always_set)
        return member

    @classmethod
    def current(cls) -> ViewerProcessPlatform:
        if sys.platform == cls.WINDOWS.value:
            return cls.WINDOWS
        system_name = platform.system()
        for platform_family in cls:
            if platform_family.system_name == system_name:
                return platform_family
        return cls.OTHER

    def qt_environment_policy(self) -> ViewerQtPlatformEnvironmentPolicy:
        return ViewerQtPlatformEnvironmentPolicy(
            qpa_platform=self.qpa_platform,
            always_set=self.always_set,
        )


class ViewerLaunchSession(ABC):
    """Where a detached viewer's graphical session comes from; each source is a subclass."""

    graphical: ClassVar[bool] = True
    """A graphical session is available to the child process."""


class InheritedGraphicalSession(ViewerLaunchSession):
    """The launching process already owns a GUI session."""


class ProjectedGraphicalSession(ViewerLaunchSession):
    """A graphical environment validated by its owner is carried to the child."""


class HeadlessSession(ViewerLaunchSession):
    """No graphical session is available."""

    graphical = False


@dataclass(frozen=True, slots=True)
class ViewerLaunchContext:
    """Typed graphical-session context consumed by detached viewer launch."""

    session: type[ViewerLaunchSession]
    environment_overlay: Mapping[str, str] = field(default_factory=dict)
    environment_unset_keys: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "environment_overlay",
            dict(self.environment_overlay),
        )
        object.__setattr__(
            self,
            "environment_unset_keys",
            tuple(self.environment_unset_keys),
        )

    @classmethod
    def inherited_graphical_session(cls) -> ViewerLaunchContext:
        """Declare that the launching process already owns a GUI session."""
        return cls(InheritedGraphicalSession)

    @classmethod
    def projected_graphical_session(
        cls,
        environment: Mapping[str, str],
    ) -> ViewerLaunchContext:
        """Carry a graphical environment already validated by its owner."""

        environment_overlay = dict(environment)
        qpa_platform = environment_overlay.get("QT_QPA_PLATFORM")
        environment_unset_keys: tuple[str, ...] = ()
        if qpa_platform == QtPlatformName.OFFSCREEN.value:
            environment_overlay.pop("QT_QPA_PLATFORM")
            environment_unset_keys = ("QT_QPA_PLATFORM",)
        return cls(
            ProjectedGraphicalSession,
            environment_overlay,
            environment_unset_keys,
        )

    @classmethod
    def headless(cls) -> ViewerLaunchContext:
        """Declare that no authoritative graphical session is available."""
        return cls(HeadlessSession)

    @property
    def graphical_session_available(self) -> bool:
        return self.session.graphical

    def child_environment(
        self,
        base_environment: Mapping[str, str],
    ) -> dict[str, str]:
        """Overlay projected GUI values onto the launching process environment."""
        environment = dict(base_environment)
        for key in self.environment_unset_keys:
            environment.pop(key, None)
        environment.update(self.environment_overlay)
        return environment


@dataclass(frozen=True, slots=True)
class ViewerQtPlatformEnvironmentPolicy:
    """Environment mutations for one viewer platform."""

    qpa_platform: QtPlatformName | None = None
    always_set: Mapping[str, str] = field(default_factory=dict)

    def apply_to(
        self,
        env: MutableMapping[str, str],
    ) -> MutableMapping[str, str]:
        qpa_environment_key = "QT_QPA_PLATFORM"
        current_value = env.get(qpa_environment_key)
        resolved_qpa_platform = (
            self.qpa_platform
            if current_value is None
            else QtPlatformName.resolve_interactive_viewer_platform(
                current_value,
                self.qpa_platform,
            )
        )
        if resolved_qpa_platform is not None:
            env[qpa_environment_key] = resolved_qpa_platform.value
        env.update(self.always_set)
        return env


@dataclass(frozen=True, slots=True)
class ViewerQtEnvironmentPolicy:
    """Apply viewer-safe Qt environment defaults for the current platform."""

    platform: ViewerProcessPlatform = field(
        default_factory=ViewerProcessPlatform.current
    )
    font_dpi: int | None = None

    def __post_init__(self) -> None:
        if self.font_dpi is not None and self.font_dpi <= 0:
            raise ValueError("Viewer Qt font DPI must be positive when provided.")

    @staticmethod
    def active_qt_plugin_path() -> str | None:
        """Return the active Qt binding's authoritative plugin directory."""

        try:
            from qtpy.QtCore import QLibraryInfo
        except ImportError:
            return None

        plugin_path = QLibraryInfo.path(QLibraryInfo.LibraryPath.PluginsPath)
        return plugin_path or None

    def apply_to(
        self,
        env: MutableMapping[str, str],
    ) -> MutableMapping[str, str]:
        self.platform.qt_environment_policy().apply_to(env)
        if self.font_dpi is not None:
            env["QT_FONT_DPI"] = str(self.font_dpi)
        plugin_path = self.active_qt_plugin_path()
        if plugin_path is not None:
            # Private plugin trees exported by dependencies such as OpenCV are
            # not interchangeable with the active Qt binding. Qt itself owns
            # the plugin directory used by the detached viewer.
            env.pop("QT_PLUGIN_PATH", None)
            env["QT_QPA_PLATFORM_PLUGIN_PATH"] = plugin_path
        return env
