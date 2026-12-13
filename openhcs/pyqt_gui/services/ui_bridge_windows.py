"""OpenHCS main-window providers for the UI bridge."""

from __future__ import annotations

from dataclasses import dataclass

from arraypipe.qt.services.ui_bridge_windows import MainWindowBridgeProviderSet

from openhcs.authoring.session.operations.application import (
    CheckForUpdates,
    ExitApplication,
    RestartApplication,
)


@dataclass(frozen=True, slots=True)
class OpenHCSMainWindowBridgeProviderSet(MainWindowBridgeProviderSet):
    """OpenHCS main-window provider set adding desktop update/restart/exit actions."""

    __replaces_registered__ = MainWindowBridgeProviderSet
    application_operations = (CheckForUpdates, RestartApplication, ExitApplication)
