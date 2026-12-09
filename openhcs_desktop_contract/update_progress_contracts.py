"""Desktop update progress contracts, theme, and failure recovery actions."""

from __future__ import annotations

import argparse
import json
import subprocess
from abc import ABC, abstractmethod
from dataclasses import asdict, dataclass
from enum import Enum
from pathlib import Path


class DesktopUpdatePhase(Enum):
    """Closed worker phases projected to the detached progress surface."""

    WAITING_FOR_APPLICATION = "Waiting for OpenHCS to close"
    PREPARING_ENVIRONMENT = "Preparing a replacement environment"
    INSTALLING = "Installing the OpenHCS update"
    VERIFYING = "Verifying the updated environment"
    REFRESHING_DESKTOP = "Refreshing launchers and application icons"
    RESTARTING = "Restarting OpenHCS"


class DesktopUpdateProgressMode(Enum):
    """Tk progress modes used by the detached update lifecycle."""

    ACTIVE = "indeterminate"
    COMPLETE = "determinate"


class DesktopUpdateFailureResponse(ABC):
    """The user's answer to a failed update, sent from the progress UI."""

    @staticmethod
    @abstractmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        """Carry out this failure recovery answer."""


class ReopenAfterFailedUpdate(DesktopUpdateFailureResponse):
    @staticmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        restart_error = _restart_saved_session(
            arguments,
            launch_spec=launch_spec,
            restart_executable=restart_executable,
        )
        if restart_error is not None:
            _write_update_error(
                arguments.error_file,
                f"{error_message}\n\n{restart_error}",
            )


class ExitAfterFailedUpdate(DesktopUpdateFailureResponse):
    @staticmethod
    def recover(
        error_message: str,
        arguments: argparse.Namespace,
        *,
        launch_spec: ResolvedProcessLaunchSpec,
        restart_executable: str | None,
    ) -> None:
        del error_message, arguments, launch_spec, restart_executable
        return None


class DesktopUpdateProgressUnavailable(RuntimeError):
    """Raised before mutation when the detached progress surface cannot start."""


@dataclass(frozen=True, slots=True)
class DesktopUpdateProgressTheme:
    """Environment-independent colours for the update progress window."""

    window_bg: str
    panel_bg: str
    text_primary: str
    text_secondary: str
    text_accent: str
    border_color: str
    button_bg: str
    button_text: str
    error_color: str
    progress_color: str

    def write(self, path: Path) -> None:
        path.write_text(json.dumps(asdict(self), sort_keys=True), encoding="utf-8")

    @classmethod
    def read(cls, path: Path) -> DesktopUpdateProgressTheme:
        payload = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(payload, dict):
            raise TypeError("Desktop update progress theme must be a JSON object.")
        return cls(**payload)


class DesktopUpdateProgressReporterABC(ABC):
    """Progress operations consumed by the authoritative update worker."""

    @abstractmethod
    def phase(self, phase: DesktopUpdatePhase) -> None:
        """Present one declared update phase."""

    @abstractmethod
    def output(self, message: str) -> None:
        """Present one line emitted by the active update command."""

    @abstractmethod
    def failure(self, message: str) -> type[DesktopUpdateFailureResponse]:
        """Present a failure and return the user's declared recovery action."""

    @abstractmethod
    def complete(self) -> None:
        """Close the progress surface after the replacement is published."""


@dataclass(frozen=True, slots=True)
class ResolvedProcessLaunchSpec:
    """Already-resolved subprocess arguments supplied by the running GUI."""

    creationflags: int
    start_new_session: bool

    def popen_arguments(self) -> dict[str, bool | int]:
        arguments: dict[str, bool | int] = {}
        if self.creationflags:
            arguments["creationflags"] = self.creationflags
        if self.start_new_session:
            arguments["start_new_session"] = True
        return arguments


def _restart(
    executable: str,
    arguments: list[str],
    *,
    session_directory: Path,
    restore_option: str,
    launch_spec: ResolvedProcessLaunchSpec,
) -> str | None:
    command = [
        executable,
        *arguments,
        restore_option,
        str(session_directory),
    ]
    kwargs: dict[str, object] = {
        "close_fds": True,
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.DEVNULL,
        "stderr": subprocess.DEVNULL,
    }
    kwargs.update(launch_spec.popen_arguments())
    try:
        subprocess.Popen(command, **kwargs)
    except OSError as exc:
        return f"OpenHCS could not reopen after the update: {exc}"
    return None


def _write_update_error(path: Path, message: str) -> None:
    path.write_text(message, encoding="utf-8")


def _restart_saved_session(
    arguments: argparse.Namespace,
    *,
    launch_spec: ResolvedProcessLaunchSpec,
    restart_executable: str | None = None,
) -> str | None:
    return _restart(
        (
            arguments.restart_executable
            if restart_executable is None
            else restart_executable
        ),
        arguments.restart_argument,
        session_directory=arguments.session_directory,
        restore_option=arguments.restore_option,
        launch_spec=launch_spec,
    )
