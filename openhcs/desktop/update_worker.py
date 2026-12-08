"""Out-of-process OpenHCS environment update and restart worker."""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import deque
from dataclasses import asdict, dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath

from openhcs import desktop_deployment_cli
from openhcs.desktop.update_progress_contracts import (
    DesktopUpdatePhase,
    DesktopUpdateProgressReporterABC,
    DesktopUpdateProgressUnavailable,
    ResolvedProcessLaunchSpec,
    _restart_saved_session,
    _write_update_error,
)
from openhcs.desktop.update_progress_window import DesktopUpdateProgressWindow


@dataclass(frozen=True, slots=True)
class DesktopUpdateExecution:
    """Result of mutation plus the deployment-owned successful restart target."""

    error_message: str | None = None
    restart_executable: str | None = None

    def for_execution_perform_update_transaction(self, arguments: argparse.Namespace, progress: DesktopUpdateProgressReporterABC, detached_launch_spec: ResolvedProcessLaunchSpec) -> int:
        """Handle execution presence for _perform_update_transaction."""
        if self.error_message is not None:
            _recover_from_failure(self.error_message, arguments, progress=progress, launch_spec=detached_launch_spec)
            return 1
        progress.phase(DesktopUpdatePhase.RESTARTING)
        restart_error = _restart_saved_session(arguments, launch_spec=detached_launch_spec, restart_executable=self.restart_executable)
        if restart_error is not None:
            _recover_from_failure(restart_error, arguments, progress=progress, launch_spec=detached_launch_spec, restart_executable=self.restart_executable)
            return 1
        progress.complete()
        return 0


@dataclass(frozen=True, slots=True)
class DesktopPackageContractFields:
    """Shared package-install policy fields serialized for installers and updates."""

    package_requirement: str
    binary_only_packages: str
    package_source_override_variables: str

    def validate_package_source_override_variables(
        self,
        *,
        error_message: str,
    ) -> None:
        if not re.fullmatch(
            r"[A-Z][A-Z0-9_]*(?:,[A-Z][A-Z0-9_]*)*",
            self.package_source_override_variables,
        ):
            raise ValueError(error_message)


@dataclass(frozen=True, slots=True)
class DesktopUpdatePlan(DesktopPackageContractFields):
    """Serializable staged-environment transaction consumed by this worker."""

    update_executable: str
    base_python_executable: str
    previous_environment: str
    candidate_environment: str
    candidate_python_executable: str
    expected_version: str
    installation_pointer: str

    @staticmethod
    def _absolute_path(value: str, *, description: str):
        windows_path = PureWindowsPath(value)
        if windows_path.is_absolute():
            return windows_path
        posix_path = PurePosixPath(value)
        if posix_path.is_absolute():
            return posix_path
        raise ValueError(f"Desktop update {description} must be absolute.")

    def validate(self) -> None:
        previous = self._absolute_path(
            self.previous_environment,
            description="previous environment",
        )
        candidate = self._absolute_path(
            self.candidate_environment,
            description="candidate environment",
        )
        candidate_python = self._absolute_path(
            self.candidate_python_executable,
            description="candidate Python executable",
        )
        for value, description in (
            (self.update_executable, "package manager executable"),
            (self.base_python_executable, "base Python executable"),
            (self.installation_pointer, "installation pointer"),
        ):
            self._absolute_path(value, description=description)
        if type(previous) is not type(candidate) or type(candidate) is not type(
            candidate_python
        ):
            raise ValueError("Desktop update paths use inconsistent path semantics.")
        if previous.parent != candidate.parent:
            raise ValueError(
                "Desktop update candidate must be beside the current environment."
            )
        if previous == candidate:
            raise ValueError(
                "Desktop update candidate must differ from the current environment."
            )
        if candidate not in candidate_python.parents:
            raise ValueError(
                "Desktop update candidate Python must belong to the candidate "
                "environment."
            )
        if not re.fullmatch(
            r"[A-Za-z0-9][A-Za-z0-9_.-]*"
            r"(?:\[[A-Za-z0-9_.-]+(?:,[A-Za-z0-9_.-]+)*\])?"
            r"==[A-Za-z0-9.*+!_-]+",
            self.package_requirement,
        ):
            raise ValueError("Desktop update package requirement is unsafe.")
        if not re.fullmatch(
            r"[A-Za-z0-9][A-Za-z0-9_.-]*(?:,[A-Za-z0-9][A-Za-z0-9_.-]*)*",
            self.binary_only_packages,
        ):
            raise ValueError("Desktop update native-wheel policy is unsafe.")
        self.validate_package_source_override_variables(
            error_message="Desktop update package-source override variables are unsafe."
        )
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9.*+!_-]+", self.expected_version):
            raise ValueError("Desktop update expected version is unsafe.")

    def write(self, path: Path) -> None:
        self.validate()
        path.write_text(json.dumps(asdict(self), sort_keys=True), encoding="utf-8")

    def create_environment_command(self) -> list[str]:
        """Create the empty candidate through the declared package manager."""

        return [
            self.update_executable,
            "--no-config",
            "venv",
            "--python",
            self.base_python_executable,
            self.candidate_environment,
        ]

    def install_command(self) -> list[str]:
        """Install the pinned product into the candidate through uv."""

        return [
            self.update_executable,
            "--no-config",
            "pip",
            "install",
            "--python",
            self.candidate_python_executable,
            "--no-cache",
            "--only-binary",
            self.binary_only_packages,
            "--upgrade",
            self.package_requirement,
        ]

    def dependency_check_command(self) -> list[str]:
        """Verify the candidate through the same package manager."""

        return [
            self.update_executable,
            "--no-config",
            "pip",
            "check",
            "--python",
            self.candidate_python_executable,
        ]

    def child_environment(self) -> dict[str, str]:
        """Project a managed child environment from the serialized policy."""

        environment = os.environ.copy()
        for variable in self.package_source_override_variables.split(","):
            environment.pop(variable, None)
        return environment

    @classmethod
    def read(cls, path: Path) -> DesktopUpdatePlan:
        payload = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(payload, dict) or set(payload) != {
            field.name for field in cls.__dataclass_fields__.values()
        }:
            raise ValueError("Desktop update plan has an invalid schema.")
        if any(not isinstance(value, str) for value in payload.values()):
            raise TypeError("Desktop update plan values must be strings.")
        plan = cls(**payload)
        plan.validate()
        return plan


def _deployment_restart_executable(output: str) -> str:
    """Read the restart target published by the platform desktop deployment."""

    reports: list[dict[str, object]] = []
    for line in output.splitlines():
        try:
            payload = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(payload, dict) and "restart_executable" in payload:
            reports.append(payload)
    if len(reports) != 1:
        raise ValueError(
            "Desktop deployment did not publish exactly one restart executable."
        )
    restart_executable = reports[0]["restart_executable"]
    if not isinstance(restart_executable, str) or not restart_executable.strip():
        raise ValueError("Desktop deployment published an invalid restart executable.")
    if not (
        Path(restart_executable).is_absolute()
        or PureWindowsPath(restart_executable).is_absolute()
    ):
        raise ValueError("Desktop deployment published a relative restart executable.")
    return restart_executable


def _wait_for_parent_exit(
    parent_pid: int,
    *,
    timeout_seconds: float = 60.0,
) -> bool:
    if os.name == "nt":
        synchronize = 0x00100000
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        handle = kernel32.OpenProcess(synchronize, False, parent_pid)
        if not handle:
            return True
        try:
            wait_object_0 = 0
            return (
                kernel32.WaitForSingleObject(handle, int(timeout_seconds * 1000))
                == wait_object_0
            )
        finally:
            kernel32.CloseHandle(handle)

    deadline = time.monotonic() + timeout_seconds
    while True:
        try:
            os.kill(parent_pid, 0)
        except ProcessLookupError:
            return True
        except PermissionError:
            return False
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.1)


class _DesktopUpdateStageError(RuntimeError):
    """One candidate preparation or publication command failed."""


def _run_required_stage(
    command: list[str],
    *,
    failure_message: str,
    environment: dict[str, str],
    launch_spec: ResolvedProcessLaunchSpec,
    progress: DesktopUpdateProgressReporterABC,
) -> str:
    returncode, detail = _run_process_with_progress(
        command,
        environment=environment,
        launch_spec=launch_spec,
        progress=progress,
    )
    if returncode != 0:
        suffix = f"\n\n{detail[-4000:]}" if detail else ""
        raise _DesktopUpdateStageError(
            f"{failure_message} (exit code {returncode}).{suffix}"
        )
    return detail


def _run_update(
    plan: DesktopUpdatePlan,
    *,
    launch_spec: ResolvedProcessLaunchSpec,
    progress: DesktopUpdateProgressReporterABC,
) -> DesktopUpdateExecution:
    """Build, verify, and publish a replacement without mutating the live env."""

    plan.validate()
    environment = plan.child_environment()
    candidate = Path(plan.candidate_environment)
    try:
        candidate.mkdir()
    except FileExistsError:
        return DesktopUpdateExecution(
            error_message=(
                "OpenHCS refused to reuse an existing update candidate: " f"{candidate}"
            )
        )

    published = False
    try:
        progress.phase(DesktopUpdatePhase.PREPARING_ENVIRONMENT)
        _run_required_stage(
            plan.create_environment_command(),
            failure_message="OpenHCS could not create the replacement environment",
            environment=environment,
            launch_spec=launch_spec,
            progress=progress,
        )

        progress.phase(DesktopUpdatePhase.INSTALLING)
        _run_required_stage(
            plan.install_command(),
            failure_message="OpenHCS update failed",
            environment=environment,
            launch_spec=launch_spec,
            progress=progress,
        )

        progress.phase(DesktopUpdatePhase.VERIFYING)
        for command, failure_message in (
            (
                plan.dependency_check_command(),
                "The replacement environment has inconsistent dependencies",
            ),
            (
                [
                    plan.candidate_python_executable,
                    "-c",
                    (
                        "from importlib.metadata import version;"
                        "import sys;"
                        "sys.exit(0 if version('openhcs') == sys.argv[1] else 1)"
                    ),
                    plan.expected_version,
                ],
                (
                    "The replacement environment did not report OpenHCS "
                    f"{plan.expected_version}"
                ),
            ),
        ):
            _run_required_stage(
                command,
                failure_message=failure_message,
                environment=environment,
                launch_spec=launch_spec,
                progress=progress,
            )

        progress.phase(DesktopUpdatePhase.REFRESHING_DESKTOP)
        detail = _run_required_stage(
            [
                plan.candidate_python_executable,
                "-I",
                "-m",
                desktop_deployment_cli.__name__,
                f"--installation-pointer={plan.installation_pointer}",
                "--json",
            ],
            failure_message=(
                "OpenHCS could not publish the verified replacement environment"
            ),
            environment=environment,
            launch_spec=launch_spec,
            progress=progress,
        )
        published = True
        try:
            restart_executable = _deployment_restart_executable(detail)
        except ValueError as exc:
            return DesktopUpdateExecution(
                error_message=(
                    "OpenHCS published the update, but desktop deployment returned "
                    f"an invalid restart target: {exc} Re-run the official installer "
                    "to repair the desktop integration."
                )
            )
        return DesktopUpdateExecution(restart_executable=restart_executable)
    except (OSError, _DesktopUpdateStageError, ValueError) as exc:
        return DesktopUpdateExecution(error_message=str(exc))
    finally:
        if not published:
            try:
                shutil.rmtree(candidate)
            except FileNotFoundError:
                pass
            except OSError as exc:
                progress.output(
                    "Could not remove the unpublished update candidate "
                    f"{candidate}: {exc}"
                )


def _run_process_with_progress(
    command: list[str],
    *,
    environment: dict[str, str],
    launch_spec: ResolvedProcessLaunchSpec,
    progress: DesktopUpdateProgressReporterABC,
) -> tuple[int, str]:
    """Run one worker command while reporting its real merged output."""

    process = subprocess.Popen(
        command,
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
        bufsize=1,
        **launch_spec.popen_arguments(),
    )
    tail: deque[str] = deque(maxlen=200)
    if process.stdout is not None:
        for line in process.stdout:
            message = line.rstrip("\r\n")
            if message:
                progress.output(message)
                tail.append(message)
    return process.wait(), "\n".join(tail)[-4000:]


def parse_arguments(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--parent-pid", required=True, type=int)
    parser.add_argument("--session-directory", required=True, type=Path)
    parser.add_argument("--update-plan-file", required=True, type=Path)
    parser.add_argument("--restart-executable", required=True)
    parser.add_argument("--restart-argument", action="append", default=[])
    parser.add_argument("--progress-theme-file", required=True, type=Path)
    parser.add_argument("--progress-brand-file", required=True, type=Path)
    parser.add_argument("--error-file", required=True, type=Path)
    parser.add_argument("--restore-option", required=True)
    parser.add_argument("--background-creationflags", required=True, type=int)
    parser.add_argument("--background-start-new-session", action="store_true")
    parser.add_argument("--detached-creationflags", required=True, type=int)
    parser.add_argument("--detached-start-new-session", action="store_true")
    return parser.parse_args(argv)


def _recover_from_failure(
    error_message: str,
    arguments: argparse.Namespace,
    *,
    progress: DesktopUpdateProgressReporterABC,
    launch_spec: ResolvedProcessLaunchSpec,
    reopen_available: bool = True,
    restart_executable: str | None = None,
) -> None:
    _write_update_error(arguments.error_file, error_message)
    response = progress.failure(error_message)
    if not reopen_available:
        return
    response.recover(
        error_message,
        arguments,
        launch_spec=launch_spec,
        restart_executable=restart_executable,
    )


def _perform_update_transaction(
    arguments: argparse.Namespace,
    *,
    progress: DesktopUpdateProgressReporterABC,
    background_launch_spec: ResolvedProcessLaunchSpec,
    detached_launch_spec: ResolvedProcessLaunchSpec,
) -> int:
    """Execute the real update transaction from the progress UI worker thread."""

    progress.phase(DesktopUpdatePhase.WAITING_FOR_APPLICATION)
    if not _wait_for_parent_exit(arguments.parent_pid):
        error_message = (
            "OpenHCS did not close within 60 seconds, so the update was "
            "cancelled before modifying the environment. The existing application "
            "remains open."
        )
        _recover_from_failure(
            error_message,
            arguments,
            progress=progress,
            launch_spec=detached_launch_spec,
            reopen_available=False,
        )
        return 2

    execution = _run_update(
        DesktopUpdatePlan.read(arguments.update_plan_file),
        launch_spec=background_launch_spec,
        progress=progress,
    )
    return execution.for_execution_perform_update_transaction(arguments, progress, detached_launch_spec)


def _perform_update(
    arguments: argparse.Namespace,
    *,
    progress: DesktopUpdateProgressReporterABC,
    background_launch_spec: ResolvedProcessLaunchSpec,
    detached_launch_spec: ResolvedProcessLaunchSpec,
) -> int:
    """Convert every unexpected orchestration exception into visible recovery."""

    try:
        return _perform_update_transaction(
            arguments,
            progress=progress,
            background_launch_spec=background_launch_spec,
            detached_launch_spec=detached_launch_spec,
        )
    except Exception as exc:
        error_message = f"OpenHCS could not complete the update: {exc}"
        _recover_from_failure(
            error_message,
            arguments,
            progress=progress,
            launch_spec=detached_launch_spec,
        )
        return 1


def main(argv: list[str] | None = None) -> int:
    raw_arguments = sys.argv[1:] if argv is None else argv
    arguments = parse_arguments(raw_arguments)
    background_launch_spec = ResolvedProcessLaunchSpec(
        creationflags=arguments.background_creationflags,
        start_new_session=arguments.background_start_new_session,
    )
    detached_launch_spec = ResolvedProcessLaunchSpec(
        creationflags=arguments.detached_creationflags,
        start_new_session=arguments.detached_start_new_session,
    )
    try:
        progress = DesktopUpdateProgressWindow.create(
            theme_document=arguments.progress_theme_file,
            brand_document=arguments.progress_brand_file,
        )
    except DesktopUpdateProgressUnavailable as exc:
        error_message = str(exc)
        _write_update_error(arguments.error_file, error_message)
        if _wait_for_parent_exit(arguments.parent_pid):
            restart_error = _restart_saved_session(
                arguments,
                launch_spec=detached_launch_spec,
            )
            if restart_error is not None:
                _write_update_error(
                    arguments.error_file,
                    f"{error_message}\n\n{restart_error}",
                )
        return 3
    return progress.run(
        lambda: _perform_update(
            arguments,
            progress=progress,
            background_launch_spec=background_launch_spec,
            detached_launch_spec=detached_launch_spec,
        )
    )


if __name__ == "__main__":
    raise SystemExit(main())
