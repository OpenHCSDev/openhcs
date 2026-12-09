"""Out-of-process OpenHCS environment update and restart worker."""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import shutil
import subprocess
import sys
import time
from collections import deque
from importlib.util import find_spec
from pathlib import Path, PureWindowsPath

# Run by path under the base interpreter (-I): its own package is the parent's child.
_PACKAGE_PARENT = str(Path(__file__).resolve().parents[1])
if _PACKAGE_PARENT not in sys.path:
    sys.path.insert(0, _PACKAGE_PARENT)

from openhcs_desktop_contract.update_plan import (
    DesktopUpdateExecution,
    DesktopUpdatePlan,
    _recover_from_failure,
)
from openhcs_desktop_contract.update_progress_contracts import (
    DesktopUpdatePhase,
    DesktopUpdateProgressReporterABC,
    DesktopUpdateProgressUnavailable,
    ResolvedProcessLaunchSpec,
    _restart_saved_session,
    _write_update_error,
)
from openhcs_desktop_contract.update_progress_window import DesktopUpdateProgressWindow


def _verified_module_name(module_name: str) -> str:
    """Return a verified dotted module name without eagerly importing it."""
    spec = find_spec(module_name)
    if spec is None:
        raise ModuleNotFoundError(module_name)
    return spec.name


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
                _verified_module_name("openhcs.desktop_deployment_cli"),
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
