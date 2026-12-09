from __future__ import annotations

import argparse
import json
import os
import re
from dataclasses import asdict, dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath

from openhcs_desktop_contract.update_progress_contracts import (
    DesktopUpdatePhase,
    DesktopUpdateProgressReporterABC,
    ResolvedProcessLaunchSpec,
    _restart_saved_session,
    _write_update_error,
)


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
