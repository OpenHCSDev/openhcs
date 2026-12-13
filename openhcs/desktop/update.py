"""OpenHCS contract-backed automatic desktop updater built on ``arraypipe.desktop.update``."""

from __future__ import annotations

import json
import os
import shutil
import sys
from dataclasses import dataclass
from importlib.metadata import PackageNotFoundError, distribution
from pathlib import Path

import openhcs_desktop_contract
import openhcs_desktop_contract.update_worker
from openhcs_desktop_contract.installation import DESKTOP_INSTALL_PROFILE
from openhcs_desktop_contract.update_plan import DesktopUpdatePlan
from openhcs_desktop_contract.update_progress_contracts import (
    DesktopUpdateProgressTheme,
)
from packaging.version import Version

from arraypipe.application import Application
from arraypipe.desktop.deployment import (
    DesktopDeployment,
    DesktopDeploymentContext,
    DesktopDeploymentError,
)
from arraypipe.desktop.restart_session import (
    DesktopRestartEnvironment,
    DesktopRestartSession,
)
from arraypipe.desktop.update import (
    DesktopUpdate,
    DesktopUpdateError,
    DesktopUpdateService,
)
from openhcs.resources.brand import BrandAsset, brand_asset_path

_UPDATE_PLAN_DOCUMENT_NAME = "desktop-update-plan.json"
_PROGRESS_THEME_DOCUMENT_NAME = "desktop-update-theme.json"
_PROGRESS_BRAND_DOCUMENT_NAME = "desktop-update-brand.png"


@dataclass(frozen=True, slots=True)
class DesktopRuntimeEnvironment:
    """Validated installed virtual environment that owns the running OpenHCS GUI."""

    python_executable: Path
    desktop_restart_environment: DesktopRestartEnvironment
    environment_root: Path
    installation_pointer: Path | None = None

    @staticmethod
    def _environment_entry_path(path: Path) -> Path:
        """Resolve directory indirection while preserving a venv entry symlink."""
        return path.parent.resolve() / path.name

    @classmethod
    def current(cls) -> DesktopRuntimeEnvironment:
        restart = DesktopRestartEnvironment.current()
        python_executable = Path(sys.executable).absolute()
        environment_root = Path(sys.prefix).resolve()
        base_prefix = Path(sys.base_prefix).resolve()
        if environment_root == base_prefix:
            raise DesktopUpdateError(
                "Automatic updates require OpenHCS to run from a virtual "
                "environment. Use the official installer or release instructions "
                "for this installation."
            )
        if not python_executable.is_file() or not cls._environment_entry_path(
            python_executable
        ).is_relative_to(environment_root):
            raise DesktopUpdateError(
                "The running Python executable does not belong to the OpenHCS "
                f"virtual environment: {python_executable}"
            )
        if (
            not restart.worker_python_executable.is_file()
            or restart.worker_python_executable.is_relative_to(environment_root)
        ):
            raise DesktopUpdateError(
                "Automatic updates require a base Python interpreter outside "
                "the OpenHCS environment. Use the official installer or release "
                "instructions to update this installation."
            )

        installed_distribution = distribution("openhcs")
        distribution_root = Path(installed_distribution.locate_file("")).resolve()
        direct_url_text = installed_distribution.read_text("direct_url.json")
        if direct_url_text is not None:
            try:
                direct_url = json.loads(direct_url_text)
            except json.JSONDecodeError as exc:
                raise DesktopUpdateError(
                    "The installed OpenHCS distribution has invalid origin metadata."
                ) from exc
            if not isinstance(direct_url, dict):
                raise DesktopUpdateError(
                    "The installed OpenHCS distribution has invalid origin metadata."
                )
            directory_info = direct_url.get("dir_info")
            if (
                isinstance(directory_info, dict)
                and directory_info.get("editable") is True
            ):
                raise DesktopUpdateError(
                    "Automatic updates are disabled for editable or source checkouts. "
                    "Use the official release instructions for this installation."
                )
        if not distribution_root.is_relative_to(environment_root):
            raise DesktopUpdateError(
                "Automatic updates are disabled for editable or source checkouts. "
                "Use the official release instructions for this installation."
            )
        if not os.access(environment_root, os.W_OK):
            raise DesktopUpdateError(
                f"The OpenHCS environment is not writable: {environment_root}"
            )

        raw_installation_pointer = os.environ.get(
            Application.active().mcp_installation_pointer_variable()
        )
        installation_pointer = (
            None
            if raw_installation_pointer is None
            else Path(raw_installation_pointer).expanduser()
        )
        if installation_pointer is not None and not installation_pointer.is_absolute():
            raise DesktopUpdateError(
                "The native installer launcher supplied a relative installation "
                "pointer. Re-run the official installer to repair this installation."
            )

        return cls(
            python_executable=python_executable,
            desktop_restart_environment=restart,
            environment_root=environment_root,
            installation_pointer=installation_pointer,
        )

    def update_plan(self, latest_version: Version) -> DesktopUpdatePlan:
        if self.installation_pointer is None:
            raise DesktopUpdateError(
                "Automatic updates require an installation created by the official "
                "Windows or macOS installer. Open the release page to update this "
                "environment manually."
            )
        try:
            context = DesktopDeploymentContext.from_runtime(
                self.installation_pointer,
                environment_root=self.environment_root,
            )
            candidate = DesktopDeployment.current().update_candidate(context)
        except DesktopDeploymentError as exc:
            raise DesktopUpdateError(str(exc)) from exc
        try:
            install_profile = DESKTOP_INSTALL_PROFILE.select(
                distribution("openhcs").metadata["Name"],
                latest_version,
            )
        except (PackageNotFoundError, KeyError, TypeError, ValueError) as exc:
            raise DesktopUpdateError(
                "The installed desktop profile is missing or invalid. Re-run the "
                "official installer to repair this installation."
            ) from exc
        return DesktopUpdatePlan(
            update_executable=str(context.uv_executable),
            base_python_executable=str(
                self.desktop_restart_environment.worker_python_executable
            ),
            previous_environment=str(self.environment_root),
            candidate_environment=str(candidate.root),
            candidate_python_executable=str(candidate.python_executable),
            package_requirement=install_profile.package_requirement,
            binary_only_packages=install_profile.profile.binary_only_argument,
            package_source_override_variables=(
                DESKTOP_INSTALL_PROFILE.package_source_override_argument
            ),
            expected_version=str(latest_version),
            installation_pointer=str(self.installation_pointer),
        )


@dataclass(frozen=True, slots=True)
class OpenHCSDesktopRestartSession(DesktopRestartSession):
    """Desktop restart session carrying OpenHCS native-updater worker and brand assets."""

    @property
    def worker_document(self) -> Path:
        """The update worker inside this session's copy of its runtime-free package."""
        return (
            self.directory
            / openhcs_desktop_contract.__name__
            / Path(openhcs_desktop_contract.update_worker.__file__).name
        )

    @property
    def update_plan_document(self) -> Path:
        return self.directory / _UPDATE_PLAN_DOCUMENT_NAME

    @property
    def progress_theme_document(self) -> Path:
        return self.directory / _PROGRESS_THEME_DOCUMENT_NAME

    @property
    def progress_brand_document(self) -> Path:
        return self.directory / _PROGRESS_BRAND_DOCUMENT_NAME

    def write_update_assets(self, main_window) -> None:
        # The worker runs under the base interpreter while this environment is
        # replaced, so it carries its whole (standard-library) package with it.
        shutil.copytree(
            Path(openhcs_desktop_contract.__file__).parent,
            self.worker_document.parent,
            ignore=shutil.ignore_patterns("__pycache__"),
        )
        color_scheme = main_window.service_adapter.get_current_color_scheme()
        DesktopUpdateProgressTheme(
            window_bg=color_scheme.to_hex(color_scheme.window_bg),
            panel_bg=color_scheme.to_hex(color_scheme.panel_bg),
            text_primary=color_scheme.to_hex(color_scheme.text_primary),
            text_secondary=color_scheme.to_hex(color_scheme.text_secondary),
            text_accent=color_scheme.to_hex(color_scheme.text_accent),
            border_color=color_scheme.to_hex(color_scheme.border_color),
            button_bg=color_scheme.to_hex(color_scheme.button_normal_bg),
            button_text=color_scheme.to_hex(color_scheme.button_text),
            error_color=color_scheme.to_hex(color_scheme.status_error),
            progress_color=color_scheme.to_hex(color_scheme.progress_fill),
        ).write(self.progress_theme_document)
        shutil.copyfile(
            brand_asset_path(BrandAsset.ICON_RASTER),
            self.progress_brand_document,
        )


def start_openhcs_update(
    update_service: DesktopUpdateService,
    update: DesktopUpdate,
    *,
    runtime: DesktopRuntimeEnvironment,
    session: OpenHCSDesktopRestartSession,
    parent_pid: int | None = None,
) -> bool:
    """Launch the detached OpenHCS contract updater that waits for this GUI to close."""
    if not update.update_available:
        raise DesktopUpdateError("The selected release is not newer than OpenHCS.")
    missing_documents = tuple(
        path.name
        for path in (
            session.worker_document,
            session.progress_theme_document,
            session.progress_brand_document,
        )
        if not path.is_file()
    )
    if missing_documents:
        raise DesktopUpdateError(
            "The saved update session is incomplete: "
            + ", ".join(missing_documents)
        )
    plan = runtime.update_plan(update.latest_version)
    plan.write(session.update_plan_document)
    return update_service.launch_detached_update_worker(
        worker_document=session.worker_document,
        session=session,
        restart_environment=runtime.desktop_restart_environment,
        extra_arguments=(
            "--update-plan-file",
            str(session.update_plan_document),
            "--progress-theme-file",
            str(session.progress_theme_document),
            "--progress-brand-file",
            str(session.progress_brand_document),
        ),
        parent_pid=parent_pid,
    )
