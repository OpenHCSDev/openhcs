"""Asynchronous discovery and safe handoff for OpenHCS desktop updates."""

from __future__ import annotations

import json
import os
import platform
import shutil
import subprocess
import sys
from abc import ABC
from collections.abc import Callable
from dataclasses import dataclass
from importlib.metadata import PackageNotFoundError, distribution
from pathlib import Path
from typing import ClassVar
from urllib.parse import urlparse

import openhcs_desktop_contract
import openhcs_desktop_contract.update_worker
from openhcs_desktop_contract.installation import DESKTOP_INSTALL_PROFILE
from openhcs_desktop_contract.update_plan import DesktopUpdatePlan
from openhcs_desktop_contract.update_progress_contracts import (
    DesktopUpdateProgressTheme,
)
from packaging.version import InvalidVersion, Version
from PySide6.QtCore import QByteArray, QObject, QUrl, Signal
from PySide6.QtGui import QDesktopServices
from PySide6.QtNetwork import QNetworkAccessManager, QNetworkReply, QNetworkRequest
from PySide6.QtWidgets import QMessageBox
from zmqruntime.process_launch import BackgroundProcessLaunchPolicy

from arraypipe.desktop.restart_session import (
    UPDATE_SESSION_ARGUMENT,
    DesktopRestartEnvironment,
    DesktopRestartError,
    DesktopRestartSession,
)
from arraypipe.mcp.bootstrap import mcp_installation_pointer_environment_variable
from arraypipe.qt.services.service_adapter import PyQtServiceAdapter
from openhcs import __version__ as OPENHCS_VERSION
from openhcs.desktop.deployment import (
    DesktopDeployment,
    DesktopDeploymentContext,
    DesktopDeploymentError,
)
from openhcs.resources.brand import BrandAsset, brand_asset_path

LATEST_RELEASE_API_URL = (
    "https://api.github.com/repos/OpenHCSDev/openhcs/releases/latest"
)
_OFFICIAL_RELEASE_HOST = "github.com"
_OFFICIAL_RELEASE_PATH = "/OpenHCSDev/openhcs/releases/"
_UPDATE_PLAN_DOCUMENT_NAME = "desktop-update-plan.json"
_PROGRESS_THEME_DOCUMENT_NAME = "desktop-update-theme.json"
_PROGRESS_BRAND_DOCUMENT_NAME = "desktop-update-brand.png"


class DesktopUpdateError(DesktopRestartError):
    """Raised when official release metadata cannot produce a safe update."""


class DesktopUpdateCheckOrigin(ABC):
    """User-visible context that requested one release check."""

    quiet: ClassVar[bool]
    """Only an available update is shown; "up to date" and failures are logged."""

    @classmethod
    def answer_quiet(cls, failure: DesktopUpdateCheckFailure, owner, logger) -> None:
        """Answer quiet branch on openhcs.desktop.update.DesktopUpdateCheckOrigin."""
        logger.warning("Startup OpenHCS update check failed: %s", failure.message)

    @classmethod
    def handle_on_update_check_completed(cls, owner, update) -> None:
        """Dispatch behavior for _on_update_check_completed."""
        pass


class ExplicitUpdateCheck(DesktopUpdateCheckOrigin):
    """The user asked for the check."""

    quiet = False

    @classmethod
    def answer_quiet(cls, failure: DesktopUpdateCheckFailure, owner, logger) -> None:
        owner.status_message.emit("OpenHCS update check failed")
        owner.desktop_update_presenter.show_warning(
            f"OpenHCS could not check the official release service.\n\n{failure.message}"
        )

    @classmethod
    def handle_on_update_check_completed(cls, owner, update) -> None:
        owner.status_message.emit("OpenHCS is up to date")
        owner.desktop_update_presenter.show_up_to_date(update)


class StartupUpdateCheck(DesktopUpdateCheckOrigin):
    """The application checked on its own after startup."""

    quiet = True


@dataclass(frozen=True, slots=True)
class DesktopRuntimeEnvironment:
    """Validated installed virtual environment that owns the running GUI."""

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
            mcp_installation_pointer_environment_variable()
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


@dataclass(frozen=True, slots=True)
class DesktopUpdate:
    """One installed-to-release comparison and its verified handoff URL."""

    installed_version: Version
    latest_version: Version
    release_url: str
    handoff_url: str
    has_native_installer: bool

    @property
    def update_available(self) -> bool:
        return self.latest_version > self.installed_version


@dataclass(frozen=True, slots=True)
class DesktopUpdateCheckResult:
    """Successful update check plus the context that requested it."""

    update: DesktopUpdate
    origin: type[DesktopUpdateCheckOrigin]


@dataclass(frozen=True, slots=True)
class DesktopUpdateCheckFailure:
    """Failed update check plus the context that requested it."""

    message: str
    origin: type[DesktopUpdateCheckOrigin]


class DesktopUpdateDialogPresenter:
    """Present update decisions with the application's shared dialog theme."""

    def __init__(
        self,
        dialog_service: PyQtServiceAdapter,
    ) -> None:
        self._dialog_service = dialog_service

    def show_up_to_date(self, update: DesktopUpdate) -> None:
        """Report an explicit check that found no newer stable release."""
        self._dialog_service.create_message_box(
            icon=QMessageBox.Icon.Information,
            title="OpenHCS Updates",
            text=f"OpenHCS {update.installed_version} is the latest stable release.",
            buttons=QMessageBox.StandardButton.Ok,
            default_button=QMessageBox.StandardButton.Ok,
        ).exec()

    def confirm_update(self, update: DesktopUpdate) -> bool:
        """Ask before saving, closing, and updating the running environment."""
        response = QMessageBox.StandardButton(
            self._dialog_service.create_message_box(
                icon=QMessageBox.Icon.Question,
                title="OpenHCS Update Available",
                text=(
                    f"OpenHCS {update.latest_version} is available "
                    f"(installed: {update.installed_version}).\n\n"
                    "Install the update now? OpenHCS will save the complete working "
                    "session and edit history, close, verify a replacement "
                    "environment, then switch over and restore the session."
                ),
                buttons=(
                    QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.Cancel
                ),
                default_button=QMessageBox.StandardButton.Yes,
            ).exec()
        )
        return response == QMessageBox.StandardButton.Yes

    def show_warning(self, message: str) -> None:
        """Report a user-requested update failure."""
        self._dialog_service.create_message_box(
            icon=QMessageBox.Icon.Warning,
            title="OpenHCS Updates",
            text=message,
            buttons=QMessageBox.StandardButton.Ok,
            default_button=QMessageBox.StandardButton.Ok,
        ).exec()


def _is_official_release_url(url: str, *, asset: bool = False) -> bool:
    parsed = urlparse(url)
    required_path = (
        f"{_OFFICIAL_RELEASE_PATH}download/" if asset else _OFFICIAL_RELEASE_PATH
    )
    return (
        parsed.scheme == "https"
        and parsed.hostname == _OFFICIAL_RELEASE_HOST
        and parsed.path.startswith(required_path)
        and not parsed.username
        and not parsed.password
    )


def _native_installer_suffix(system_name: str) -> str | None:
    if system_name == "Windows":
        return ".exe"
    if system_name == "Darwin":
        return ".dmg"
    return None


@dataclass(frozen=True)
class _LatestReleaseWirePayload:
    draft: bool | None = None
    prerelease: bool | None = None
    tag_name: str | None = None
    html_url: str | None = None
    assets: list[object] | None = None

    def validated_fields(self) -> tuple[str, str, tuple[dict[str, object], ...]]:
        if self.draft is not False or self.prerelease is not False:
            raise DesktopUpdateError(
                "The release service did not return a stable release."
            )
        if not isinstance(self.tag_name, str) or not self.tag_name:
            raise DesktopUpdateError("The latest release has no valid version tag.")
        if not isinstance(self.html_url, str) or not _is_official_release_url(
            self.html_url
        ):
            raise DesktopUpdateError(
                "The latest release has no trusted release page."
            )
        assets = (
            tuple(asset for asset in self.assets if isinstance(asset, dict))
            if isinstance(self.assets, list)
            else ()
        )
        return self.tag_name, self.html_url, assets


def parse_latest_release(
    payload: object,
    *,
    installed_version: str,
    system_name: str,
) -> DesktopUpdate:
    """Parse the official latest-release response into a safe handoff."""
    if not isinstance(payload, dict):
        raise DesktopUpdateError("The release service returned an invalid response.")
    tag_name, release_url, assets = _LatestReleaseWirePayload(
        draft=payload.get("draft"),
        prerelease=payload.get("prerelease"),
        tag_name=payload.get("tag_name"),
        html_url=payload.get("html_url"),
        assets=payload.get("assets"),
    ).validated_fields()

    try:
        current = Version(installed_version)
        latest = Version(tag_name.removeprefix("v"))
    except InvalidVersion as exc:
        raise DesktopUpdateError(
            "The release service returned an invalid version."
        ) from exc

    handoff_url = release_url
    has_native_installer = False
    suffix = _native_installer_suffix(system_name)
    if suffix is not None and assets:
        matching_urls = []
        for asset in assets:
            name = asset.get("name")
            download_url = asset.get("browser_download_url")
            if not isinstance(name, str) or not name.casefold().endswith(suffix):
                continue
            if isinstance(download_url, str) and _is_official_release_url(
                download_url, asset=True
            ):
                matching_urls.append(download_url)
        if len(matching_urls) == 1:
            handoff_url = matching_urls[0]
            has_native_installer = True

    return DesktopUpdate(
        installed_version=current,
        latest_version=latest,
        release_url=release_url,
        handoff_url=handoff_url,
        has_native_installer=has_native_installer,
    )


class DesktopUpdateService(QObject):
    """Qt-native asynchronous latest-release check and browser handoff."""

    check_completed = Signal(object)
    check_failed = Signal(object)

    def __init__(
        self,
        parent: QObject | None = None,
        *,
        installed_version: str | None = None,
        system_name: str | None = None,
        network_manager: QNetworkAccessManager | None = None,
        url_opener: Callable[[QUrl], bool] | None = None,
    ) -> None:
        super().__init__(parent)
        self._installed_version = installed_version or OPENHCS_VERSION
        self._system_name = system_name or platform.system()
        self._network_manager = network_manager or QNetworkAccessManager(self)
        self._url_opener = url_opener or QDesktopServices.openUrl
        self._active_reply: QNetworkReply | None = None
        self._active_origin: type[DesktopUpdateCheckOrigin] | None = None

    def check_for_updates(
        self,
        origin: type[DesktopUpdateCheckOrigin] = ExplicitUpdateCheck,
    ) -> bool:
        """Start a nonblocking check, returning false if one is already active."""
        if self._active_reply is not None:
            return False

        request = QNetworkRequest(QUrl(LATEST_RELEASE_API_URL))
        request.setRawHeader(
            QByteArray(b"Accept"),
            QByteArray(b"application/vnd.github+json"),
        )
        request.setRawHeader(
            QByteArray(b"User-Agent"),
            QByteArray(f"OpenHCS/{self._installed_version}".encode("ascii", "strict")),
        )
        request.setAttribute(
            QNetworkRequest.Attribute.Http2AllowedAttribute,
            False,
        )
        request.setTransferTimeout(15_000)
        reply = self._network_manager.get(request)
        self._active_reply = reply
        self._active_origin = origin
        reply.finished.connect(lambda: self._finish_check(reply))
        return True

    def _finish_check(self, reply: QNetworkReply) -> None:
        if reply is not self._active_reply:
            return
        self._active_reply = None
        origin = self._active_origin
        self._active_origin = None
        if origin is None:
            raise RuntimeError("Active desktop update request has no origin.")
        try:
            if reply.error() != QNetworkReply.NetworkError.NoError:
                raise DesktopUpdateError(reply.errorString())
            payload = json.loads(bytes(reply.readAll()))
            result = parse_latest_release(
                payload,
                installed_version=self._installed_version,
                system_name=self._system_name,
            )
        except (DesktopUpdateError, json.JSONDecodeError, UnicodeDecodeError) as exc:
            self.check_failed.emit(
                DesktopUpdateCheckFailure(message=str(exc), origin=origin)
            )
        else:
            self.check_completed.emit(
                DesktopUpdateCheckResult(update=result, origin=origin)
            )
        finally:
            reply.deleteLater()

    def open_update(self, update: DesktopUpdate) -> bool:
        """Open a previously verified installer or release-page handoff."""
        is_asset = update.has_native_installer
        if not _is_official_release_url(update.handoff_url, asset=is_asset):
            raise DesktopUpdateError("Refusing an untrusted update destination.")
        return self._url_opener(QUrl(update.handoff_url))

    def start_update(
        self,
        update: DesktopUpdate,
        *,
        runtime: DesktopRuntimeEnvironment,
        session: OpenHCSDesktopRestartSession,
        parent_pid: int | None = None,
    ) -> bool:
        """Launch the detached updater that waits for this GUI to close."""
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
        arguments = [
            str(session.worker_document),
            "--parent-pid",
            str(os.getpid() if parent_pid is None else parent_pid),
            "--session-directory",
            str(session.directory),
            "--update-plan-file",
            str(session.update_plan_document),
            "--restart-executable",
            str(runtime.desktop_restart_environment.restart_executable),
            "--progress-theme-file",
            str(session.progress_theme_document),
            "--progress-brand-file",
            str(session.progress_brand_document),
            "--error-file",
            str(session.update_error_document),
            f"--restore-option={UPDATE_SESSION_ARGUMENT}",
        ]
        for argument in runtime.desktop_restart_environment.restart_arguments:
            arguments.append(f"--restart-argument={argument}")
        background_spec = BackgroundProcessLaunchPolicy.current().resolve()
        detached_spec = BackgroundProcessLaunchPolicy.current(detached=True).resolve()
        arguments.extend(
            (
                f"--background-creationflags={background_spec.creationflags}",
                f"--detached-creationflags={detached_spec.creationflags}",
            )
        )
        if background_spec.start_new_session:
            arguments.append("--background-start-new-session")
        if detached_spec.start_new_session:
            arguments.append("--detached-start-new-session")
        try:
            worker_executable = BackgroundProcessLaunchPolicy.current(
                detached=True
            ).python_executable(
                str(runtime.desktop_restart_environment.worker_python_executable)
            )
            subprocess.Popen(
                [worker_executable, "-I", *arguments],
                close_fds=True,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                **detached_spec.popen_arguments(),
            )
        except OSError:
            return False
        return True
