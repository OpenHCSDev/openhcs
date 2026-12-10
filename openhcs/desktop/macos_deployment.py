from __future__ import annotations

import json
import os
import plistlib
import shlex
import shutil
from pathlib import Path

from formbridge.runtime_platform import MacOSRuntimePlatform
from openhcs import __version__ as OPENHCS_VERSION
from openhcs.desktop.deployment import (
    _UV_EXECUTABLE_ENVIRONMENT_VARIABLE,
    DESKTOP_RESTART_EXECUTABLE_ENVIRONMENT_VARIABLE,
    DesktopDeployment,
    DesktopDeploymentContext,
    DesktopDeploymentError,
    DesktopDeploymentReport,
    DesktopEnvironmentCandidate,
    _AtomicPathPublication,
    _candidate_path,
    _discard_transaction_path,
    _path_exists,
)
from arraypipe.mcp.bootstrap import (
    mcp_installation_pointer_environment_variable,
    mcp_stable_launch_command_environment_variable,
)
from openhcs.resources.brand import BrandAsset, brand_asset_path
from openhcs.utils.environment import OpenHCSProcessEnvironment


class MacOSDesktopDeployment(DesktopDeployment):
    """macOS environment launcher, app bundle, and Desktop link."""

    value_type = MacOSRuntimePlatform

    def update_candidate(
        self,
        context: DesktopDeploymentContext,
        *,
        transaction_id: str | None = None,
    ) -> DesktopEnvironmentCandidate:
        return DesktopEnvironmentCandidate.under(
            context.environment_root.parent,
            Path("bin") / "python",
            transaction_id=transaction_id,
        )

    @staticmethod
    def application_path(context: DesktopDeploymentContext) -> Path:
        return (
            context.home / "Applications" / (f"{context.application.product_name}.app")
        )

    @classmethod
    def application_launcher_path(cls, context: DesktopDeploymentContext) -> Path:
        return cls.application_path(context) / "Contents" / "MacOS" / "launch-openhcs"

    @classmethod
    def environment_launcher_source(cls, context: DesktopDeploymentContext) -> str:
        stable_launcher = context.installation_pointer / "launch-openhcs.sh"
        stable_command = json.dumps(
            [str(stable_launcher), "mcp"], separators=(",", ":")
        )
        entry_point = (
            context.environment_root / "bin" / context.application.command_entry_point
        )
        return "\n".join(
            (
                "#!/bin/bash",
                "set -euo pipefail",
                "export OPENHCS_CPU_ONLY=true",
                (
                    f"export {OpenHCSProcessEnvironment.numba_cache_key}="
                    f"{shlex.quote(str(cls.numba_cache_path()))}"
                ),
                (
                    f"export {_UV_EXECUTABLE_ENVIRONMENT_VARIABLE}="
                    f"{shlex.quote(str(context.uv_executable))}"
                ),
                (
                    f"export {DESKTOP_RESTART_EXECUTABLE_ENVIRONMENT_VARIABLE}="
                    f"{shlex.quote(str(cls.application_launcher_path(context)))}"
                ),
                (
                    f"export {mcp_stable_launch_command_environment_variable()}="
                    f"{shlex.quote(stable_command)}"
                ),
                (
                    f"export {mcp_installation_pointer_environment_variable()}="
                    f"{shlex.quote(str(context.installation_pointer))}"
                ),
                f'exec {shlex.quote(str(entry_point))} "$@"',
                "",
            )
        )

    @staticmethod
    def _prepare_application(
        candidate: Path,
        *,
        context: DesktopDeploymentContext,
    ) -> None:
        executable_directory = candidate / "Contents" / "MacOS"
        resources_directory = candidate / "Contents" / "Resources"
        executable_directory.mkdir(parents=True)
        resources_directory.mkdir(parents=True)
        shutil.copyfile(
            brand_asset_path(BrandAsset.MACOS_ICON),
            resources_directory / "OpenHCS.icns",
        )
        with (candidate / "Contents" / "Info.plist").open("wb") as stream:
            plistlib.dump(
                {
                    "CFBundleDisplayName": context.application.product_name,
                    "CFBundleExecutable": "launch-openhcs",
                    "CFBundleIdentifier": "org.openhcs.desktop",
                    "CFBundleIconFile": "OpenHCS.icns",
                    "CFBundleName": context.application.product_name,
                    "CFBundlePackageType": "APPL",
                    "CFBundleShortVersionString": OPENHCS_VERSION,
                    "CFBundleVersion": OPENHCS_VERSION,
                },
                stream,
                sort_keys=True,
            )
        app_launcher = executable_directory / "launch-openhcs"
        app_launcher.write_text(
            "\n".join(
                (
                    "#!/bin/bash",
                    "set -euo pipefail",
                    (
                        f"exec {shlex.quote(str(context.installation_pointer / 'launch-openhcs.sh'))} "
                        '"$@"'
                    ),
                    "",
                )
            ),
            encoding="utf-8",
        )
        app_launcher.chmod(0o755)

    def refresh(
        self,
        context: DesktopDeploymentContext,
    ) -> DesktopDeploymentReport:
        if context.installation_pointer.name != "current":
            raise DesktopDeploymentError(
                "The macOS installation pointer is not the current environment link."
            )
        entry_point = (
            context.environment_root / "bin" / context.application.command_entry_point
        )
        icon_path = brand_asset_path(BrandAsset.MACOS_ICON)
        for required_path in (entry_point, icon_path):
            if not required_path.is_file():
                raise DesktopDeploymentError(
                    f"Installed desktop resource is unavailable: {required_path}"
                )

        applications_directory = context.home / "Applications"
        desktop_directory = context.home / "Desktop"
        applications_directory.mkdir(parents=True, exist_ok=True)
        desktop_directory.mkdir(parents=True, exist_ok=True)
        application_path = self.application_path(context)
        desktop_link = desktop_directory / (f"{context.application.product_name}.app")
        if _path_exists(desktop_link) and not desktop_link.is_symlink():
            raise DesktopDeploymentError(
                f"Refusing to replace a non-link Desktop item: {desktop_link}"
            )

        environment_launcher = context.environment_root / "launch-openhcs.sh"
        launcher_candidate = _candidate_path(environment_launcher)
        application_candidate = _candidate_path(application_path)
        desktop_candidate = _candidate_path(desktop_link)
        pointer_candidate = _candidate_path(context.installation_pointer)
        candidates = (
            launcher_candidate,
            application_candidate,
            desktop_candidate,
            pointer_candidate,
        )
        try:
            launcher_candidate.write_text(
                self.environment_launcher_source(context),
                encoding="utf-8",
            )
            launcher_candidate.chmod(0o755)
            self._prepare_application(
                application_candidate,
                context=context,
            )
            os.utime(application_candidate, None)
            desktop_candidate.symlink_to(application_path)
            pointer_candidate.symlink_to(context.environment_root)
            _AtomicPathPublication(
                (launcher_candidate, environment_launcher),
                (application_candidate, application_path),
                (desktop_candidate, desktop_link),
                (pointer_candidate, context.installation_pointer),
            ).publish()
        finally:
            for candidate in candidates:
                _discard_transaction_path(candidate)
        return DesktopDeploymentReport(
            platform=self.value_type,
            launcher_path=str(environment_launcher),
            desktop_shortcut_path=str(desktop_link),
            application_path=str(application_path),
            restart_executable=str(self.application_launcher_path(context)),
        )
