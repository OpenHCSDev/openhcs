from __future__ import annotations

import hashlib
import json
import os
import struct
import subprocess
from dataclasses import asdict, dataclass
from importlib.resources import files
from pathlib import Path, PureWindowsPath
from uuid import uuid4

import openhcs.resources.windows as windows_resources
from formbridge.runtime_platform import WindowsRuntimePlatform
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
    _remove_path,
)
from openhcs.gui_startup import STARTUP_HANDOFF_EVENT_ENVIRONMENT
from arraypipe.mcp.bootstrap import (
    mcp_installation_pointer_environment_variable,
    mcp_stable_launch_command_environment_variable,
)
from openhcs.resources.brand import BrandAsset, brand_asset_path
from openhcs.utils.environment import OpenHCSProcessEnvironment

_WINDOWS_GUI_PE_SUBSYSTEM = 2


@dataclass(frozen=True, slots=True)
class _WindowsLauncherFingerprint:
    """Source/icon inputs and realized native-launcher identity."""

    inputs_sha256: str
    executable_sha256: str

    @classmethod
    def read(cls, path: Path) -> _WindowsLauncherFingerprint:
        payload = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(payload, dict):
            raise TypeError("Windows launcher fingerprint must be a JSON object.")
        return cls(**payload)

    def write(self, path: Path) -> None:
        path.write_text(json.dumps(asdict(self), sort_keys=True), encoding="utf-8")


def _powershell_literal(value: str) -> str:
    return "'" + value.replace("'", "''") + "'"


class WindowsDesktopDeployment(DesktopDeployment):
    """Windows native GUI, stable MCP launcher, and Shell Link."""

    value_type = WindowsRuntimePlatform
    _application_launcher_name = "OpenHCS.exe"
    _current_environment_pointer_name = "current-environment"
    _launcher_fingerprint_name = "OpenHCS-launcher-fingerprint.json"
    _sharing_violation_codes = frozenset((32, 33))

    def update_candidate(
        self,
        context: DesktopDeploymentContext,
        *,
        transaction_id: str | None = None,
    ) -> DesktopEnvironmentCandidate:
        return DesktopEnvironmentCandidate.under(
            context.environment_root.parent,
            Path("Scripts") / "python.exe",
            transaction_id=transaction_id,
        )

    @staticmethod
    def _powershell_executable(environment: dict[str, str]) -> Path:
        windows_root = environment.get("SystemRoot") or environment.get("WINDIR")
        if not windows_root:
            raise DesktopDeploymentError(
                "Windows did not identify its system directory."
            )
        executable = (
            Path(windows_root)
            / "System32"
            / "WindowsPowerShell"
            / "v1.0"
            / "powershell.exe"
        )
        if not executable.is_file():
            raise DesktopDeploymentError(
                f"Windows PowerShell is unavailable: {executable}"
            )
        return executable

    @staticmethod
    def _stable_mcp_command(
        context: DesktopDeploymentContext,
        *,
        powershell_executable: Path,
    ) -> str:
        return json.dumps(
            [
                str(powershell_executable),
                "-NoProfile",
                "-ExecutionPolicy",
                "Bypass",
                "-File",
                str(context.installation_pointer),
                "mcp",
            ],
            separators=(",", ":"),
        )

    @classmethod
    def mcp_launcher_source(
        cls,
        context: DesktopDeploymentContext,
        *,
        powershell_executable: Path,
    ) -> str:
        """Render the stable MCP launcher from the current installation pointer."""

        stable_command = cls._stable_mcp_command(
            context,
            powershell_executable=powershell_executable,
        )
        current_pointer = context.install_root / cls._current_environment_pointer_name
        return "\n".join(
            (
                '$ErrorActionPreference = "Stop"',
                (
                    "$environmentName = "
                    f"(Get-Content -LiteralPath {_powershell_literal(str(current_pointer))} "
                    "-Raw).Trim()"
                ),
                (
                    "$environmentContainer = "
                    f"{_powershell_literal(str(context.environment_root.parent))}"
                ),
                (
                    "$environmentRoot = [IO.Path]::GetFullPath("
                    "(Join-Path $environmentContainer $environmentName))"
                ),
                (
                    "$expectedEnvironmentParent = "
                    "[IO.Path]::GetFullPath($environmentContainer).TrimEnd('\\', '/')"
                ),
                (
                    "$actualEnvironmentParent = "
                    "[IO.Path]::GetDirectoryName($environmentRoot).TrimEnd('\\', '/')"
                ),
                (
                    "if (-not [string]::Equals($actualEnvironmentParent, "
                    "$expectedEnvironmentParent, "
                    "[StringComparison]::OrdinalIgnoreCase)) {"
                ),
                (
                    '    throw "The installed current-environment pointer is invalid. '
                    'Re-run the official OpenHCS installer to repair it."'
                ),
                "}",
                (
                    "$entryPoint = Join-Path $environmentRoot "
                    f'"Scripts\\{context.application.command_entry_point}.exe"'
                ),
                "if (-not (Test-Path -LiteralPath $entryPoint -PathType Leaf)) {",
                '    throw "The current OpenHCS command entry point is unavailable."',
                "}",
                f'$env:{OpenHCSProcessEnvironment.cpu_only_key} = "true"',
                (
                    f"$env:{OpenHCSProcessEnvironment.numba_cache_key} = "
                    f"{_powershell_literal(str(cls.numba_cache_path()))}"
                ),
                (
                    f"$env:{_UV_EXECUTABLE_ENVIRONMENT_VARIABLE} = "
                    f"{_powershell_literal(str(context.uv_executable))}"
                ),
                (
                    f"$env:{mcp_stable_launch_command_environment_variable()} = "
                    f"{_powershell_literal(stable_command)}"
                ),
                (
                    f"$env:{mcp_installation_pointer_environment_variable()} = "
                    f"{_powershell_literal(str(context.installation_pointer))}"
                ),
                "& $entryPoint @args",
                "exit $LASTEXITCODE",
                "",
            )
        )

    @classmethod
    def native_launcher_source(
        cls,
        context: DesktopDeploymentContext,
        *,
        powershell_executable: Path,
    ) -> str:
        """Render the packaged WinExe from desktop and IPC authorities."""


        source = (files(windows_resources) / "OpenHCSLauncher.cs").read_text(
            encoding="utf-8"
        )
        environment_container_relative = context.environment_root.parent.relative_to(
            context.install_root
        )
        uv_relative = context.uv_executable.relative_to(context.install_root)
        values = {
            "__OPENHCS_PRODUCT_NAME__": context.application.product_name,
            "__OPENHCS_CURRENT_ENVIRONMENT_POINTER_NAME__": (
                cls._current_environment_pointer_name
            ),
            "__OPENHCS_MCP_LAUNCHER_NAME__": context.installation_pointer.name,
            "__OPENHCS_ENVIRONMENT_CONTAINER_RELATIVE_PATH__": (
                str(PureWindowsPath(*environment_container_relative.parts))
                if environment_container_relative.parts
                else ""
            ),
            "__OPENHCS_GUI_MODULE__": context.application.gui_module,
            "__OPENHCS_UV_RELATIVE_PATH__": str(PureWindowsPath(*uv_relative.parts)),
            "__OPENHCS_CPU_ONLY_ENVIRONMENT__": (
                OpenHCSProcessEnvironment.cpu_only_key
            ),
            "__OPENHCS_NUMBA_CACHE_ENVIRONMENT__": (
                OpenHCSProcessEnvironment.numba_cache_key
            ),
            "__OPENHCS_NUMBA_CACHE_PATH__": str(cls.numba_cache_path()),
            "__OPENHCS_UV_ENVIRONMENT__": _UV_EXECUTABLE_ENVIRONMENT_VARIABLE,
            "__OPENHCS_RESTART_EXECUTABLE_ENVIRONMENT__": (
                DESKTOP_RESTART_EXECUTABLE_ENVIRONMENT_VARIABLE
            ),
            "__OPENHCS_MCP_INSTALLATION_POINTER_ENVIRONMENT__": (
                mcp_installation_pointer_environment_variable()
            ),
            "__OPENHCS_MCP_STABLE_COMMAND_ENVIRONMENT__": (
                mcp_stable_launch_command_environment_variable()
            ),
            "__OPENHCS_STARTUP_HANDOFF_EVENT__": (STARTUP_HANDOFF_EVENT_ENVIRONMENT),
            "__OPENHCS_STABLE_MCP_COMMAND_JSON__": cls._stable_mcp_command(
                context,
                powershell_executable=powershell_executable,
            ),
        }
        for placeholder, value in values.items():
            if source.count(placeholder) != 1:
                raise DesktopDeploymentError(
                    "The packaged Windows launcher has an invalid placeholder: "
                    f"{placeholder}"
                )
            source = source.replace(placeholder, json.dumps(value))
        return source

    @staticmethod
    def _sha256(content: bytes) -> str:
        return hashlib.sha256(content).hexdigest()

    @classmethod
    def _launcher_inputs_sha256(cls, source: str, icon_path: Path) -> str:
        digest = hashlib.sha256()
        digest.update(source.encode("utf-8"))
        digest.update(b"\0")
        digest.update(icon_path.read_bytes())
        return digest.hexdigest()

    @staticmethod
    def _pe_subsystem(executable: Path) -> int:
        content = executable.read_bytes()
        if len(content) < 64:
            raise DesktopDeploymentError(
                f"Windows launcher is not a valid PE executable: {executable}"
            )
        pe_offset = struct.unpack_from("<I", content, 0x3C)[0]
        subsystem_offset = pe_offset + 24 + 68
        if (
            subsystem_offset + 2 > len(content)
            or content[pe_offset : pe_offset + 4] != b"PE\0\0"
        ):
            raise DesktopDeploymentError(
                f"Windows launcher is not a valid PE executable: {executable}"
            )
        return struct.unpack_from("<H", content, subsystem_offset)[0]

    @classmethod
    def _launcher_is_current(
        cls,
        *,
        launcher_path: Path,
        fingerprint_path: Path,
        inputs_sha256: str,
    ) -> bool:
        try:
            fingerprint = _WindowsLauncherFingerprint.read(fingerprint_path)
            return (
                launcher_path.is_file()
                and fingerprint.inputs_sha256 == inputs_sha256
                and fingerprint.executable_sha256
                == cls._sha256(launcher_path.read_bytes())
                and cls._pe_subsystem(launcher_path) == _WINDOWS_GUI_PE_SUBSYSTEM
            )
        except (OSError, TypeError, ValueError, json.JSONDecodeError):
            return False

    @classmethod
    def _publish_native_launcher(
        cls,
        *pairs: tuple[Path, Path],
        launcher_path: Path,
    ) -> tuple[str, ...]:
        """Publish a launcher refresh or defer it while the stable copy is live."""

        if not pairs:
            return ()
        try:
            _AtomicPathPublication(*pairs).publish()
        except OSError as error:
            if not (
                getattr(error, "winerror", None) in cls._sharing_violation_codes
                and launcher_path.is_file()
                and cls._pe_subsystem(launcher_path) == _WINDOWS_GUI_PE_SUBSYSTEM
            ):
                raise
            return tuple(str(target) for _candidate, target in pairs)
        return ()

    def _compile_native_launcher(
        self,
        *,
        powershell_executable: Path,
        source: str,
        icon_path: Path,
        output_path: Path,
    ) -> None:
        source_path = output_path.with_name(
            f".{output_path.stem}.source-{uuid4().hex}.cs"
        )
        script_path = output_path.with_name(
            f".{output_path.stem}.compile-{uuid4().hex}.ps1"
        )
        source_path.write_text(source, encoding="utf-8")
        script_path.write_text(
            """param(
    [Parameter(Mandatory = $true)][string]$SourcePath,
    [Parameter(Mandatory = $true)][string]$IconPath,
    [Parameter(Mandatory = $true)][string]$OutputPath
)
$ErrorActionPreference = "Stop"
$references = @("System.dll", "System.Drawing.dll", "System.Windows.Forms.dll")
$compilerParameters = New-Object System.CodeDom.Compiler.CompilerParameters
$compilerParameters.GenerateExecutable = $true
$compilerParameters.GenerateInMemory = $false
$compilerParameters.OutputAssembly = $OutputPath
$compilerParameters.CompilerOptions = (
    '/optimize+ /target:winexe /win32icon:"{0}"' -f $IconPath
)
foreach ($reference in $references) {
    [void]$compilerParameters.ReferencedAssemblies.Add($reference)
}
Add-Type -Path $SourcePath -CompilerParameters $compilerParameters
""",
            encoding="utf-8",
        )
        try:
            self._run_powershell(
                powershell_executable,
                [
                    "-NoProfile",
                    "-NonInteractive",
                    "-ExecutionPolicy",
                    "Bypass",
                    "-File",
                    str(script_path),
                    "-SourcePath",
                    str(source_path),
                    "-IconPath",
                    str(icon_path),
                    "-OutputPath",
                    str(output_path),
                ],
            )
            if self._pe_subsystem(output_path) != _WINDOWS_GUI_PE_SUBSYSTEM:
                raise DesktopDeploymentError(
                    "The compiled OpenHCS launcher is not a GUI-subsystem executable."
                )
        except Exception:
            output_path.unlink(missing_ok=True)
            raise
        finally:
            source_path.unlink(missing_ok=True)
            script_path.unlink(missing_ok=True)

    @staticmethod
    def _run_powershell(
        powershell_executable: Path,
        arguments: list[str],
    ) -> subprocess.CompletedProcess[str]:
        creationflags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        completed = subprocess.run(
            [str(powershell_executable), *arguments],
            check=False,
            capture_output=True,
            text=True,
            creationflags=creationflags,
        )
        if completed.returncode:
            diagnostic = "\n".join(
                output.strip()
                for output in (completed.stdout, completed.stderr)
                if output.strip()
            )
            raise DesktopDeploymentError(
                "Windows PowerShell desktop deployment failed with exit code "
                f"{completed.returncode}.\n{diagnostic}"
            )
        return completed

    def _desktop_directory(self, powershell_executable: Path) -> Path:
        result = self._run_powershell(
            powershell_executable,
            [
                "-NoProfile",
                "-NonInteractive",
                "-Command",
                "[Environment]::GetFolderPath('DesktopDirectory')",
            ],
        )
        desktop = Path(result.stdout.strip())
        if not desktop.is_absolute():
            raise DesktopDeploymentError(
                "Windows did not provide an absolute user Desktop directory."
            )
        return desktop

    def _create_shortcut(
        self,
        *,
        powershell_executable: Path,
        shortcut_path: Path,
        target_path: Path,
        working_directory: Path,
        icon_path: Path,
        product_name: str,
    ) -> None:
        script_path = shortcut_path.with_name(
            f".{shortcut_path.stem}.create-{uuid4().hex}.ps1"
        )
        script_path.write_text(
            """param(
    [Parameter(Mandatory = $true)][string]$ShortcutPath,
    [Parameter(Mandatory = $true)][string]$TargetPath,
    [Parameter(Mandatory = $true)][string]$WorkingDirectory,
    [Parameter(Mandatory = $true)][string]$IconPath,
    [Parameter(Mandatory = $true)][string]$ProductName
)
$ErrorActionPreference = "Stop"
$shell = New-Object -ComObject WScript.Shell
try {
    $shortcut = $shell.CreateShortcut($ShortcutPath)
    try {
        $shortcut.TargetPath = $TargetPath
        $shortcut.Arguments = ""
        $shortcut.WorkingDirectory = $WorkingDirectory
        $shortcut.Description = "Launch $ProductName"
        $shortcut.IconLocation = "$IconPath,0"
        $shortcut.Save()
    }
    finally {
        if ($null -ne $shortcut) {
            [Runtime.InteropServices.Marshal]::FinalReleaseComObject($shortcut) |
                Out-Null
        }
    }
}
finally {
    [Runtime.InteropServices.Marshal]::FinalReleaseComObject($shell) | Out-Null
}
""",
            encoding="utf-8",
        )
        try:
            self._run_powershell(
                powershell_executable,
                [
                    "-NoProfile",
                    "-NonInteractive",
                    "-ExecutionPolicy",
                    "Bypass",
                    "-File",
                    str(script_path),
                    "-ShortcutPath",
                    str(shortcut_path),
                    "-TargetPath",
                    str(target_path),
                    "-WorkingDirectory",
                    str(working_directory),
                    "-IconPath",
                    str(icon_path),
                    "-ProductName",
                    product_name,
                ],
            )
        finally:
            script_path.unlink(missing_ok=True)

    def refresh(
        self,
        context: DesktopDeploymentContext,
    ) -> DesktopDeploymentReport:
        powershell_executable = self._powershell_executable(os.environ)
        expected_pointer_name = (
            f"Launch-{context.application.product_name.replace(' ', '-')}.ps1"
        )
        if context.installation_pointer.name != expected_pointer_name:
            raise DesktopDeploymentError(
                "The Windows installation pointer is not the stable OpenHCS launcher."
            )
        gui_executable = (
            context.environment_root
            / "Scripts"
            / (f"{context.application.gui_entry_point}.exe")
        )
        entry_executable = (
            context.environment_root
            / "Scripts"
            / (f"{context.application.command_entry_point}.exe")
        )
        icon_path = brand_asset_path(BrandAsset.WINDOWS_ICON)
        for required_path in (gui_executable, entry_executable, icon_path):
            if not required_path.is_file():
                raise DesktopDeploymentError(
                    f"Installed desktop resource is unavailable: {required_path}"
                )
        if self._pe_subsystem(gui_executable) != _WINDOWS_GUI_PE_SUBSYSTEM:
            raise DesktopDeploymentError(
                "The installed GUI entry point is not a GUI-subsystem executable: "
                f"{gui_executable}"
            )

        desktop_directory = self._desktop_directory(powershell_executable)
        desktop_directory.mkdir(parents=True, exist_ok=True)
        shortcut_path = desktop_directory / (f"{context.application.product_name}.lnk")
        application_launcher_path = (
            context.install_root / self._application_launcher_name
        )
        current_environment_pointer = (
            context.install_root / self._current_environment_pointer_name
        )
        launcher_fingerprint_path = (
            context.install_root / self._launcher_fingerprint_name
        )
        launcher_candidate = _candidate_path(context.installation_pointer)
        shortcut_candidate = _candidate_path(shortcut_path)
        current_pointer_candidate = _candidate_path(current_environment_pointer)
        candidates = [
            launcher_candidate,
            shortcut_candidate,
            current_pointer_candidate,
        ]
        try:
            launcher_candidate.write_text(
                self.mcp_launcher_source(
                    context,
                    powershell_executable=powershell_executable,
                ),
                encoding="utf-8-sig",
            )
            current_pointer_candidate.write_text(
                context.environment_root.name,
                encoding="utf-8",
            )

            native_source = self.native_launcher_source(
                context,
                powershell_executable=powershell_executable,
            )
            inputs_sha256 = self._launcher_inputs_sha256(native_source, icon_path)
            native_launcher_pairs: list[tuple[Path, Path]] = []
            if not self._launcher_is_current(
                launcher_path=application_launcher_path,
                fingerprint_path=launcher_fingerprint_path,
                inputs_sha256=inputs_sha256,
            ):
                application_launcher_candidate = _candidate_path(
                    application_launcher_path
                )
                fingerprint_candidate = _candidate_path(launcher_fingerprint_path)
                candidates.extend(
                    (application_launcher_candidate, fingerprint_candidate)
                )
                self._compile_native_launcher(
                    powershell_executable=powershell_executable,
                    source=native_source,
                    icon_path=icon_path,
                    output_path=application_launcher_candidate,
                )
                _WindowsLauncherFingerprint(
                    inputs_sha256=inputs_sha256,
                    executable_sha256=self._sha256(
                        application_launcher_candidate.read_bytes()
                    ),
                ).write(fingerprint_candidate)
                native_launcher_pairs.extend(
                    (
                        (application_launcher_candidate, application_launcher_path),
                        (fingerprint_candidate, launcher_fingerprint_path),
                    )
                )
            deferred_paths = self._publish_native_launcher(
                *native_launcher_pairs,
                launcher_path=application_launcher_path,
            )
            self._create_shortcut(
                powershell_executable=powershell_executable,
                shortcut_path=shortcut_candidate,
                target_path=application_launcher_path,
                working_directory=context.install_root,
                icon_path=icon_path,
                product_name=context.application.product_name,
            )
            _AtomicPathPublication(
                (launcher_candidate, context.installation_pointer),
                (shortcut_candidate, shortcut_path),
                (current_pointer_candidate, current_environment_pointer),
            ).publish()
        finally:
            for candidate in candidates:
                _remove_path(candidate)
        return DesktopDeploymentReport(
            platform=self.value_type,
            launcher_path=str(context.installation_pointer),
            desktop_shortcut_path=str(shortcut_path),
            application_path=str(application_launcher_path),
            restart_executable=str(application_launcher_path),
            deferred_paths=deferred_paths,
        )
