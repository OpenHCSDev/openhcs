from __future__ import annotations

import json
import os
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any, ClassVar

import tomlkit
from tomlkit.items import InlineTable

from formbridge.runtime_platform import MacOSRuntimePlatform, WindowsRuntimePlatform
from openhcs.mcp.client_registration import (
    OPENHCS_MCP_SERVER_NAME,
    ClaudeDesktopPlatformSemanticsABC,
    ClientConfigMutation,
    ClientRegistered,
    ClientRegistrationEnvironment,
    ClientUnchanged,
    ClientUpdated,
    ConfigPathDiagnosticMixin,
    McpClientRegistrationTarget,
    McpLauncherSpec,
)

_CONFIG_MODE = 0o600


class WindowsClaudeDesktopPlatformSemantics(ClaudeDesktopPlatformSemanticsABC):
    """Claude Desktop configuration and installation paths on Windows."""

    value_type = WindowsRuntimePlatform

    def config_path(self, environment: ClientRegistrationEnvironment) -> Path:
        app_data = environment.environ.get("APPDATA")
        if app_data:
            return Path(app_data) / "Claude" / "claude_desktop_config.json"
        return (
            environment.home
            / "AppData"
            / "Roaming"
            / "Claude"
            / "claude_desktop_config.json"
        )

    def installation_paths(
        self,
        environment: ClientRegistrationEnvironment,
    ) -> tuple[Path, ...]:
        candidates: list[Path] = []
        local_app_data = environment.environ.get("LOCALAPPDATA")
        if local_app_data:
            local_root = Path(local_app_data)
            candidates.extend(
                (
                    local_root / "AnthropicClaude" / "Claude.exe",
                    local_root / "Programs" / "Claude" / "Claude.exe",
                )
            )
        program_files = environment.environ.get("PROGRAMFILES")
        if program_files:
            candidates.append(Path(program_files) / "Claude" / "Claude.exe")
        program_files_x86 = environment.environ.get("PROGRAMFILES(X86)")
        if program_files_x86:
            candidates.append(Path(program_files_x86) / "Claude" / "Claude.exe")
        return tuple(candidates)

    def desktop_app_installed(
        self,
        environment: ClientRegistrationEnvironment,
    ) -> bool:
        if super().desktop_app_installed(environment):
            return True
        local_app_data = environment.environ.get("LOCALAPPDATA")
        if not local_app_data:
            return False
        packages_root = Path(local_app_data) / "Packages"
        return packages_root.is_dir() and any(
            package_path.is_dir() for package_path in packages_root.glob("Claude_*")
        )


class MacOSClaudeDesktopPlatformSemantics(ClaudeDesktopPlatformSemanticsABC):
    """Claude Desktop configuration and installation paths on macOS."""

    value_type = MacOSRuntimePlatform

    def config_path(self, environment: ClientRegistrationEnvironment) -> Path:
        return (
            environment.home
            / "Library"
            / "Application Support"
            / "Claude"
            / "claude_desktop_config.json"
        )

    def installation_paths(
        self,
        environment: ClientRegistrationEnvironment,
    ) -> tuple[Path, ...]:
        return (
            Path("/Applications/Claude.app"),
            environment.home / "Applications" / "Claude.app",
        )


class CodexClientRegistrationTarget(
    ConfigPathDiagnosticMixin,
    McpClientRegistrationTarget,
):
    """ChatGPT desktop and Codex shared TOML configuration."""

    target_id = "codex"
    display_name = "ChatGPT desktop and OpenAI Codex"
    executable_candidates = ("codex",)

    @classmethod
    def skill_directory(cls, environment: ClientRegistrationEnvironment) -> Path:
        """Codex's documented per-user discovery is separate from CODEX_HOME."""
        return environment.home / ".agents" / "skills"

    @classmethod
    def alternate_skill_directories(
        cls, environment: ClientRegistrationEnvironment
    ) -> tuple[Path, ...]:
        return (cls.config_path(environment).parent / "skills",)

    @classmethod
    def config_path(cls, environment: ClientRegistrationEnvironment) -> Path:
        """Return the shared ChatGPT desktop and Codex configuration path."""
        configured_home = environment.environ.get("CODEX_HOME")
        codex_home = (
            Path(configured_home).expanduser()
            if configured_home
            else environment.home / ".codex"
        )
        return codex_home / "config.toml"

    @classmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        config_path = cls.config_path(environment)
        return (
            config_path.exists()
            or config_path.parent.exists()
            or environment.executable(cls.executable_candidates) is not None
        )

    @classmethod
    def register(
        cls,
        launcher: McpLauncherSpec,
        environment: ClientRegistrationEnvironment,
    ) -> ClientConfigMutation:
        return _update_codex_toml(cls.config_path(environment), launcher)


class ClaudeDesktopClientRegistrationTarget(
    ConfigPathDiagnosticMixin,
    McpClientRegistrationTarget,
):
    """Claude Desktop strict JSON configuration."""

    target_id = "claude-desktop"
    display_name = "Claude Desktop"

    @staticmethod
    def _platform_semantics(
        environment: ClientRegistrationEnvironment,
    ) -> ClaudeDesktopPlatformSemanticsABC | None:
        semantics = ClaudeDesktopPlatformSemanticsABC.strategy_types_for_nominal_type(
            environment.platform
        )
        return semantics[0]() if semantics else None

    @classmethod
    def config_path(
        cls,
        environment: ClientRegistrationEnvironment,
    ) -> Path | None:
        """Return the documented per-user Claude Desktop configuration."""
        semantics = cls._platform_semantics(environment)
        return None if semantics is None else semantics.config_path(environment)

    @classmethod
    def installation_paths(
        cls,
        environment: ClientRegistrationEnvironment,
    ) -> tuple[Path, ...]:
        """Return stable desktop-app paths, never Claude Code CLI paths."""
        semantics = cls._platform_semantics(environment)
        return () if semantics is None else semantics.installation_paths(environment)

    @classmethod
    def desktop_app_installed(
        cls,
        environment: ClientRegistrationEnvironment,
    ) -> bool:
        """Detect a desktop app, including the documented Windows MSIX form."""
        semantics = cls._platform_semantics(environment)
        return (
            False if semantics is None else semantics.desktop_app_installed(environment)
        )

    @classmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        config_path = cls.config_path(environment)
        return (
            config_path is not None and config_path.exists()
        ) or cls.desktop_app_installed(environment)

    @classmethod
    def register(
        cls,
        launcher: McpLauncherSpec,
        environment: ClientRegistrationEnvironment,
    ) -> ClientConfigMutation:
        config_path = cls.config_path(environment)
        if config_path is None:
            raise RuntimeError(
                "Claude Desktop local MCP configuration is supported on "
                "Windows and macOS."
            )
        return _update_json_mcp_servers(config_path, launcher)


class HomeJsonMcpClientRegistrationMixin(ConfigPathDiagnosticMixin):
    """Shared leaf hooks for documented home-relative strict JSON clients."""

    config_relative_path: ClassVar[Path]
    executable_candidates: ClassVar[tuple[str, ...]]

    @classmethod
    def config_path(cls, environment: ClientRegistrationEnvironment) -> Path:
        return environment.home / cls.config_relative_path

    @classmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        config_path = cls.config_path(environment)
        return (
            config_path.exists()
            or config_path.parent.exists()
            or environment.executable(cls.executable_candidates) is not None
        )

    @classmethod
    def register(
        cls,
        launcher: McpLauncherSpec,
        environment: ClientRegistrationEnvironment,
    ) -> ClientConfigMutation:
        return _update_json_mcp_servers(cls.config_path(environment), launcher)


class CursorClientRegistrationTarget(
    HomeJsonMcpClientRegistrationMixin,
    McpClientRegistrationTarget,
):
    """Cursor's documented per-user strict JSON MCP configuration."""

    target_id = "cursor"
    display_name = "Cursor"
    config_relative_path = Path(".cursor/mcp.json")
    executable_candidates = ("cursor", "Cursor")


class GeminiCliClientRegistrationTarget(
    HomeJsonMcpClientRegistrationMixin,
    McpClientRegistrationTarget,
):
    """Gemini CLI's documented user settings MCP configuration."""

    target_id = "gemini-cli"
    display_name = "Gemini CLI"
    config_relative_path = Path(".gemini/settings.json")
    executable_candidates = ("gemini",)


class WindsurfClientRegistrationTarget(
    HomeJsonMcpClientRegistrationMixin,
    McpClientRegistrationTarget,
):
    """Windsurf Cascade's documented per-user MCP configuration."""

    target_id = "windsurf"
    display_name = "Windsurf"
    config_relative_path = Path(".codeium/windsurf/mcp_config.json")
    executable_candidates = ("windsurf", "Windsurf")


class VsCodeClientRegistrationTarget(McpClientRegistrationTarget):
    """VS Code user-profile registration through its public CLI contract."""

    target_id = "vscode"
    display_name = "Visual Studio Code"
    executable_candidates = ("code", "code-insiders")

    @classmethod
    def executable(cls, environment: ClientRegistrationEnvironment) -> str | None:
        return environment.executable(cls.executable_candidates)

    @classmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        return cls.executable(environment) is not None

    @classmethod
    def register(
        cls,
        launcher: McpLauncherSpec,
        environment: ClientRegistrationEnvironment,
    ) -> ClientConfigMutation:
        executable = cls.executable(environment)
        if executable is None:
            raise RuntimeError("No usable VS Code command-line executable was found.")
        server_definition = {
            "name": OPENHCS_MCP_SERVER_NAME,
            **launcher.stdio_server_entry(),
        }
        completed = environment.process_runner(
            [
                executable,
                "--add-mcp",
                json.dumps(server_definition, separators=(",", ":")),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        if completed.returncode != 0:
            detail = (completed.stderr or completed.stdout or "").strip()
            suffix = f": {detail}" if detail else ""
            raise RuntimeError(
                f"VS Code --add-mcp exited with {completed.returncode}{suffix}"
            )
        return ClientConfigMutation(
            status=ClientRegistered,
            config_path=None,
            backup_path=None,
            message=f"Registered OpenHCS through {executable} --add-mcp.",
        )


def _atomic_write_bytes(path: Path, payload: bytes, *, mode: int) -> None:
    """Atomically replace one user configuration file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(
        prefix=f".{path.name}.",
        suffix=".tmp",
        dir=path.parent,
    )
    temporary_path = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(payload)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(temporary_path, mode)
        os.replace(temporary_path, path)
    finally:
        temporary_path.unlink(missing_ok=True)


def _atomic_config_create(path: Path, rendered: str) -> None:
    """Atomically publish a new client configuration file."""
    _atomic_write_bytes(path, rendered.encode("utf-8"), mode=_CONFIG_MODE)


def _atomic_config_replace(
    path: Path,
    rendered: str,
    *,
    original: bytes,
) -> str:
    """Back up an existing config, then atomically publish its replacement."""
    mode = path.stat().st_mode & 511
    backup_path = path.with_name(f"{path.name}.openhcs.bak")
    _atomic_write_bytes(backup_path, original, mode=mode)
    _atomic_write_bytes(path, rendered.encode("utf-8"), mode=mode)
    return os.fspath(backup_path)


def _read_config(path: Path) -> tuple[str, bytes | None]:
    if not path.exists():
        return "", None
    original = path.read_bytes()
    try:
        return original.decode("utf-8"), original
    except UnicodeDecodeError as exc:
        raise ValueError(
            f"{path} is not valid UTF-8; it was left unchanged."
        ) from exc


def _toml_server_matches(existing: Any, launcher: McpLauncherSpec) -> bool:
    if not isinstance(existing, Mapping):
        return False
    expected = launcher.stdio_server_entry()
    return (
        dict(existing) == expected
        and isinstance(existing.get("args"), list)
    )


def _update_codex_toml(
    path: Path,
    launcher: McpLauncherSpec,
) -> ClientConfigMutation:
    source, original = _read_config(path)
    try:
        document = tomlkit.parse(source)
    except Exception as exc:
        raise ValueError(
            f"{path} is not valid TOML; it was left unchanged: {exc}"
        ) from exc

    servers = document.get("mcp_servers")
    if servers is None:
        servers = tomlkit.table()
        document["mcp_servers"] = servers
    elif not isinstance(servers, Mapping):
        raise ValueError(
            f"{path} has a non-table mcp_servers value; it was left unchanged."
        )

    if _toml_server_matches(servers.get(OPENHCS_MCP_SERVER_NAME), launcher):
        return ClientConfigMutation(
            status=ClientUnchanged,
            config_path=os.fspath(path),
            backup_path=None,
            message="OpenHCS is already registered with ChatGPT desktop and Codex.",
        )

    server = (
        tomlkit.inline_table() if isinstance(servers, InlineTable) else tomlkit.table()
    )
    server.add("command", launcher.command)
    server.add("args", list(launcher.arguments))
    servers[OPENHCS_MCP_SERVER_NAME] = server
    rendered = tomlkit.dumps(document)
    if original is None:
        _atomic_config_create(path, rendered)
        status, backup_path = ClientRegistered, None
    else:
        backup_path = _atomic_config_replace(path, rendered, original=original)
        status = ClientUpdated
    return ClientConfigMutation(
        status=status,
        config_path=os.fspath(path),
        backup_path=backup_path,
        message=(
            "Registered OpenHCS in the shared ChatGPT desktop and Codex "
            "MCP configuration."
        ),
    )


def _update_json_mcp_servers(
    path: Path,
    launcher: McpLauncherSpec,
) -> ClientConfigMutation:
    source, original = _read_config(path)
    try:
        document = json.loads(source) if source else {}
    except json.JSONDecodeError as exc:
        raise ValueError(
            f"{path} is not valid JSON; it was left unchanged: {exc}"
        ) from exc
    if not isinstance(document, dict):
        raise ValueError(
            f"{path} must contain a JSON object; it was left unchanged."
        )
    servers = document.get("mcpServers")
    if servers is None:
        servers = {}
        document["mcpServers"] = servers
    elif not isinstance(servers, dict):
        raise ValueError(
            f"{path} has a non-object mcpServers value; it was left unchanged."
        )

    desired = launcher.stdio_server_entry()
    if servers.get(OPENHCS_MCP_SERVER_NAME) == desired:
        return ClientConfigMutation(
            status=ClientUnchanged,
            config_path=os.fspath(path),
            backup_path=None,
            message="OpenHCS is already registered with this client.",
        )

    servers[OPENHCS_MCP_SERVER_NAME] = desired
    rendered = f"{json.dumps(document, indent=2, ensure_ascii=False)}\n"
    if original is None:
        _atomic_config_create(path, rendered)
        status, backup_path = ClientRegistered, None
    else:
        backup_path = _atomic_config_replace(path, rendered, original=original)
        status = ClientUpdated
    return ClientConfigMutation(
        status=status,
        config_path=os.fspath(path),
        backup_path=backup_path,
        message="Registered OpenHCS in the client's MCP configuration.",
    )
