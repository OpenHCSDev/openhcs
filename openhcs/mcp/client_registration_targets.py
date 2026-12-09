from __future__ import annotations

import json
from pathlib import Path


from formbridge.runtime_platform import MacOSRuntimePlatform, WindowsRuntimePlatform
from openhcs.mcp.client_config_io import (
    HomeJsonMcpClientRegistrationMixin,
    _update_codex_toml,
    _update_json_mcp_servers,
)
from openhcs.mcp.client_registration import (
    OPENHCS_MCP_SERVER_NAME,
    ClaudeDesktopPlatformSemanticsABC,
    ClientConfigMutation,
    ClientRegistered,
    ClientRegistrationEnvironment,
    ConfigPathDiagnosticMixin,
    McpClientRegistrationTarget,
    McpLauncherSpec,
)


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
