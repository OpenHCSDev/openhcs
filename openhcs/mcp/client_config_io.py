from __future__ import annotations

import json
import os
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any, ClassVar

import tomlkit
from tomlkit.items import InlineTable

from openhcs.mcp.client_registration import (
    OPENHCS_MCP_SERVER_NAME,
    ClientConfigMutation,
    ClientRegistered,
    ClientRegistrationEnvironment,
    ClientUnchanged,
    ClientUpdated,
    ConfigPathDiagnosticMixin,
    McpLauncherSpec,
)

_CONFIG_MODE = 0o600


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
