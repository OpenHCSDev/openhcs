"""Register the installed OpenHCS MCP server with local agent clients.

The native installers provide one stable launcher command.  This module projects
that command into each detected client's authoritative local configuration
surface without exposing the installer's versioned environment layout.
"""
from __future__ import annotations


import argparse
import json
import os
import shutil
import subprocess
import sys
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, ClassVar

from metaclass_registry import AutoRegisterMeta


from formbridge.runtime_platform import AgentRuntimePlatform
from openhcs.agent.skill_bundle import path_is_redirected
from openhcs.agent.skill_sync import (
    SkillSyncPartialFailure,
    SkillSyncReceipt,
    SkillSyncResult,
    installed_skill_bundle,
    sync_skills,
)

CLIENT_REGISTRATION_SCHEMA_VERSION = "openhcs.mcp.client-registration.v1"
OPENHCS_MCP_SERVER_NAME = "openhcs"


from openhcs.core.registry import KeyedAutoRegistry, NominalTypeKeyedRegistry


class ClientRegistrationStatus(KeyedAutoRegistry, registry_key="name"):
    """Installer-facing outcome of registering one client.

    Each outcome is a subclass; ``name`` is its spelling in the installer
    report.
    """

    @classmethod
    def failure_results(
        cls, result: ClientRegistrationResult
    ) -> tuple[ClientRegistrationResult, ...]:
        del result
        return ()

    @classmethod
    def synchronize_skills_for(
        cls,
        result: ClientRegistrationResult,
        host: ClientRegistrationEnvironment,
    ) -> ClientSkillSyncResult | None:
        target = McpClientRegistrationTarget.target_for_id(result.target_id)
        assert target is not None  # Successful results came from registered owners.
        return target.synchronise_skills(host, required=result.required)

    @classmethod
    def report_stream(cls) -> Any:
        return sys.stdout


class ClientRegistered(ClientRegistrationStatus):
    name = "registered"


class ClientUpdated(ClientRegistrationStatus):
    name = "updated"


class ClientUnchanged(ClientRegistrationStatus):
    name = "unchanged"


class ClientRegistrationFailed(ClientRegistrationStatus):
    name = "failed"

    @classmethod
    def failure_results(
        cls, result: ClientRegistrationResult
    ) -> tuple[ClientRegistrationResult, ...]:
        return (result,)

    @classmethod
    def synchronize_skills_for(
        cls,
        result: ClientRegistrationResult,
        host: ClientRegistrationEnvironment,
    ) -> ClientSkillSyncResult | None:
        del result, host
        return None

    @classmethod
    def report_stream(cls) -> Any:
        return sys.stderr


@dataclass(frozen=True, slots=True)
class McpLauncherSpec:
    """Stable stdio launcher supplied by a native installer."""

    command: str
    arguments: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        command_path = Path(self.command).expanduser()
        if not command_path.is_absolute():
            raise ValueError("MCP launcher command must be an absolute path.")
        if not all(isinstance(argument, str) for argument in self.arguments):
            raise TypeError("MCP launcher arguments must all be strings.")
        object.__setattr__(self, "command", os.fspath(command_path))

    def stdio_server_entry(self) -> dict[str, Any]:
        """Return the shared strict JSON representation for stdio clients."""
        return {
            "command": self.command,
            "args": list(self.arguments),
        }


ProcessRunner = Callable[..., subprocess.CompletedProcess[str]]
ExecutableResolver = Callable[[str], str | None]


@dataclass(frozen=True, slots=True)
class ClientRegistrationEnvironment:
    """Injectable host boundary used by registered client targets."""

    home: Path
    environ: Mapping[str, str]
    platform: type[AgentRuntimePlatform]
    executable_resolver: ExecutableResolver
    process_runner: ProcessRunner

    @classmethod
    def current(cls) -> ClientRegistrationEnvironment:
        """Capture the current user's client-registration environment."""
        return cls(
            home=Path.home(),
            environ=dict(os.environ),
            platform=AgentRuntimePlatform.current_type(),
            executable_resolver=shutil.which,
            process_runner=subprocess.run,
        )

    def executable(self, candidates: Sequence[str]) -> str | None:
        """Resolve the first usable executable from a client's candidates."""
        for candidate in candidates:
            resolved = self.executable_resolver(candidate)
            if resolved:
                return resolved
        return None


class ClaudeDesktopPlatformSemanticsABC(
    NominalTypeKeyedRegistry, registry_family=True
):
    """Registered owner of Claude Desktop paths for one supported platform."""

    @abstractmethod
    def config_path(self, environment: ClientRegistrationEnvironment) -> Path:
        """Return the documented per-user Claude Desktop configuration path."""
        raise NotImplementedError

    @abstractmethod
    def installation_paths(
        self,
        environment: ClientRegistrationEnvironment,
    ) -> tuple[Path, ...]:
        """Return stable desktop-app paths, excluding Claude Code CLI paths."""
        raise NotImplementedError

    def desktop_app_installed(
        self,
        environment: ClientRegistrationEnvironment,
    ) -> bool:
        """Return whether a declared desktop application path exists."""
        return any(path.exists() for path in self.installation_paths(environment))


@dataclass(frozen=True, kw_only=True)
class StatusConfigPathMixin:
    """Shared status, config_path, backup_path declarations."""

    __slots__ = ()

    status: type[ClientRegistrationStatus]
    config_path: str | None
    backup_path: str | None
    message: str


@dataclass(frozen=True, slots=True, kw_only=True)
class ClientConfigMutation(StatusConfigPathMixin):
    """Leaf-owned configuration mutation without duplicated client identity."""


@dataclass(frozen=True, slots=True, kw_only=True)
class ClientRegistrationResult(StatusConfigPathMixin):
    """Structured result for one explicitly requested or detected target."""

    target_id: str
    display_name: str
    required: bool
    detected: bool

    @classmethod
    def from_mutation(
        cls,
        target: type[McpClientRegistrationTarget],
        mutation: ClientConfigMutation,
        *,
        required: bool,
        detected: bool,
    ) -> ClientRegistrationResult:
        """Attach the owning target identity to a leaf mutation."""
        return cls(
            target_id=target.require_target_id(),
            display_name=target.display_name,
            status=mutation.status,
            required=required,
            detected=detected,
            config_path=mutation.config_path,
            backup_path=mutation.backup_path,
            message=mutation.message,
        )

    @classmethod
    def failure(
        cls,
        *,
        target_id: str,
        display_name: str,
        required: bool,
        detected: bool,
        message: str,
        config_path: Path | None = None,
    ) -> ClientRegistrationResult:
        """Construct a failure result at an orchestration boundary."""
        return cls(
            target_id=target_id,
            display_name=display_name,
            status=ClientRegistrationFailed,
            required=required,
            detected=detected,
            config_path=os.fspath(config_path) if config_path is not None else None,
            backup_path=None,
            message=message,
        )


@dataclass(frozen=True, slots=True)
class ClientSkillSyncResult:
    """Skill outcome independent of the client's MCP connection outcome."""

    target_id: str
    required: bool
    results: tuple[SkillSyncResult, ...] = ()
    error: str | None = None

    @property
    def failed(self) -> bool:
        return self.error is not None

    def for_result_main(self) -> None:
        """Handle result presence for main."""
        if self.error is not None:
            print(f'WARNING: {self.target_id} analysis skills were not refreshed: {self.error} Desktop integration remains published.', file=sys.stderr)

    def print_cli_summary(self) -> None:
        """Handle result presence for main."""
        if self.error is not None:
            print(f'{self.target_id} skills: {self.error}', file=sys.stderr)
        else:
            for skill in self.results:
                print(f'{self.target_id} skill: {skill.status} - {skill.path}')


@dataclass(frozen=True, slots=True)
class ClientRegistrationReport:
    """Installer-facing aggregate with explicit partial-success semantics."""

    schema_version: str
    ok: bool
    required_ok: bool
    results: tuple[ClientRegistrationResult, ...]
    skill_sync: tuple[ClientSkillSyncResult, ...] = ()

    @classmethod
    def from_results(
        cls,
        results: Sequence[ClientRegistrationResult],
        skill_sync: Sequence[ClientSkillSyncResult] = (),
    ) -> ClientRegistrationReport:
        """Summarize all attempted registrations without erasing successes."""
        frozen_results = tuple(results)
        frozen_skill_sync = tuple(skill_sync)
        failed = tuple(
            item
            for result in frozen_results
            for item in result.status.failure_results(result)
        )
        return cls(
            schema_version=CLIENT_REGISTRATION_SCHEMA_VERSION,
            ok=not failed
            and not any(result.failed for result in frozen_skill_sync),
            required_ok=(
                not any(result.required for result in failed)
                and not any(
                    result.required and result.failed
                    for result in frozen_skill_sync
                )
            ),
            results=frozen_results,
            skill_sync=frozen_skill_sync,
        )

    def as_dict(self) -> dict[str, Any]:
        """Return a JSON-native installer payload."""
        from python_introspect import to_jsonable

        return dict(to_jsonable(self))


class McpClientRegistrationTarget(ABC, metaclass=AutoRegisterMeta):
    """True owner for local MCP client detection and configuration."""

    __registry__: ClassVar[dict[str, type[McpClientRegistrationTarget]]] = {}
    __registry_key__ = "target_id"
    __skip_if_no_key__ = True
    __registry_name__ = "MCP client registration target"

    target_id: ClassVar[str | None] = None
    display_name: ClassVar[str] = ""

    @classmethod
    def skill_directory(cls, environment: ClientRegistrationEnvironment) -> Path | None:
        """Return a documented discovery directory, or no skill capability."""
        del environment
        return None

    @classmethod
    def alternate_skill_directories(
        cls, environment: ClientRegistrationEnvironment
    ) -> tuple[Path, ...]:
        """Return other known discovery paths that must not contain duplicates."""
        del environment
        return ()

    @classmethod
    def synchronise_skills(
        cls,
        environment: ClientRegistrationEnvironment,
        *,
        required: bool = False,
        managed_only: bool = False,
    ) -> ClientSkillSyncResult | None:
        """Sync the packaged bundle through this client's declared capability."""
        try:
            directory = cls.skill_directory(environment)
            if directory is None:
                return None
            bundle = installed_skill_bundle()
            roots = bundle.skill_roots()
            if managed_only:
                roots = tuple(
                    root
                    for root in roots
                    if (directory / root.name / SkillSyncReceipt.filename).is_file()
                )
            if not roots:
                return None
            for alternate in cls.alternate_skill_directories(environment):
                if alternate == directory:
                    continue
                for root in roots:
                    existing = alternate / root.name
                    if existing.exists() or path_is_redirected(existing):
                        raise ValueError(
                            f"Existing skill left unchanged: {existing}. "
                            "Resolve duplicate discovery before enabling managed sync."
                        )
            return ClientSkillSyncResult(
                target_id=cls.require_target_id(),
                required=required,
                results=sync_skills(
                    directory, bundle=bundle, managed_only=managed_only
                ),
            )
        except SkillSyncPartialFailure as exc:
            return ClientSkillSyncResult(
                target_id=cls.require_target_id(),
                required=required,
                results=exc.results,
                error=str(exc),
            )
        except (OSError, ValueError, TypeError, RuntimeError, KeyError, LookupError) as exc:
            # This optional post-publication step cannot invalidate a desktop update.
            return ClientSkillSyncResult(
                target_id=cls.require_target_id(), required=required, error=str(exc)
            )

    @classmethod
    def require_target_id(cls) -> str:
        """Return the declared stable target identity."""
        if cls.target_id is None:
            raise ValueError(f"{cls.__name__} must declare target_id.")
        return cls.target_id

    @classmethod
    def registered_targets(
        cls,
    ) -> tuple[type[McpClientRegistrationTarget], ...]:
        """Return all concrete client targets in declaration order."""
        return tuple(cls.__registry__.values())

    @classmethod
    def target_for_id(
        cls,
        target_id: str,
    ) -> type[McpClientRegistrationTarget] | None:
        """Resolve a target through the root registry."""
        return cls.__registry__.get(target_id)

    @classmethod
    @abstractmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        """Return whether this local client is installed or configured."""

    @classmethod
    @abstractmethod
    def register(
        cls,
        launcher: McpLauncherSpec,
        environment: ClientRegistrationEnvironment,
    ) -> ClientConfigMutation:
        """Project the stable launcher into this client's owned surface."""

    @classmethod
    def diagnostic_config_path(
        cls,
        environment: ClientRegistrationEnvironment,
    ) -> Path | None:
        """Return a useful path for failure diagnostics when one exists."""
        del environment
        return None


class ConfigPathDiagnosticMixin(McpClientRegistrationTarget):
    """Registration target whose diagnostic path is its own config path."""

    executable_candidates: ClassVar[tuple[str, ...]] = ()

    @classmethod
    def diagnostic_config_path(
        cls,
        environment: ClientRegistrationEnvironment,
    ) -> Path | None:
        return cls.config_path(environment)

    @classmethod
    def detected(cls, environment: ClientRegistrationEnvironment) -> bool:
        config_path = cls.config_path(environment)
        return (
            config_path.exists()
            or config_path.parent.exists()
            or environment.executable(cls.executable_candidates) is not None
        )


def register_mcp_clients(
    launcher: McpLauncherSpec,
    *,
    required_target_ids: Sequence[str] = (),
    register_detected: bool = False,
    sync_client_skills: bool = False,
    environment: ClientRegistrationEnvironment | None = None,
) -> ClientRegistrationReport:
    """Register required and detected clients through their nominal owners."""
    host = environment or ClientRegistrationEnvironment.current()
    results: list[ClientRegistrationResult] = []
    attempted_ids: set[str] = set()

    for target_id in dict.fromkeys(required_target_ids):
        attempted_ids.add(target_id)
        target = McpClientRegistrationTarget.target_for_id(target_id)
        if target is None:
            results.append(
                ClientRegistrationResult.failure(
                    target_id=target_id,
                    display_name=target_id,
                    required=True,
                    detected=False,
                    message=f"Unknown MCP client target: {target_id}",
                )
            )
            continue
        detected = False
        try:
            detected = target.detected(host)
            mutation = target.register(launcher, host)
            results.append(
                ClientRegistrationResult.from_mutation(
                    target,
                    mutation,
                    required=True,
                    detected=detected,
                )
            )
        except (OSError, ValueError, TypeError, RuntimeError, KeyError, LookupError) as exc:
            results.append(
                ClientRegistrationResult.failure(
                    target_id=target.require_target_id(),
                    display_name=target.display_name,
                    required=True,
                    detected=detected,
                    config_path=target.diagnostic_config_path(host),
                    message=str(exc),
                )
            )

    if register_detected:
        for target in McpClientRegistrationTarget.registered_targets():
            target_id = target.require_target_id()
            if target_id in attempted_ids:
                continue
            try:
                detected = target.detected(host)
            except (OSError, ValueError, TypeError, RuntimeError, KeyError, LookupError) as exc:
                results.append(
                    ClientRegistrationResult.failure(
                        target_id=target_id,
                        display_name=target.display_name,
                        required=False,
                        detected=False,
                        config_path=target.diagnostic_config_path(host),
                        message=f"Client detection failed: {exc}",
                    )
                )
                continue
            if not detected:
                continue
            try:
                mutation = target.register(launcher, host)
                results.append(
                    ClientRegistrationResult.from_mutation(
                        target,
                        mutation,
                        required=False,
                        detected=True,
                    )
                )
            except (OSError, ValueError, TypeError, RuntimeError, KeyError, LookupError) as exc:
                results.append(
                    ClientRegistrationResult.failure(
                        target_id=target_id,
                        display_name=target.display_name,
                        required=False,
                        detected=True,
                        config_path=target.diagnostic_config_path(host),
                        message=str(exc),
                    )
                )

    skill_results: list[ClientSkillSyncResult] = []
    if sync_client_skills:
        for result in results:
            skill_result = result.status.synchronize_skills_for(result, host)
            if skill_result is not None:
                skill_results.append(skill_result)
    return ClientRegistrationReport.from_results(results, skill_results)


def refresh_managed_client_skills(
    *,
    environment: ClientRegistrationEnvironment | None = None,
) -> tuple[ClientSkillSyncResult, ...]:
    """Refresh existing receipt-enrolled copies; never enrol a new client."""
    host = environment or ClientRegistrationEnvironment.current()
    results: list[ClientSkillSyncResult] = []
    for target in McpClientRegistrationTarget.registered_targets():
        result = target.synchronise_skills(host, managed_only=True)
        if result is not None:
            results.append(result)
    return tuple(results)


def _arguments_from_json(value: str) -> tuple[str, ...]:
    try:
        arguments = json.loads(value)
    except json.JSONDecodeError as exc:
        raise argparse.ArgumentTypeError(f"invalid JSON array: {exc}") from exc
    if not isinstance(arguments, list) or not all(
        isinstance(argument, str) for argument in arguments
    ):
        raise argparse.ArgumentTypeError("--args-json must be a JSON array of strings")
    return tuple(arguments)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Register the installed OpenHCS MCP server with local clients."
    )
    parser.add_argument(
        "--command",
        required=True,
        help="Absolute path to the installer's stable OpenHCS MCP launcher.",
    )
    launcher_arguments = parser.add_mutually_exclusive_group()
    launcher_arguments.add_argument(
        "--args-json",
        type=_arguments_from_json,
        default=None,
        help="JSON array of arguments passed to the stable launcher.",
    )
    launcher_arguments.add_argument(
        "--launcher-argument",
        action="append",
        default=None,
        help=(
            "One argument passed to the stable launcher; may be repeated. "
            "Use --launcher-argument=VALUE when VALUE begins with a dash."
        ),
    )
    parser.add_argument(
        "--register",
        action="append",
        default=[],
        metavar="TARGET",
        help="Required client target ID; may be repeated.",
    )
    parser.add_argument(
        "--register-detected",
        action="store_true",
        help="Also register clients detected on this host.",
    )
    parser.add_argument(
        "--sync-skills",
        action="store_true",
        help="Also install/update packaged skills for clients with documented support.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit the structured installer-facing JSON report.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Run the native-installer-facing client registration command."""
    parser = _parser()
    arguments = parser.parse_args(argv)
    if not arguments.register and not arguments.register_detected:
        parser.error("request at least one --register target or --register-detected")
    try:
        launcher = McpLauncherSpec(
            command=arguments.command,
            arguments=(
                arguments.args_json
                if arguments.args_json is not None
                else tuple(arguments.launcher_argument or ())
            ),
        )
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))

    report = register_mcp_clients(
        launcher,
        required_target_ids=arguments.register,
        register_detected=arguments.register_detected,
        sync_client_skills=arguments.sync_skills,
    )
    payload = report.as_dict()
    if arguments.json:
        print(json.dumps(payload, sort_keys=True))
    else:
        for result in report.results:
            print(
                f"{result.display_name}: {result.status.name} - {result.message}",
                file=result.status.report_stream(),
            )
        for result in report.skill_sync:
            result.print_cli_summary()
    return 0 if report.required_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
