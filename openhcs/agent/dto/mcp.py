"""MCP boundary DTOs for an application's headless agent API."""

from __future__ import annotations

from dataclasses import dataclass

from formbridge.contracts import AgentError, AgentTimedStatusEnvelope


class McpFailurePayload:
    """Shared marker for rejected or error MCP tool payloads."""

    @classmethod
    def reject_failure(cls, payload: object) -> object | None:
        return None if isinstance(payload, cls) else payload


@dataclass(frozen=True, slots=True)
class McpToolErrorResult(McpFailurePayload):
    """The failed tool boundary, shared by its producer and wire consumer."""

    schema_version: str
    ok: bool
    tool: str
    errors: tuple[AgentError, ...]

    def __post_init__(self) -> None:
        if self.ok or not self.errors:
            raise ValueError("An MCP tool failure requires ok=False and its cause.")


@dataclass(frozen=True, kw_only=True)
class McpProcessRecoveryFields:
    """Shared installation-pointer and restart status for a local MCP process."""

    installation_pointer_path: str | None
    installation_pointer_changed_since_import: bool
    installation_pointer_available: bool | None
    restart_required: bool
    restart_command: tuple[str, ...]
    restart_command_is_stable: bool
    automatic_recovery_on_reconnect: bool


@dataclass(frozen=True, kw_only=True)
class McpServerRecoveryResultFields(McpProcessRecoveryFields):
    """Shared server-process stale-source and reconnect fields for MCP boundary results."""

    server_process_id: int
    stale_source_paths: tuple[str, ...]
    recovery_reason: str
    reconnect_required: bool
    reconnect_owner: str | None
    retry_after_reconnect: bool


@dataclass(frozen=True, slots=True, kw_only=True)
class McpServerStaleErrorResult(McpServerRecoveryResultFields, McpToolErrorResult):
    """Failed boundary with the original stale-process recovery evidence."""

    server_started_at_unix: float
    restart_hint: str


McpBoundaryFailure = McpToolErrorResult | McpServerStaleErrorResult


@dataclass(frozen=True, slots=True, kw_only=True)
class McpServerHealthResult(McpServerRecoveryResultFields, AgentTimedStatusEnvelope):
    """Health payload returned by an application's MCP transport boundary."""

    service: str
    application_version: str
    packaged_resources_ready: bool
    packaged_resource_count: int
    missing_packaged_resource_paths: tuple[str, ...]
    server_source_path: str
    server_import_mtime_ns: int
    server_current_mtime_ns: int | None
    server_source_changed_since_import: bool
    restart_hint: str | None
