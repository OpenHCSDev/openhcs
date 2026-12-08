"""MCP server adapter for the OpenHCS agent API."""

from __future__ import annotations

import logging
import os
import sys
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from enum import Enum
from functools import cached_property, wraps
from inspect import (
    Parameter,
    Signature,
    getsourcefile,
    iscoroutinefunction,
)
from inspect import (
    signature as inspect_signature,
)
from pathlib import Path

from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    AgentCapabilityInvocation,
    AgentCapabilityRegistry,
    AgentCapabilitySurfaceSelection,
    CapabilityMcpBinder,
    CapabilityTransport,
    FullLocalCapabilitySurfaceProfile,
    LocalCapabilitySurfaceProfile,
    agent_capability_declarations,
)
from python_introspect import JsonValue, to_jsonable

import formbridge as formbridge_package
import openhcs as openhcs_package
from openhcs.agent.capabilities import get_capability_registry
from formbridge.contracts import AgentError
from openhcs.agent.dto.common import SCHEMA_VERSION
from openhcs.agent.dto.mcp import (
    McpServerHealthResult,
    McpServerStaleErrorResult,
)
from formbridge.bridge.dto import UiBridgeConnectionSpec
from openhcs.agent.exceptions import AgentFacingErrorMixin
from openhcs.agent.knowledge_manifest import knowledge_base_source_paths_from_manifest
from openhcs.authoring.session.session import DispatcherThread
from openhcs.mcp.context import (
    OpenHCSAgentContext,
    create_agent_context,
)
from openhcs.mcp.control_timeout import McpViewerTimeoutPolicy
from openhcs.mcp.execution import McpMainThreadDispatcher
from openhcs.mcp.lifecycle import (
    McpProcessLifecycle,
    McpProcessRecoveryStatus,
)
from openhcs.mcp.server_connection_args import (
    McpUiBridgeConnectionRequest,
    McpViewerConnectionToolArgs,
    McpViewerConnectionToolFields,
    UiBridgeConnectionToolArgs,
)
from openhcs.mcp.server_tool_helpers import (
    RegisteredFamilyJsonSchema,
    _await_with_declared_progress,
    _mcp_tool_annotations,
    _mcp_tool_error_result,
    _mcp_tool_meta,
    _mcp_tool_result_contract,
    _request_parameter_annotation,
    _verbose_blocking_operation_diagnostics,
)

MCP_SERVER_INSTRUCTIONS = CapabilityTransport.LOCAL_STDIO.server_instructions()


MCP_HOSTED_SERVER_INSTRUCTIONS = (
    CapabilityTransport.HOSTED_STREAMABLE_HTTP.server_instructions()
)


class McpInvocationOutcome(str, Enum):
    """Transport-neutral result observed for one MCP capability invocation."""

    SUCCEEDED = "succeeded"
    FAILED = "failed"
    BLOCKED_STALE = "blocked_stale"


McpInvocationObserver = Callable[
    [type[AgentCapabilityDeclaration], McpInvocationOutcome],
    None,
]
_LOGGER = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class McpSourceSnapshot:
    exists: bool
    mtime_ns: int | None

    @classmethod
    def from_path(cls, source_path: Path) -> McpSourceSnapshot:
        try:
            stat_result = source_path.stat()
        except FileNotFoundError:
            return cls(exists=False, mtime_ns=None)
        return cls(
            exists=True,
            mtime_ns=stat_result.st_mtime_ns,
        )

    def mtime_entry(self, source_path: Path) -> tuple[tuple[Path, int], ...]:
        """Yield ``(source_path, mtime_ns)`` when the snapshot carries an mtime."""
        return () if self.mtime_ns is None else ((source_path, self.mtime_ns),)

    def for_snapshot_required_mcp_source_mtime_ns(self, source_path: Path) -> int:
        """Handle snapshot presence for _required_mcp_source_mtime_ns."""
        if self.mtime_ns is None:
            raise RuntimeError(f'MCP source path is missing at import: {source_path}')
        return self.mtime_ns


def _source_path_for_type(source_type: type) -> Path:
    source_file = getsourcefile(source_type)
    if source_file is None:
        raise RuntimeError(f"No source file available for {source_type.__qualname__}")
    return Path(source_file).resolve()


def _deduplicate_source_paths(source_paths: tuple[Path, ...]) -> tuple[Path, ...]:
    return tuple(dict.fromkeys(source_paths))


def _package_python_source_paths(package) -> tuple[Path, ...]:
    return tuple(
        sorted(
            path.resolve()
            for location in package.__path__
            for path in Path(location).rglob("*.py")
        )
    )


MCP_SERVER_PACKAGED_RESOURCE_PATHS = knowledge_base_source_paths_from_manifest()
MCP_SERVER_SOURCE_PATHS = _deduplicate_source_paths(
    (
        Path(__file__).resolve(),
        Path(create_agent_context.__code__.co_filename).resolve(),
        Path(get_capability_registry.__code__.co_filename).resolve(),
        Path(to_jsonable.__code__.co_filename).resolve(),
        *_package_python_source_paths(openhcs_package),
        *_package_python_source_paths(formbridge_package),
        *MCP_SERVER_PACKAGED_RESOURCE_PATHS,
    )
)
MCP_SERVER_IMPORT_SOURCE_SNAPSHOTS = {
    source_path: McpSourceSnapshot.from_path(source_path)
    for source_path in MCP_SERVER_SOURCE_PATHS
}
MCP_SERVER_IMPORT_SOURCE_MTIMES_NS = {
    path: mtime_ns
    for source_path, snapshot in MCP_SERVER_IMPORT_SOURCE_SNAPSHOTS.items()
    for path, mtime_ns in snapshot.mtime_entry(source_path)
}
MCP_SERVER_SOURCE_PATH = MCP_SERVER_SOURCE_PATHS[0]
MCP_SERVER_OPENHCS_VERSION = openhcs_package.__version__


def _required_mcp_source_mtime_ns(source_path: Path) -> int:
    snapshot = MCP_SERVER_IMPORT_SOURCE_SNAPSHOTS[source_path]
    return snapshot.for_snapshot_required_mcp_source_mtime_ns(source_path)


MCP_SERVER_IMPORT_MTIME_NS = _required_mcp_source_mtime_ns(MCP_SERVER_SOURCE_PATH)
MCP_SERVER_PROCESS_ID = os.getpid()
MCP_SERVER_IMPORTED_AT_UNIX = time.time()
MCP_SERVER_PROCESS_LIFECYCLE = McpProcessLifecycle.from_environment(
    fallback_restart_command=(sys.executable, "-m", __package__),
)


def _mcp_server_current_source_mtime_ns() -> int | None:
    try:
        return MCP_SERVER_SOURCE_PATH.stat().st_mtime_ns
    except FileNotFoundError:
        return None


def _mcp_server_stale_source_paths() -> tuple[Path, ...]:
    return tuple(
        source_path
        for source_path, import_snapshot in MCP_SERVER_IMPORT_SOURCE_SNAPSHOTS.items()
        if McpSourceSnapshot.from_path(source_path) != import_snapshot
    )


def _mcp_server_recovery_status(
    stale_source_paths: tuple[Path, ...] | None = None,
) -> McpProcessRecoveryStatus:
    resolved_stale_paths = (
        _mcp_server_stale_source_paths()
        if stale_source_paths is None
        else stale_source_paths
    )
    return MCP_SERVER_PROCESS_LIFECYCLE.recovery_status(
        source_changed=bool(resolved_stale_paths),
    )


def _mcp_server_process_generation_changed_since_import() -> bool:
    return _mcp_server_recovery_status().restart_required


def _mcp_server_restart_command() -> tuple[str, ...]:
    """Return the current lifecycle-owned reconnect command."""
    return _mcp_server_recovery_status().restart_command


def _mcp_server_missing_packaged_resource_paths() -> tuple[Path, ...]:
    """Return declared knowledge resources absent from this installation."""
    return tuple(
        resource_path
        for resource_path in MCP_SERVER_PACKAGED_RESOURCE_PATHS
        if not resource_path.is_file()
    )


def _mcp_transport_projected_result(
    capability: type[AgentCapabilityDeclaration],
    result,
    selection: AgentCapabilitySurfaceSelection,
):
    """Project transport-sensitive nominal results without capability-name checks."""
    return capability.project_mcp_transport_result(result, selection)


def _mcp_server_health() -> McpServerHealthResult:
    """Report this serving process's identity, freshness and recovery contract."""
    current_source_mtime_ns = _mcp_server_current_source_mtime_ns()
    stale_source_paths = _mcp_server_stale_source_paths()
    recovery = _mcp_server_recovery_status(stale_source_paths)
    missing_packaged_resource_paths = _mcp_server_missing_packaged_resource_paths()
    return McpServerHealthResult(
        schema_version=SCHEMA_VERSION,
        status="ok",
        started_at_unix=MCP_SERVER_IMPORTED_AT_UNIX,
        service="openhcs.mcp",
        openhcs_version=MCP_SERVER_OPENHCS_VERSION,
        packaged_resources_ready=not missing_packaged_resource_paths,
        packaged_resource_count=len(MCP_SERVER_PACKAGED_RESOURCE_PATHS),
        missing_packaged_resource_paths=tuple(
            str(resource_path) for resource_path in missing_packaged_resource_paths
        ),
        server_process_id=MCP_SERVER_PROCESS_ID,
        server_source_path=str(MCP_SERVER_SOURCE_PATH),
        server_import_mtime_ns=MCP_SERVER_IMPORT_MTIME_NS,
        server_current_mtime_ns=current_source_mtime_ns,
        server_source_changed_since_import=bool(stale_source_paths),
        stale_source_paths=tuple(str(source_path) for source_path in stale_source_paths),
        recovery_reason=recovery.reason.name,
        installation_pointer_path=recovery.installation_pointer_path,
        installation_pointer_changed_since_import=(
            recovery.installation_pointer_changed_since_import
        ),
        installation_pointer_available=recovery.installation_pointer_available,
        restart_required=recovery.restart_required,
        restart_command=recovery.restart_command,
        restart_command_is_stable=recovery.restart_command_is_stable,
        reconnect_required=recovery.restart_required,
        reconnect_owner=recovery.reconnect_owner,
        retry_after_reconnect=recovery.restart_required,
        automatic_recovery_on_reconnect=recovery.automatic_recovery_on_reconnect,
        restart_hint=recovery.hint,
    )


def _mcp_resource_function_name(resource_name: str) -> str:
    return (
        resource_name.replace("://", "_")
        .replace("/", "_")
        .replace("-", "_")
        .replace(":", "_")
    )


class McpCapabilityBinder(CapabilityMcpBinder):
    """MCP transport primitives an invocation composes into its tool or resource.

    Each capability's invocation decides its parameters, decoding and execution;
    this port supplies what only the MCP server owns: FastMCP registration, JSON
    Schema annotation, connection resolution, the surface-selected registry and
    the serving process's health.
    """

    def __init__(
        self,
        *,
        context: OpenHCSAgentContext,
        server,
        selection: AgentCapabilitySurfaceSelection,
        openhcs_tool,
        observe_invocation,
    ) -> None:
        self.context = context
        self._server = server
        self._selection = selection
        self._openhcs_tool = openhcs_tool
        self._observe_invocation = observe_invocation

    @cached_property
    def selected_registry(self) -> AgentCapabilityRegistry:
        return get_capability_registry(
            self._selection.transport,
            self._selection.local_profile,
        )

    def register_tool(
        self,
        declaration: type[AgentCapabilityDeclaration],
        invocation: AgentCapabilityInvocation,
    ) -> None:
        tool_signature = Signature(
            parameters=invocation.tool_parameters(declaration, self),
            return_annotation=dict,
        )

        def tool(**kwargs: JsonValue) -> dict:
            bound_arguments = tool_signature.bind_partial(**kwargs)
            bound_arguments.apply_defaults()
            return to_jsonable(
                invocation.invoke(declaration, self, bound_arguments.arguments)
            )

        self._describe(tool, declaration.name, declaration, tool_signature)
        self._openhcs_tool(
            capability=declaration,
            allow_stale_server=invocation.allow_stale_server,
        )(tool)

    def register_resource(
        self,
        declaration: type[AgentCapabilityDeclaration],
        invocation: AgentCapabilityInvocation,
    ) -> None:
        def resource() -> dict:
            if _mcp_server_process_generation_changed_since_import():
                self._observe_invocation(
                    declaration, McpInvocationOutcome.BLOCKED_STALE
                )
                return _mcp_server_stale_error(declaration.name)
            try:
                projected_result = _mcp_transport_projected_result(
                    declaration,
                    to_jsonable(invocation.invoke(declaration, self, {})),
                    self._selection,
                )
            except Exception:
                self._observe_invocation(declaration, McpInvocationOutcome.FAILED)
                raise
            self._observe_invocation(declaration, McpInvocationOutcome.SUCCEEDED)
            return projected_result

        self._describe(
            resource,
            _mcp_resource_function_name(declaration.name),
            declaration,
            Signature(return_annotation=dict),
        )
        self._server.resource(declaration.name)(resource)

    @staticmethod
    def _describe(function, name: str, declaration, function_signature) -> None:
        function.__name__ = name
        function.__qualname__ = name
        function.__doc__ = declaration.description
        function.__annotations__ = {
            parameter.name: parameter.annotation
            for parameter in function_signature.parameters.values()
        } | {"return": dict}
        function.__signature__ = function_signature

    @staticmethod
    def request_annotation(request_type: type, parameter_name: str, annotation):
        return _request_parameter_annotation(request_type, parameter_name, annotation)

    @staticmethod
    def ui_connection_parameter() -> Parameter:
        return Parameter(
            "connection",
            Parameter.KEYWORD_ONLY,
            default=None,
            annotation=McpUiBridgeConnectionRequest | None,
        )

    def ui_connection(self, arguments: Mapping[str, JsonValue]) -> UiBridgeConnectionSpec:
        connection = arguments["connection"]
        tool_args = (
            UiBridgeConnectionToolArgs.default()
            if connection is None
            else UiBridgeConnectionToolArgs.from_request(connection)
        )
        return tool_args.resolve(self.context)

    @staticmethod
    def viewer_connection_parameters() -> tuple[Parameter, ...]:
        return McpViewerConnectionToolFields.signature_parameters(McpViewerTimeoutPolicy)

    @staticmethod
    def viewer_control(
        arguments: Mapping[str, JsonValue],
    ) -> McpViewerConnectionToolArgs:
        return McpViewerConnectionToolFields.from_tool_arguments(
            arguments
        ).to_control_args(McpViewerTimeoutPolicy)

    @staticmethod
    def server_health() -> McpServerHealthResult:
        return _mcp_server_health()


def build_server(
    context: OpenHCSAgentContext | None = None,
    *,
    fastmcp_factory=None,
    capability_transport: CapabilityTransport = CapabilityTransport.LOCAL_STDIO,
    capability_surface_profile: LocalCapabilitySurfaceProfile | None = None,
    invocation_observer: McpInvocationObserver | None = None,
    main_thread_dispatcher: McpMainThreadDispatcher | None = None,
):
    """Build the transport-neutral FastMCP surface without importing GUI services.

    ``fastmcp_factory`` is the construction seam for a separately configured
    transport wrapper. It must accept the canonical server name and instructions;
    authentication and transport security remain the wrapper's responsibility.
    """
    if fastmcp_factory is None:
        try:
            from mcp.server.fastmcp import FastMCP
        except ImportError as exc:
            raise RuntimeError(
                "The OpenHCS MCP server requires the optional 'mcp' dependency. "
                "Install with `pip install -e .[mcp]`."
            ) from exc
        fastmcp_factory = FastMCP

    ctx = context or create_agent_context()
    dispatcher = (
        main_thread_dispatcher
        if main_thread_dispatcher is not None
        else McpMainThreadDispatcher()
    )
    agent_ctx = OpenHCSAgentContext.coerce_optional(ctx)
    if agent_ctx is not None:
        # The session runs ObjectState work on the transport's main thread;
        # test doubles that carry only some services have no session.

        agent_ctx.bind_main_thread(DispatcherThread(dispatcher))
    capability_surface_selection = AgentCapabilitySurfaceSelection(
        transport=capability_transport,
        local_profile=(
            FullLocalCapabilitySurfaceProfile()
            if capability_surface_profile is None
            else capability_surface_profile
        ),
    )
    server = fastmcp_factory(
        "OpenHCS",
        instructions=capability_transport.server_instructions(),
    )

    def observe_invocation(
        capability: type[AgentCapabilityDeclaration],
        outcome: McpInvocationOutcome,
    ) -> None:
        if invocation_observer is None:
            return
        try:
            invocation_observer(capability, outcome)
        except Exception:
            _LOGGER.exception(
                "OpenHCS MCP invocation observer failed for %s",
                capability.name,
            )

    def openhcs_tool(
        *,
        capability: type[AgentCapabilityDeclaration],
        allow_stale_server: bool = False,
    ):
        def decorator(fn):
            def stale_result():
                if (
                    allow_stale_server
                    or not _mcp_server_process_generation_changed_since_import()
                ):
                    return None
                observe_invocation(
                    capability,
                    McpInvocationOutcome.BLOCKED_STALE,
                )
                return _mcp_server_stale_error(fn.__name__)

            def project_success(result):
                projected_result = _mcp_transport_projected_result(
                    capability,
                    result,
                    capability_surface_selection,
                )
                observe_invocation(
                    capability,
                    McpInvocationOutcome.SUCCEEDED,
                )
                return projected_result

            def project_agent_error(error: AgentError):
                observe_invocation(
                    capability,
                    McpInvocationOutcome.FAILED,
                )
                return _mcp_tool_error_result(fn.__name__, error)

            def project_failure(exception: Exception):
                return project_agent_error(
                    AgentError.from_exception(
                        "mcp_tool_failed",
                        exception,
                        hint="The MCP server caught this exception at the tool boundary.",
                    )
                )

            if capability.declares_progress_heartbeat():
                from mcp.server.fastmcp import Context

                @wraps(fn)
                async def guarded_tool(mcp_context: Context, *args, **kwargs):
                    stale = stale_result()
                    if stale is not None:
                        return stale

                    async def invoke():
                        if iscoroutinefunction(fn):
                            return await fn(*args, **kwargs)
                        return await capability.invoke_sync_with_progress(
                            dispatcher, fn, *args, **kwargs
                        )

                    try:
                        with _verbose_blocking_operation_diagnostics(capability):
                            result = await _await_with_declared_progress(
                                capability,
                                mcp_context,
                                invoke(),
                            )
                        return project_success(result)
                    except AgentFacingErrorMixin as exc:
                        return project_agent_error(exc.to_agent_error())
                    except Exception as exc:
                        return project_failure(exc)

                guarded_annotations = {
                    "mcp_context": Context,
                    **fn.__annotations__,
                }
                guarded_signature = Signature(
                    parameters=(
                        Parameter(
                            "mcp_context",
                            Parameter.POSITIONAL_OR_KEYWORD,
                            annotation=Context,
                        ),
                        *inspect_signature(fn).parameters.values(),
                    ),
                    return_annotation=inspect_signature(fn).return_annotation,
                )
            elif iscoroutinefunction(fn):

                @wraps(fn)
                async def guarded_tool(*args, **kwargs):
                    stale = stale_result()
                    if stale is not None:
                        return stale
                    try:
                        result = await fn(*args, **kwargs)
                        return project_success(result)
                    except AgentFacingErrorMixin as exc:
                        return project_agent_error(exc.to_agent_error())
                    except Exception as exc:
                        return project_failure(exc)

                guarded_annotations = dict(fn.__annotations__)
                guarded_signature = inspect_signature(fn)

            else:

                @wraps(fn)
                async def guarded_tool(*args, **kwargs):
                    stale = stale_result()
                    if stale is not None:
                        return stale
                    try:
                        result = await dispatcher.invoke(lambda: fn(*args, **kwargs))
                        return project_success(result)
                    except AgentFacingErrorMixin as exc:
                        return project_agent_error(exc.to_agent_error())
                    except Exception as exc:
                        return project_failure(exc)

                guarded_annotations = dict(fn.__annotations__)
                guarded_signature = inspect_signature(fn)

            guarded_tool.__annotations__ = guarded_annotations
            result_contract = _mcp_tool_result_contract(capability)
            guarded_tool.__annotations__["return"] = result_contract
            guarded_tool.__signature__ = guarded_signature.replace(
                return_annotation=result_contract
            )
            server.tool(
                name=capability.name,
                title=capability.title,
                description=capability.description,
                annotations=_mcp_tool_annotations(capability),
                meta=_mcp_tool_meta(capability),
                structured_output=True,
            )(guarded_tool)
            # Keep the SDK's declaration-generated model as the argument owner.
            # Its default extra-ignore policy otherwise drops endpoint intent
            # before our request DTO can reject an undeclared parameter.
            registered_tool = server._tool_manager.get_tool(capability.name)
            argument_model = registered_tool.fn_metadata.arg_model
            argument_model.model_config["extra"] = "forbid"
            argument_model.model_rebuild(force=True)
            registered_tool.parameters = argument_model.model_json_schema(
                by_alias=True, schema_generator=RegisteredFamilyJsonSchema
            )
            return guarded_tool

        return decorator

    binder = McpCapabilityBinder(
        context=ctx,
        server=server,
        selection=capability_surface_selection,
        openhcs_tool=openhcs_tool,
        observe_invocation=observe_invocation,
    )
    for declaration in agent_capability_declarations():
        if capability_surface_selection.includes(declaration):
            declaration.invocation.bind_mcp(declaration, binder)

    return server


def _mcp_server_stale_error(tool_name: str) -> JsonValue:
    stale_source_paths = _mcp_server_stale_source_paths()
    recovery = _mcp_server_recovery_status(stale_source_paths)
    stale_path = recovery.resolved_stale_path(
        stale_source_paths, MCP_SERVER_SOURCE_PATH
    )
    return to_jsonable(
        McpServerStaleErrorResult(
            schema_version=SCHEMA_VERSION,
            ok=False,
            tool=tool_name,
            errors=(
                AgentError(
                    code="mcp_server_stale",
                    message=(
                        "The OpenHCS MCP process generation changed after this "
                        "process started. Reconnect before using agent tools."
                    ),
                    hint=recovery.hint,
                    path=stale_path,
                ),
            ),
            server_process_id=MCP_SERVER_PROCESS_ID,
            server_started_at_unix=MCP_SERVER_IMPORTED_AT_UNIX,
            stale_source_paths=tuple(
                str(source_path) for source_path in stale_source_paths
            ),
            recovery_reason=recovery.reason.name,
            installation_pointer_path=recovery.installation_pointer_path,
            installation_pointer_changed_since_import=(
                recovery.installation_pointer_changed_since_import
            ),
            installation_pointer_available=recovery.installation_pointer_available,
            restart_required=recovery.restart_required,
            restart_command=recovery.restart_command,
            restart_command_is_stable=recovery.restart_command_is_stable,
            reconnect_required=recovery.restart_required,
            reconnect_owner=recovery.reconnect_owner,
            retry_after_reconnect=recovery.restart_required,
            automatic_recovery_on_reconnect=(recovery.automatic_recovery_on_reconnect),
            restart_hint=recovery.hint or "",
        )
    )
