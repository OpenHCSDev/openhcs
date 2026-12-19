"""Operate an installed OpenHCS GUI through MCP outside the source checkout."""

from __future__ import annotations

import argparse
import faulthandler
import hashlib
import json
import os
import shutil
import sys
import tempfile
import threading
import time
from collections.abc import Sequence
from concurrent.futures import Future
from dataclasses import asdict, dataclass, field, replace
from enum import Enum
from importlib.metadata import distribution
from pathlib import Path
from typing import TYPE_CHECKING, TypeVar

if TYPE_CHECKING:
    from arraypipe.agent.dto.runtime_bootstrap_dto import RuntimeServerInfo
    from arraypipe.agent.services.endpoint_function_catalog_service import ZMQFunctionCatalogService
    from zmqruntime import OperationDeadline

    from formbridge.bridge.dto import (
        UiActionInvokeResult,
        UiWindowCatalog,
        UiWindowSnapshotResult,
    )
    from arraypipe.mcp.dev_client import McpDevClient, McpDevCommandExecution
    from openhcs.pyqt_gui.config import UIConfig
    from openhcs.application.zmq_config import OpenHCSZMQConfig

JsonValue = str | int | bool | None | list["JsonValue"] | dict[str, "JsonValue"]
AgentDtoT = TypeVar("AgentDtoT")
ResultT = TypeVar("ResultT")


@dataclass(frozen=True, slots=True)
class InstalledGuiSmokeTiming:
    """One safety budget for the complete installed-GUI acceptance process."""

    operation_timeout_seconds: float = 300.0
    process_exit_grace_seconds: float = 30.0

    def __post_init__(self) -> None:
        if self.operation_timeout_seconds <= 0:
            raise ValueError("Installed GUI smoke timeout must be positive.")
        if self.process_exit_grace_seconds <= 0:
            raise ValueError("Installed GUI smoke exit grace must be positive.")

    @property
    def subprocess_timeout_seconds(self) -> float:
        """Allow the owned operation deadline plus bounded teardown time."""

        return self.operation_timeout_seconds + self.process_exit_grace_seconds


INSTALLED_GUI_SMOKE_TIMING = InstalledGuiSmokeTiming()


class InstalledGuiSmokePhase(str, Enum):
    """Stable acceptance phases emitted by the installed-GUI probe."""

    VALIDATING_PACKAGE = "validating installed package"
    CONSTRUCTING_APPLICATION = "constructing installed application"
    STARTING_APPLICATION = "starting installed application"
    MAIN_WINDOW_READY = "main window painted and ready"
    WAITING_FOR_FUNCTION_CATALOG = "waiting for endpoint function catalog"
    FUNCTION_CATALOG_READY = "endpoint function catalog ready"
    VALIDATING_EXECUTION_ENDPOINT = "validating execution endpoint"
    STARTING_MCP_SESSION = "starting packaged MCP session"
    MCP_SESSION_READY = "packaged MCP session ready"
    INVOKING_UI_ACTION = "invoking live UI action"
    CAPTURING_WINDOWS = "capturing live windows"
    LIVE_MCP_COMPLETE = "packaged MCP operation complete"
    CLOSING_APPLICATION = "closing installed application"
    APPLICATION_EXITED = "installed application exited"
    STOPPING_EXECUTION_ENDPOINT = "stopping isolated execution endpoint"
    EXECUTION_ENDPOINT_STOPPED = "isolated execution endpoint stopped"
    TIMED_OUT = "acceptance deadline expired"
    FAILED = "acceptance failed"
    COMPLETE = "acceptance complete"


class InstalledGuiSmokeEvidenceJournal:
    """Persist phase evidence while the acceptance process is still running."""

    file_name = "installed-gui-phases.jsonl"

    def __init__(self, evidence_directory: Path) -> None:
        evidence_directory.mkdir(parents=True, exist_ok=True)
        self.path = evidence_directory / self.file_name
        self.path.write_text("", encoding="utf-8")
        self._started_at = time.monotonic()
        self._lock = threading.Lock()

    def record(
        self,
        phase: InstalledGuiSmokePhase,
        *,
        detail: str | None = None,
    ) -> None:
        """Append and flush one typed phase projection."""

        payload: dict[str, str | float] = {
            "phase": phase.value,
            "elapsed_seconds": round(time.monotonic() - self._started_at, 3),
        }
        if detail is not None:
            payload["detail"] = detail
        line = json.dumps(payload, sort_keys=True)
        with self._lock, self.path.open("a", encoding="utf-8") as stream:
            stream.write(f"{line}\n")
            stream.flush()
            os.fsync(stream.fileno())
        message = f"Installed GUI smoke phase: {phase.value}"
        if detail is not None:
            message = f"{message} ({detail})"
        print(message, file=sys.stderr, flush=True)


class InstalledGuiSnapshotEvidenceAuthority:
    """Retain capability-owned native screenshot evidence for CI."""

    @staticmethod
    def _require_content_identity(
        path: Path,
        *,
        sha256: str,
        size_bytes: int,
    ) -> None:
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                digest.update(chunk)
        if digest.hexdigest() != sha256:
            raise AssertionError(
                "Installed GUI snapshot SHA-256 does not match its file."
            )
        if path.stat().st_size != size_bytes:
            raise AssertionError("Installed GUI snapshot size does not match its file.")

    @classmethod
    def retain(
        cls,
        result: UiWindowSnapshotResult,
        *,
        evidence_directory: Path,
    ) -> UiWindowSnapshotResult:
        """Validate and retain one capability result without mirroring its fields."""

        if not result.captured or result.errors:
            raise AssertionError(f"Installed GUI snapshot failed: {result}")
        resource = result.resource
        if resource is None or resource.path is None:
            raise AssertionError("Installed GUI snapshot omitted its resource path.")
        if resource.sha256 is None or resource.size_bytes is None:
            raise AssertionError("Installed GUI snapshot omitted content identity.")
        if resource.mime_type != "image/png":
            raise AssertionError(
                f"Installed GUI snapshot has unexpected MIME type: {resource.mime_type}"
            )
        if result.width is None or result.width <= 0:
            raise AssertionError("Installed GUI snapshot omitted a valid width.")
        if result.height is None or result.height <= 0:
            raise AssertionError("Installed GUI snapshot omitted a valid height.")

        source_path = Path(resource.path).resolve()
        evidence_root = evidence_directory.resolve()
        if source_path.suffix.lower() != ".png" or not source_path.is_file():
            raise AssertionError(
                f"Installed GUI snapshot is not a readable PNG: {source_path}"
            )
        cls._require_content_identity(
            source_path,
            sha256=resource.sha256,
            size_bytes=resource.size_bytes,
        )

        evidence_root.mkdir(parents=True, exist_ok=True)
        snapshot_path = evidence_root / source_path.name
        if source_path != snapshot_path:
            shutil.copy2(source_path, snapshot_path)
        cls._require_content_identity(
            snapshot_path,
            sha256=resource.sha256,
            size_bytes=resource.size_bytes,
        )
        return replace(
            result,
            output_dir_path=str(evidence_root),
            resource=replace(
                resource,
                uri=snapshot_path.as_uri(),
                path=str(snapshot_path),
            ),
        )


@dataclass(frozen=True, slots=True)
class InstalledFunctionCatalogSmokeResult:
    """Evidence that the GUI-prewarmed endpoint catalogue is usable."""

    resolved_function_id: str
    resolved_import_path: str
    revision: str
    total: int


@dataclass(frozen=True, slots=True)
class InstalledExecutionServerLogEvidence:
    """Readable output observed at the exact log advertised by the endpoint."""

    path: str
    observed_size_bytes: int

    @classmethod
    def from_runtime_server_info(
        cls,
        server_info: RuntimeServerInfo,
    ) -> InstalledExecutionServerLogEvidence:
        """Require a ready endpoint whose advertised log contains output."""

        if not server_info.reachable or server_info.ready is not True:
            raise AssertionError(
                f"Installed execution server is not ready: {server_info}"
            )
        if server_info.log_file_path is None:
            raise AssertionError("Installed execution server advertised no log file.")

        log_path = Path(server_info.log_file_path).resolve()
        if not log_path.is_file():
            raise AssertionError(
                f"Installed execution server log is not readable: {log_path}"
            )
        size_bytes = log_path.stat().st_size
        if size_bytes <= 0:
            raise AssertionError(f"Installed execution server log is empty: {log_path}")

        return cls(
            path=str(log_path),
            observed_size_bytes=size_bytes,
        )


@dataclass(frozen=True, slots=True)
class InstalledLiveMcpSmokeResult:
    """Typed evidence from the packaged MCP operating the live packaged GUI."""

    action_status: str
    bridge_count: int
    bridge_port: int
    bridge_reachable: bool
    bridge_transport: str
    execution_server_log: InstalledExecutionServerLogEvidence
    function_catalog: InstalledFunctionCatalogSmokeResult
    health_status: str
    mcp_server_source_path: str
    mcp_server_version: str
    snapshots: tuple[UiWindowSnapshotResult, ...]
    window_count_after_action: int
    window_count_before_action: int


@dataclass(frozen=True, slots=True)
class InstalledGuiSmokeResult:
    """Validated installed-GUI and packaged-MCP lifecycle evidence."""

    execution_port: int
    execution_transport: str
    exit_code: int
    openhcs_version: str
    package_path: str
    qt_platform: str
    ready: bool
    startup_error: str | None
    timed_out: bool
    visible: bool
    live_mcp: InstalledLiveMcpSmokeResult

    def payload(self, *, working_directory: Path) -> dict[str, JsonValue]:
        """Project the typed result into the script's JSON boundary."""

        return {
            **asdict(self),
            "working_directory": str(working_directory),
        }


@dataclass(slots=True)
class _StartupObservation:
    """Paint evidence plus one terminal authority for the asynchronous smoke."""

    ready: bool = False
    visible: bool = False
    _completion: Future[InstalledLiveMcpSmokeResult] = field(default_factory=Future)

    def record_ready(self, *, visible: bool) -> None:
        self.ready = True
        self.visible = visible

    def record_failure(self, error: BaseException) -> bool:
        """Settle the smoke with its originating failure exactly once."""

        if self._completion.done():
            return False
        self._completion.set_exception(
            AssertionError(
                f"Installed GUI/MCP smoke failed: {type(error).__name__}: {error}"
            )
        )
        return True

    def record_live_mcp(self, result: InstalledLiveMcpSmokeResult) -> bool:
        """Settle the smoke with its live MCP evidence exactly once."""

        if self._completion.done():
            return False
        self._completion.set_result(result)
        return True

    def record_timeout(self, *, timeout_seconds: float) -> bool:
        """Settle the smoke with its acceptance deadline exactly once."""

        if self._completion.done():
            return False
        self._completion.set_exception(
            TimeoutError(
                "Installed GUI/MCP smoke did not complete within "
                f"{timeout_seconds:g} seconds."
            )
        )
        return True

    def result(
        self,
        *,
        execution_port: int,
        execution_transport: str,
        exit_code: int,
        openhcs_version: str,
        package_path: Path,
        qt_platform: str,
    ) -> InstalledGuiSmokeResult:
        """Validate the observed lifecycle and freeze its evidence."""

        live_mcp = self._completion.result()
        if not self.ready or not self.visible:
            raise AssertionError(
                "Installed GUI did not become visibly ready: "
                f"ready={self.ready}, visible={self.visible}"
            )
        if exit_code != 0:
            raise AssertionError(f"Installed GUI exited with {exit_code}.")
        return InstalledGuiSmokeResult(
            execution_port=execution_port,
            execution_transport=execution_transport,
            exit_code=exit_code,
            openhcs_version=openhcs_version,
            package_path=str(package_path),
            qt_platform=qt_platform,
            ready=self.ready,
            startup_error=None,
            timed_out=False,
            visible=self.visible,
            live_mcp=live_mcp,
        )


def assert_not_source_checkout_import(
    *,
    package_path: Path,
    forbidden_root: Path,
) -> None:
    """Reject a source-owned import without rejecting an in-tree wheel venv."""

    if package_path.is_relative_to(forbidden_root / "openhcs"):
        raise AssertionError(
            "Smoke test imported the source checkout instead of the wheel: "
            f"{package_path}"
        )


def with_isolated_runtime_topology(
    ui_config: UIConfig,
    *,
    descriptor_path: Path,
) -> UIConfig:
    """Allocate execution and bridge endpoints through their transport owner."""

    from zmqruntime import DataControlPortPairAuthority, resolve_transport_mode

    transport_config = ui_config.zmq
    execution_pair = DataControlPortPairAuthority.acquire(
        transport_config,
        transport_mode=transport_config.transport_mode,
        host=transport_config.client_host,
    )
    isolated_transport_config = replace(
        transport_config,
        default_port=execution_pair.data_port,
    )

    bridge_config = ui_config.agent_bridge
    bridge_transport_config = replace(
        isolated_transport_config,
        default_port=bridge_config.require_port("Installed GUI bridge smoke"),
    )
    bridge_mode = resolve_transport_mode(bridge_config.transport_mode)
    bridge_pair = DataControlPortPairAuthority.acquire(
        bridge_transport_config,
        transport_mode=bridge_mode,
        excluded=(execution_pair.data_port, execution_pair.control_port),
        host=bridge_config.host,
    )
    return replace(
        ui_config,
        zmq=isolated_transport_config,
        agent_bridge=replace(
            bridge_config,
            enabled=True,
            port=bridge_pair.data_port,
            transport_mode=bridge_mode,
            descriptor_file_path=descriptor_path,
        ),
    )


def _typed_tool_payload(
    execution: McpDevCommandExecution,
    *,
    capability,
    payload_type: type[AgentDtoT],
) -> AgentDtoT:
    """Require one successful MCP command and return its declared result."""

    from arraypipe.mcp.dev_client_models import McpDevToolBatchResponse

    if execution.returncode != 0:
        diagnostics = execution.rendered_output
        if execution.server_stderr_tail:
            diagnostics += f"\nMCP stderr:\n{execution.server_stderr_tail}"
        raise AssertionError(diagnostics)
    payload = McpDevToolBatchResponse.for_rendering(execution.payload).payload_for(
        capability
    )
    if not isinstance(payload, payload_type):
        raise AssertionError(
            f"MCP response omitted the {payload_type.__name__} result of "
            f"{capability.name!r}."
        )
    return payload


def accepted_ui_action_status(action_result: UiActionInvokeResult) -> str:
    """The wire name of the accepted status; fail unless the GUI took the action."""

    from formbridge.bridge.dto import ActionAccepted

    if action_result.status is not ActionAccepted:
        raise AssertionError(f"Installed UI action was not accepted: {action_result}")
    return action_result.status.name


def _window_ids(catalog: UiWindowCatalog) -> frozenset[str]:
    return frozenset(window.window_id for window in catalog.windows)


def _capture_installed_gui_snapshot(
    client: McpDevClient,
    *,
    descriptor_path: Path,
    evidence_directory: Path,
    timeout_seconds: float,
    window_id: str,
) -> UiWindowSnapshotResult:
    """Capture one live window through the production MCP capability."""

    from formbridge.services.window_snapshot import WindowSnapshotCaptureScope

    from arraypipe.agent.ui_bridge_capabilities import UiSnapshotWindowCapability
    from formbridge.bridge.dto import UiWindowSnapshotResult
    from arraypipe.mcp.dev_client_commands.ui_inspection_commands import WindowSnapshotCommandSpec

    execution = client.execute(
        (
            WindowSnapshotCommandSpec.command,
            window_id,
            "--capture-scope",
            WindowSnapshotCaptureScope.WINDOW.value,
            "--descriptor-file-path",
            str(descriptor_path),
            "--json",
        ),
        timeout_seconds=timeout_seconds,
    )
    result = _typed_tool_payload(
        execution,
        capability=UiSnapshotWindowCapability,
        payload_type=UiWindowSnapshotResult,
    )
    return InstalledGuiSnapshotEvidenceAuthority.retain(
        result,
        evidence_directory=evidence_directory,
    )


def _result_within(future: Future[ResultT], deadline: OperationDeadline) -> ResultT:
    """Wait inside the smoke deadline; an owner's own timeout stays its own."""

    try:
        return future.result(timeout=deadline.remaining_seconds())
    except TimeoutError as error:
        if not future.cancelled() and future.done() and future.exception() is error:
            raise
        raise deadline.timeout_error() from error


def verify_installed_function_catalog(
    service: ZMQFunctionCatalogService,
    *,
    execution_services_prepared: Future[None],
    deadline: OperationDeadline,
) -> InstalledFunctionCatalogSmokeResult:
    """Require the GUI's background endpoint catalogue and one usable reference.

    The catalog attaches only to an existing endpoint, so first wait for the
    GUI's own endpoint start and catalog prewarm to finish.
    """

    _result_within(execution_services_prepared, deadline)
    page = _result_within(service.prepare(), deadline)
    if not page.revision.strip():
        raise AssertionError("Installed function catalog omitted its revision.")
    if page.total <= 0 or not page.items:
        raise AssertionError("Installed function catalog is empty.")
    if page.total != len(page.items):
        raise AssertionError(
            "Installed function catalog read was incomplete: "
            f"total={page.total} items={len(page.items)}"
        )

    entry = page.items[0]
    resolved = service.resolve(entry.function_id)
    if not callable(resolved):
        raise TypeError(
            "Installed function catalog returned a non-callable reference: "
            f"{entry.function_id}"
        )
    return InstalledFunctionCatalogSmokeResult(
        resolved_function_id=entry.function_id,
        resolved_import_path=entry.import_path,
        revision=page.revision,
        total=page.total,
    )


def run_installed_live_mcp_smoke(
    *,
    descriptor_path: Path,
    evidence_directory: Path,
    forbidden_root: Path,
    function_catalog_service: ZMQFunctionCatalogService,
    execution_services_prepared: Future[None],
    execution_config: OpenHCSZMQConfig,
    deadline: OperationDeadline,
    journal: InstalledGuiSmokeEvidenceJournal,
) -> InstalledLiveMcpSmokeResult:
    """Operate one live packaged GUI through one packaged desktop MCP session."""

    from arraypipe.agent.capabilities import (
        DesktopLocalCapabilitySurfaceProfile,
        HealthCheckCapability,
    )
    from arraypipe.agent.ui_bridge_capabilities import (
        UiBridgeStatusCapability,
        UiInvokeActionCapability,
        UiListBridgesCapability,
        UiListWindowsCapability,
    )
    from arraypipe.agent.dto.mcp import McpServerHealthResult
    from formbridge.bridge.dto import (
        UiActionInvokeResult,
        UiBridgeCatalog,
        UiBridgeStatus,
        UiWindowCatalog,
    )
    from arraypipe.agent.services.runtime_server_service import RuntimeServerService
    from arraypipe.authoring.ui_identities import (
        DatasetListWidgetIdentity,
        MainWindowWidgetIdentity,
    )
    from arraypipe.authoring.session.operations.datasets import ShowDatasetCode
    from arraypipe.mcp.dev_client_command_base import CapabilityBackedCommandSpec
    from arraypipe.mcp.dev_client_commands.ui import InvokeActionCommandSpec
    from arraypipe.mcp.dev_client import McpDevClient
    from arraypipe.mcp.dev_client_commands.ui_inspection_commands import UiSmokeCommandSpec

    journal.record(InstalledGuiSmokePhase.WAITING_FOR_FUNCTION_CATALOG)
    function_catalog = verify_installed_function_catalog(
        function_catalog_service,
        execution_services_prepared=execution_services_prepared,
        deadline=deadline,
    )
    journal.record(
        InstalledGuiSmokePhase.FUNCTION_CATALOG_READY,
        detail=f"{function_catalog.total} functions",
    )
    journal.record(InstalledGuiSmokePhase.VALIDATING_EXECUTION_ENDPOINT)
    runtime_info = RuntimeServerService(config=execution_config).server_info(
        host=execution_config.client_host,
        port=execution_config.default_port,
        transport_mode=execution_config.transport_mode,
        persistent=execution_config.persistent,
        timeout_ms=execution_config.server_info_timeout_ms,
    )
    execution_server_log = InstalledExecutionServerLogEvidence.from_runtime_server_info(
        runtime_info
    )
    windows_command = CapabilityBackedCommandSpec.for_capability_name(
        UiListWindowsCapability.name
    )
    if windows_command is None:
        raise AssertionError("The desktop MCP surface has no window-list command.")

    journal.record(InstalledGuiSmokePhase.STARTING_MCP_SESSION)
    with McpDevClient(
        sys.executable,
        surface_profile=DesktopLocalCapabilitySurfaceProfile(),
        initialize_timeout_seconds=deadline.remaining_seconds(),
    ) as client:
        timeout_text = f"{deadline.remaining_seconds():g}"
        smoke_execution = client.execute(
            (UiSmokeCommandSpec.command, "--timeout-seconds", timeout_text),
            timeout_seconds=deadline.remaining_seconds(),
        )
        health = _typed_tool_payload(
            smoke_execution,
            capability=HealthCheckCapability,
            payload_type=McpServerHealthResult,
        )
        bridge_status = _typed_tool_payload(
            smoke_execution,
            capability=UiBridgeStatusCapability,
            payload_type=UiBridgeStatus,
        )
        bridge_catalog = _typed_tool_payload(
            smoke_execution,
            capability=UiListBridgesCapability,
            payload_type=UiBridgeCatalog,
        )
        windows_before = _typed_tool_payload(
            smoke_execution,
            capability=UiListWindowsCapability,
            payload_type=UiWindowCatalog,
        )
        journal.record(InstalledGuiSmokePhase.MCP_SESSION_READY)

        installed_version = distribution("openhcs").version
        if health.status != "ok" or not health.packaged_resources_ready:
            raise AssertionError(f"Installed MCP health is incomplete: {health}")
        if health.application_version != installed_version:
            raise AssertionError(
                "Installed GUI and MCP versions diverged: "
                f"gui={installed_version} mcp={health.application_version}"
            )
        from arraypipe.mcp.server import require_mcp_server_import_authority
        from openhcs.application.import_authority import OpenHCSRuntimeImportAuthority
        require_mcp_server_import_authority(health, OpenHCSRuntimeImportAuthority.current())
        server_source_path = Path(health.server_source_path).resolve()
        assert_not_source_checkout_import(
            package_path=server_source_path,
            forbidden_root=forbidden_root.resolve(),
        )
        if not bridge_status.reachable:
            raise AssertionError(f"Installed UI bridge is unreachable: {bridge_status}")
        if Path(bridge_status.descriptor_file_path or "").resolve() != descriptor_path:
            raise AssertionError(
                "Installed MCP selected a different UI bridge descriptor: "
                f"{bridge_status.descriptor_file_path!r}"
            )
        if (
            len(bridge_catalog.bridges) != 1
            or Path(bridge_catalog.bridges[0].descriptor_file_path or "").resolve()
            != descriptor_path
        ):
            raise AssertionError(
                "Installed MCP did not discover exactly its declared live bridge: "
                f"{bridge_catalog}"
            )

        required_window_ids = {
            MainWindowWidgetIdentity.require_value(),
            DatasetListWidgetIdentity.require_value(),
        }
        observed_window_ids = _window_ids(windows_before)
        if not required_window_ids <= observed_window_ids:
            raise AssertionError(
                "Installed MCP did not discover the required live windows: "
                f"missing={sorted(required_window_ids - observed_window_ids)}"
            )

        journal.record(InstalledGuiSmokePhase.INVOKING_UI_ACTION)
        timeout_text = f"{deadline.remaining_seconds():g}"
        action_execution = client.execute(
            (
                InvokeActionCommandSpec.command,
                DatasetListWidgetIdentity.require_value(),
                ShowDatasetCode.operation_id,
                "--request-token",
                "installed-gui-mcp-smoke",
                "--timeout-seconds",
                timeout_text,
            ),
            timeout_seconds=deadline.remaining_seconds(),
        )
        action_result = _typed_tool_payload(
            action_execution,
            capability=UiInvokeActionCapability,
            payload_type=UiActionInvokeResult,
        )
        action_status = accepted_ui_action_status(action_result)

        timeout_text = f"{deadline.remaining_seconds():g}"
        windows_execution = client.execute(
            (windows_command.command, "--timeout-seconds", timeout_text),
            timeout_seconds=deadline.remaining_seconds(),
        )
        windows_after = _typed_tool_payload(
            windows_execution,
            capability=UiListWindowsCapability,
            payload_type=UiWindowCatalog,
        )
        if len(windows_after.windows) <= len(windows_before.windows):
            raise AssertionError(
                "The declared code action did not expose its new live window: "
                f"before={len(windows_before.windows)} "
                f"after={len(windows_after.windows)}"
            )

        new_window_ids = _window_ids(windows_after) - _window_ids(windows_before)
        if not new_window_ids:
            raise AssertionError("Installed UI action exposed no new window identity.")
        journal.record(InstalledGuiSmokePhase.CAPTURING_WINDOWS)
        evidence_directory.mkdir(parents=True, exist_ok=True)
        snapshots = tuple(
            _capture_installed_gui_snapshot(
                client,
                descriptor_path=descriptor_path,
                evidence_directory=evidence_directory,
                timeout_seconds=deadline.remaining_seconds(),
                window_id=window_id,
            )
            for window_id in (
                MainWindowWidgetIdentity.require_value(),
                *sorted(new_window_ids),
            )
        )

    journal.record(InstalledGuiSmokePhase.LIVE_MCP_COMPLETE)
    return InstalledLiveMcpSmokeResult(
        action_status=action_status,
        bridge_count=len(bridge_catalog.bridges),
        bridge_port=bridge_status.connection.require_port("Installed UI bridge smoke"),
        bridge_reachable=bridge_status.reachable,
        bridge_transport=(
            bridge_status.connection.transport_endpoint(
                execution_config
            ).transport_mode.value
        ),
        execution_server_log=execution_server_log,
        function_catalog=function_catalog,
        health_status=health.status,
        mcp_server_source_path=str(server_source_path),
        mcp_server_version=health.application_version,
        snapshots=snapshots,
        window_count_after_action=len(windows_after.windows),
        window_count_before_action=len(windows_before.windows),
    )


def shutdown_isolated_execution_endpoint(ui_config: UIConfig) -> None:
    """Stop only the execution endpoint allocated for this smoke process."""

    from zmqruntime import EndpointShutdownMode
    from zmqruntime.shutdown import EndpointShutdownService
    from zmqruntime.transport import TransportEndpoint, resolve_transport_mode

    transport_config = ui_config.zmq
    endpoint = TransportEndpoint(
        host=transport_config.client_host,
        port=transport_config.default_port,
        transport_mode=resolve_transport_mode(transport_config.transport_mode),
    )
    outcome = EndpointShutdownService.for_endpoint(
        transport_config,
        endpoint,
    ).shutdown_ports(
        ports=[endpoint.port],
        mode=EndpointShutdownMode.FORCE,
    )
    if not outcome.succeeded or endpoint.port not in outcome.terminated_ports:
        raise AssertionError(outcome.failure_message)


def run_installed_gui_smoke(
    *,
    evidence_directory: Path,
    forbidden_root: Path,
    timeout_seconds: float,
) -> InstalledGuiSmokeResult:
    """Exercise installed GUI readiness, packaged MCP control, and shutdown."""

    if timeout_seconds <= 0:
        raise ValueError("GUI startup smoke timeout must be positive.")
    os.environ["OPENHCS_CPU_ONLY"] = "true"
    journal = InstalledGuiSmokeEvidenceJournal(evidence_directory)
    journal.record(InstalledGuiSmokePhase.VALIDATING_PACKAGE)

    from PySide6.QtCore import QObject, QTimer, Signal
    from zmqruntime import OperationDeadline

    import openhcs
    from openhcs.agent.ui_bridge_application import OpenHCSUiBridgeApplication
    from arraypipe.config.pipeline_config import GlobalPipelineConfig
    from openhcs.pyqt_gui.app import OpenHCSPyQtApp
    from arraypipe.qt.config import LoggingConfig, QtGuiRuntimeContext
    from openhcs.pyqt_gui.config import UIConfig
    from arraypipe.qt.services.logging_config import configure_gui_logging

    package_path = Path(openhcs.__file__).resolve()
    assert_not_source_checkout_import(
        package_path=package_path,
        forbidden_root=forbidden_root.resolve(),
    )

    journal.record(InstalledGuiSmokePhase.CONSTRUCTING_APPLICATION)
    descriptor_path = (Path.cwd() / "ui_bridge.json").resolve()
    ui_config = with_isolated_runtime_topology(
        UIConfig(
            check_for_updates_on_startup=False,
            logging=LoggingConfig(enable_console_logging=False),
        ),
        descriptor_path=descriptor_path,
    )
    os.environ[OpenHCSUiBridgeApplication.descriptor_file_variable] = str(
        descriptor_path
    )
    runtime_context = QtGuiRuntimeContext(
        ui_config=ui_config,
        pipeline_runtime=GlobalPipelineConfig(),
    )
    configure_gui_logging(ui_config.logging)
    application = OpenHCSPyQtApp(
        ["openhcs-gui-installed-smoke", "--no-gpu"],
        runtime_context=runtime_context,
    )
    journal.record(InstalledGuiSmokePhase.STARTING_APPLICATION)
    deadline = OperationDeadline.after_milliseconds(
        round(timeout_seconds * 1_000),
        operation="installed GUI and packaged MCP smoke",
    )
    observation = _StartupObservation()
    worker_thread: threading.Thread | None = None

    class McpSmokeCompletion(QObject):
        completed = Signal(object)

    completion = McpSmokeCompletion()

    def close_application() -> None:
        journal.record(InstalledGuiSmokePhase.CLOSING_APPLICATION)
        main_window = application.main_window
        if main_window is None:
            application.exit(1)
            return
        main_window.close()

    def startup_ready() -> None:
        nonlocal worker_thread
        main_window = application.main_window
        observation.record_ready(
            visible=bool(main_window is not None and main_window.isVisible())
        )
        journal.record(InstalledGuiSmokePhase.MAIN_WINDOW_READY)

        def run_live_mcp() -> None:
            try:
                result: InstalledLiveMcpSmokeResult | Exception = (
                    run_installed_live_mcp_smoke(
                        descriptor_path=descriptor_path,
                        evidence_directory=evidence_directory,
                        forbidden_root=forbidden_root,
                        function_catalog_service=application.function_catalog_service,
                        execution_services_prepared=(
                            main_window.service_adapter.execute_async_operation(
                                main_window._prepare_execution_services
                            )
                        ),
                        execution_config=ui_config.zmq,
                        deadline=deadline,
                        journal=journal,
                    )
                )
            except (
                Exception  # noqa: BLE001 - thread boundary reports failures
            ) as error:
                result = error
            completion.completed.emit(result)

        worker_thread = threading.Thread(
            target=run_live_mcp,
            name="installed-live-mcp-smoke",
        )
        worker_thread.start()

    def startup_failed(error: BaseException) -> None:
        if observation.record_failure(error):
            journal.record(
                InstalledGuiSmokePhase.FAILED,
                detail=f"{type(error).__name__}: {error}",
            )
            close_application()

    def live_mcp_completed(result: object) -> None:
        if isinstance(result, BaseException):
            accepted = observation.record_failure(result)
            if accepted:
                journal.record(
                    InstalledGuiSmokePhase.FAILED,
                    detail=f"{type(result).__name__}: {result}",
                )
        elif isinstance(result, InstalledLiveMcpSmokeResult):
            accepted = observation.record_live_mcp(result)
        else:
            error = TypeError(f"Unexpected MCP smoke result: {type(result).__name__}")
            accepted = observation.record_failure(error)
            if accepted:
                journal.record(
                    InstalledGuiSmokePhase.FAILED,
                    detail=f"{type(error).__name__}: {error}",
                )
        if accepted:
            close_application()

    def startup_timed_out() -> None:
        if observation.record_timeout(timeout_seconds=timeout_seconds):
            journal.record(InstalledGuiSmokePhase.TIMED_OUT)
            close_application()

    completion.completed.connect(live_mcp_completed)
    QTimer.singleShot(deadline.timeout_ms, startup_timed_out)
    try:
        exit_code = application.run(
            on_main_window_ready=startup_ready,
            on_startup_failure=startup_failed,
        )
        journal.record(InstalledGuiSmokePhase.APPLICATION_EXITED)
    finally:
        if worker_thread is not None:
            worker_thread.join(timeout=deadline.remaining_seconds_or_zero())
            if worker_thread.is_alive() and observation.record_timeout(
                timeout_seconds=timeout_seconds
            ):
                journal.record(InstalledGuiSmokePhase.TIMED_OUT)
        journal.record(InstalledGuiSmokePhase.STOPPING_EXECUTION_ENDPOINT)
        shutdown_isolated_execution_endpoint(ui_config)
        journal.record(InstalledGuiSmokePhase.EXECUTION_ENDPOINT_STOPPED)
    if descriptor_path.exists():
        raise AssertionError(
            f"Installed UI bridge descriptor survived shutdown: {descriptor_path}"
        )
    result = observation.result(
        execution_port=ui_config.zmq.default_port,
        execution_transport=ui_config.zmq.transport_mode.value,
        exit_code=exit_code,
        openhcs_version=distribution("openhcs").version,
        package_path=package_path,
        qt_platform=application.platformName(),
    )
    journal.record(InstalledGuiSmokePhase.COMPLETE)
    return result


def main(argv: Sequence[str] | None = None) -> int:
    faulthandler.enable()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--forbid-import-root",
        type=Path,
        required=True,
        help="Source checkout that must not own the imported openhcs package.",
    )
    parser.add_argument(
        "--evidence-directory",
        type=Path,
        required=True,
        help="Directory that receives validated native GUI screenshot evidence.",
    )
    parser.add_argument(
        "--timeout-seconds",
        type=float,
        default=INSTALLED_GUI_SMOKE_TIMING.operation_timeout_seconds,
        help="Maximum time for painted GUI readiness and live MCP operation.",
    )
    args = parser.parse_args(argv)
    original_working_directory = Path.cwd()
    evidence_directory = args.evidence_directory.resolve()
    with tempfile.TemporaryDirectory(prefix="openhcs-installed-gui-") as directory:
        working_directory = Path(directory).resolve()
        os.chdir(working_directory)
        try:
            result = run_installed_gui_smoke(
                evidence_directory=evidence_directory,
                forbidden_root=args.forbid_import_root,
                timeout_seconds=args.timeout_seconds,
            )
            payload = result.payload(working_directory=working_directory)
        finally:
            os.chdir(original_working_directory)
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
