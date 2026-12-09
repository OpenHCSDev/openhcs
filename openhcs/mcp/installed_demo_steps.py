from __future__ import annotations

import sys
import time
from collections.abc import Sequence
from pathlib import Path
from typing import TypeVar

from zmqruntime.messages import ControlMessageType

from openhcs.agent.capability_declarations import (
    AgentCapabilityDeclaration,
    agent_capabilities,
)
from openhcs.agent.dto.plate import PlateFileQueryResult
from openhcs.agent.dto.plate_synthetic_dto import SyntheticPlateGenerationResult
from openhcs.agent.dto.session import DatasetListState, DatasetRowState
from openhcs.agent.dto.viewer_validation_dto import ViewerWindowValidationSummaryResult
from openhcs.core.config.streaming_config_declarations import ViewerType
from openhcs.core.execution.execution_state import ExecutionCompleted
from openhcs.domains.microscopy.axes import Microscopy
from openhcs.mcp.dev_client_commands.pipeline_draft_commands import ExecuteSourceCommandSpec
from openhcs.mcp.dev_client_commands.plate import GenerateSyntheticPlateCommandSpec
from openhcs.mcp.dev_client_commands.plate_file_commands import QueryPlateFilesCommandSpec
from openhcs.mcp.dev_client_commands.viewer_inspection import ValidateViewerCommandSpec
from openhcs.mcp.dev_client_models import McpDevToolBatchResponse
from openhcs.mcp.dev_client_runner import McpDevClient, McpDevCommandExecution
from openhcs.runtime.viewer.viewer_control_protocol import (
    ViewerControlMessageRequest,
    ViewerRuntimeEndpoint,
)



class InstalledDemoFailure(RuntimeError):
    """A portable installed-demo acceptance condition was not met."""


_EXECUTION_MAXIMUM_DURATION_SECONDS = 900.0


def _report_phase(message: str) -> None:
    """Emit one live acceptance phase without contaminating JSON stdout."""

    print(f"Installed demo phase: {message}", file=sys.stderr, flush=True)


PayloadT = TypeVar("PayloadT")


def _command_payload(
    execution: McpDevCommandExecution,
    *,
    capability: type[AgentCapabilityDeclaration],
    payload_type: type[PayloadT],
) -> PayloadT:
    """Decode one command's declared result for ``capability``."""
    if execution.returncode != 0:
        raise InstalledDemoFailure(
            f"MCP command {execution.argv!r} failed: "
            f"payload={execution.payload!r}; "
            f"server_stderr={execution.server_stderr_tail!r}"
        )
    decoded = McpDevToolBatchResponse.for_rendering(execution.payload)
    payload = decoded.payload_for(capability)
    if not isinstance(payload, payload_type):
        raise InstalledDemoFailure(
            f"MCP command {execution.argv!r} returned no {payload_type.__name__} "
            f"for {capability.name}: payload={execution.payload!r}"
        )
    errors = decoded.diagnostic_errors()
    if errors:
        raise InstalledDemoFailure(
            f"MCP tool {capability.name} returned errors: {errors}"
        )
    return payload


def _run_mcp(
    client: McpDevClient,
    argv: Sequence[str],
    *,
    capability: type[AgentCapabilityDeclaration],
    payload_type: type[PayloadT],
    timeout_seconds: float | None,
) -> PayloadT:
    return _command_payload(
        client.execute(argv, timeout_seconds=timeout_seconds),
        capability=capability,
        payload_type=payload_type,
    )


def _generate_plate(
    client: McpDevClient, plate_path: Path
) -> SyntheticPlateGenerationResult:
    return _run_mcp(
        client,
        (
            GenerateSyntheticPlateCommandSpec.command,
            str(plate_path),
            "--grid-rows",
            "1",
            "--grid-cols",
            "1",
            "--tile-width",
            "192",
            "--tile-height",
            "192",
            "--overlap-percent",
            "10",
            "--stage-error-px",
            "1",
            "--wavelengths",
            "2",
            "--z-stack-levels",
            "1",
            "--num-cells",
            "12",
            "--shared-cell-fraction",
            "0.95",
            "--partition-value",
            "A01",
            "--format",
            "ImageXpress",
            "--random-seed",
            "1",
            "--sample-file-limit",
            "10",
            "--json",
        ),
        capability=agent_capabilities.generate_synthetic_plate,
        payload_type=SyntheticPlateGenerationResult,
        timeout_seconds=30.0,
    )


def _query_plate(client: McpDevClient, plate_path: Path) -> PlateFileQueryResult:
    return _run_mcp(
        client,
        (
            QueryPlateFilesCommandSpec.command,
            str(plate_path),
            "--kind",
            "image",
            "--filter",
            f"{Microscopy.Well.name}=A01",
            "--limit",
            "10",
            "--json",
        ),
        capability=agent_capabilities.query_plate_files,
        payload_type=PlateFileQueryResult,
        timeout_seconds=20.0,
    )


def _execute_pipeline(
    client: McpDevClient,
    *,
    plate_path: Path,
    source_path: Path,
    runtime_port: int,
) -> DatasetRowState:
    """Run the pipeline through the headless session; return the dataset's row."""

    datasets = _run_mcp(
        client,
        (
            ExecuteSourceCommandSpec.command,
            str(plate_path),
            "--source-file",
            str(source_path),
            "--host",
            "127.0.0.1",
            "--port",
            str(runtime_port),
            "--transport-mode",
            "tcp",
            "--persistent",
            "--wait",
            "--stage-timeout-ms",
            str(int(_EXECUTION_MAXIMUM_DURATION_SECONDS * 1000)),
            "--json",
        ),
        capability=agent_capabilities.session_datasets,
        payload_type=DatasetListState,
        timeout_seconds=None,
    )
    (row,) = (row for row in datasets.rows if row.root == str(plate_path))
    if row.terminal_status != ExecutionCompleted.name:
        raise InstalledDemoFailure(
            f"Portable neurite execution ended with {row.terminal_status}: "
            f"{row.finished_execution_error}; row={row}"
        )
    return row


_VIEWER_SETTLE_DEADLINE_SECONDS = 60.0


_VIEWER_SETTLE_POLL_SECONDS = 1.0


def _viewer_is_settled(validation: ViewerWindowValidationSummaryResult) -> bool:
    """Return whether one observed viewer state shows settled mounted layers."""

    return (
        validation.observed
        and validation.valid
        and validation.pending_update_count == 0
    )


def _validate_viewer(
    client: McpDevClient, viewer_port: int
) -> ViewerWindowValidationSummaryResult:
    """Validate the viewer after its debounced layer updates settle.

    Layer mounts are debounced inside the viewer process and can legitimately
    still be pending when pipeline execution completes, so poll until the
    viewer settles or the deadline expires instead of racing the debounce.
    """

    deadline = time.monotonic() + _VIEWER_SETTLE_DEADLINE_SECONDS
    last_failure: InstalledDemoFailure | None = None
    while True:
        try:
            payload = _run_mcp(
                client,
                (
                    ValidateViewerCommandSpec.command,
                    str(viewer_port),
                    "--host",
                    "127.0.0.1",
                    "--transport-mode",
                    "tcp",
                    "--timeout-ms",
                    "5000",
                    "--require-nonzero-payloads",
                    "--include-state",
                    "--json",
                ),
                capability=agent_capabilities.validate_viewer_window_state,
                payload_type=ViewerWindowValidationSummaryResult,
                timeout_seconds=30.0,
            )
        except InstalledDemoFailure as exc:
            # A viewer whose control socket is still starting also surfaces as
            # a failed MCP command; retry until the deadline before failing.
            last_failure = exc
            if time.monotonic() >= deadline:
                raise
            time.sleep(_VIEWER_SETTLE_POLL_SECONDS)
            continue
        if _viewer_is_settled(payload):
            break
        if time.monotonic() >= deadline:
            raise InstalledDemoFailure(
                f"Installed Napari viewer validation did not pass: {payload}"
            )
        time.sleep(_VIEWER_SETTLE_POLL_SECONDS)
    if not payload.passes_live_viewer_validation(ViewerType.NAPARI):
        raise InstalledDemoFailure(
            f"Installed Napari viewer validation did not pass: {payload}"
        )
    return payload


def _shutdown_owned_viewer(endpoint: ViewerRuntimeEndpoint) -> None:
    if not endpoint.in_use():
        return
    try:
        response = ViewerControlMessageRequest(
            endpoint=endpoint,
            message_type=ControlMessageType.FORCE_SHUTDOWN.value,
            timeout=3.0,
        ).send()
        response.require_succeeded(
            f"Owned Napari viewer rejected shutdown: {response.payload}",
            error=InstalledDemoFailure,
        )
    except Exception as error:
        # A headless viewer busy in a slow render can miss the shutdown ack;
        # the endpoint release below is the authoritative liveness proof.
        _report_phase(
            f"owned viewer shutdown ack not received ({type(error).__name__}); "
            "waiting for endpoint release"
        )
    if not endpoint.wait_until_released(timeout=15.0):
        raise InstalledDemoFailure("Owned Napari viewer did not release its endpoint.")


def _assert_installed_import_outside(package_path: Path, forbidden_root: Path) -> None:
    if package_path.is_relative_to(forbidden_root.resolve() / "openhcs"):
        raise InstalledDemoFailure(
            f"Portable demo imported the source checkout instead of the installed wheel: {package_path}"
        )
