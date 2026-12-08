"""Typed notifications carried by execution progress events."""

from __future__ import annotations

import logging
from dataclasses import dataclass

from openhcs.core.debug.debug_execution_policies import DebugProgressContext
from openhcs.core.debug.debug_runtime import DebugSnapshot
from openhcs.core.progress.types import ProgressEvent
from openhcs.core.progress.debug_projection import DebugProgressRecord
from openhcs.core.progress.live_measurements import LiveMeasurementProgressPayload
from openhcs.core.progress.runtime_artifacts import RuntimeArtifactProgressPayload

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class DebugSnapshotAvailableNotification:
    """One debug snapshot can be read."""

    progress_event: ProgressEvent
    debug_context: DebugProgressContext
    snapshot: DebugSnapshot | None = None

    @classmethod
    def from_progress_event(
        cls,
        event: ProgressEvent,
        *,
        zmq_client,
    ) -> DebugSnapshotAvailableNotification | None:
        record = DebugProgressRecord.from_progress_event(event)
        if record is None:
            return None
        debug_context = record.context.with_snapshot_id_present()
        if debug_context is None:
            return None
        return cls(
            progress_event=event,
            debug_context=debug_context,
            snapshot=_read_debug_snapshot(debug_context, zmq_client=zmq_client),
        )

    def for_notification_record_debug_snapshot(self, scope_id, owner) -> None:
        """Handle notification presence for Session.record_debug_snapshot."""
        if self.snapshot is not None:
            retained = tuple((snapshot for snapshot in owner.debug_snapshots.get(scope_id, ()) if snapshot.snapshot_id != self.snapshot.snapshot_id))
            owner.debug_snapshots[scope_id] = (*retained, self.snapshot)


def _read_debug_snapshot(
    debug_context: DebugProgressContext,
    *,
    zmq_client,
) -> DebugSnapshot | None:
    if zmq_client is None:
        return None
    try:
        return debug_context.read_snapshot(zmq_client)
    except (OSError, TimeoutError, LookupError, RuntimeError, TypeError, ValueError) as error:
        logger.debug("Server debug snapshot readback failed: %s", error)
        return None


@dataclass(frozen=True, slots=True)
class LiveMeasurementAvailableNotification:
    """Live measurement previews carried by one progress event."""

    event: ProgressEvent
    payload: LiveMeasurementProgressPayload

    @classmethod
    def from_progress_event(
        cls,
        event: ProgressEvent,
    ) -> LiveMeasurementAvailableNotification | None:
        payload = LiveMeasurementProgressPayload.from_context(event.context)
        return None if payload is None else cls(event=event, payload=payload)


@dataclass(frozen=True, slots=True)
class RuntimeArtifactAvailableNotification:
    """Runtime artifact addresses carried by one progress event."""

    event: ProgressEvent
    payload: RuntimeArtifactProgressPayload

    @classmethod
    def from_progress_event(
        cls,
        event: ProgressEvent,
    ) -> RuntimeArtifactAvailableNotification | None:
        payload = RuntimeArtifactProgressPayload.from_context(event.context)
        return None if payload is None else cls(event=event, payload=payload)
