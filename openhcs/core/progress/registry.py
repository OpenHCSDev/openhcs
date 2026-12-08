"""OpenHCS progress registry backed by generic zmqruntime registry primitives."""

from __future__ import annotations

import threading
from collections.abc import Callable
from typing import Optional

from zmqruntime.progress import (
    EventRegistryMutation,
    LatestEventRegistry,
)
from zmqruntime.subscription import SubscriptionABC

from openhcs.core.progress.types import ProgressStream, ProgressEvent


class ProgressRegistry(
    LatestEventRegistry[ProgressEvent, tuple[str, str, type[ProgressStream]]]
):
    """Per-process singleton registry for OpenHCS progress events."""

    _instance: ProgressRegistry | None = None
    _instance_lock = threading.Lock()

    def __new__(cls) -> ProgressRegistry:
        if cls._instance is None:
            with cls._instance_lock:
                if cls._instance is None:
                    cls._instance = super().__new__(cls)
                    cls._instance._initialized = False
        return cls._instance

    def __init__(self) -> None:
        if self._initialized:
            return

        self._retention_seconds = 60.0
        super().__init__(
            key_builder=self._event_key,
            is_terminal=ProgressEvent.is_complete,
            timestamp_of=lambda event: event.timestamp,
            retention_seconds=self._retention_seconds,
        )
        self._initialized = True

    @staticmethod
    def _event_key(event: ProgressEvent) -> tuple[str, str, type[ProgressStream]]:
        return (event.subject_id, event.axis_id, event.stream)


def registry() -> ProgressRegistry:
    """Get process-local progress registry (singleton)."""
    return ProgressRegistry()
