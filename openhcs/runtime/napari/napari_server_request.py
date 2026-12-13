from __future__ import annotations

from dataclasses import dataclass, field

from arraypipe.config.streaming_config_factory import ViewerProcessLaunchConfig
from zmqruntime.config import TransportMode


@dataclass(frozen=True, slots=True, kw_only=True)
class ViewerServerLaunchRequest:
    """Shared launch request fields for viewer server processes."""

    port: int
    log_file_path: str | None = None
    transport_mode: TransportMode = TransportMode.IPC
    process_launch: ViewerProcessLaunchConfig = field(
        default_factory=ViewerProcessLaunchConfig
    )


@dataclass(frozen=True, slots=True)
class NapariViewerServerRequest(ViewerServerLaunchRequest):
    """Nominal launch request consumed by the Napari viewer server."""

    viewer_title: str
    replace_layers: bool = False
