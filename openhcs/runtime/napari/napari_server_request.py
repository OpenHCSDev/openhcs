from __future__ import annotations

from dataclasses import dataclass

from arraypipe.runtime.viewer.viewer_launch import ViewerServerLaunchRequest


@dataclass(frozen=True, slots=True)
class NapariViewerServerRequest(ViewerServerLaunchRequest):
    """Nominal launch request consumed by the Napari viewer server."""

    viewer_title: str
    replace_layers: bool = False
