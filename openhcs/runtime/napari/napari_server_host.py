"""Nominal Napari viewer server contract consumed by Napari server subsystems."""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable
from contextlib import AbstractContextManager

import napari
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.runtime.viewer.viewer_route_component_tracker import (
    ViewerRouteComponentValueTracker,
)
from openhcs.runtime.napari.napari_layer_route_state import NapariLayerRouteStateStore
from openhcs.runtime.napari.napari_result_selection import NapariResultSelectionSurface
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariBatchProcessorStore,
    NapariComponentGroupStore,
    NapariLayerBatchDebouncePolicy,
    NapariLayerHandle,
)


class NapariViewerServerHost(ABC):
    """Nominal Napari viewer server contract shared across display, projection, and control subsystems."""

    viewer: napari.Viewer
    replace_layers: bool
    napari_window_title: str
    layer_route_state: NapariLayerRouteStateStore
    component_groups: NapariComponentGroupStore
    component_name_metadata: ViewerComponentNameMetadata
    component_values: ViewerRouteComponentValueTracker
    layer_batch_processor_debounce_policy: NapariLayerBatchDebouncePolicy
    batch_processors: NapariBatchProcessorStore

    @abstractmethod
    def require_viewer(self) -> napari.Viewer:
        """Return the active native Napari viewer or raise when unavailable."""

    @abstractmethod
    def require_2d_native_yx_viewer(self) -> napari.Viewer:
        """Return the active native 2D YX Napari viewer or raise when incompatible."""

    @abstractmethod
    def has_pending_stream_batches(self) -> bool:
        """Return whether accepted stream batches are still waiting for Qt intake."""

    @abstractmethod
    def connect_active_layer_selection_observers(
        self,
        surface: NapariResultSelectionSurface,
        *callbacks: Callable[[], None],
    ) -> None:
        """Connect active-layer selection observers when the viewer is available."""

    @abstractmethod
    def bind_result_selection_layer(self, layer: NapariLayerHandle) -> None:
        """Bind one mounted result layer into the result selection controller."""

    @abstractmethod
    def preserve_result_selection(self, route_key: str) -> AbstractContextManager[None]:
        """Preserve native result-row selection across one layer remount."""
