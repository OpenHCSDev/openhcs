"""
Napari-based real-time visualization module.

This module provides the NapariStreamVisualizer class for real-time
visualization of tensors during pipeline execution.
"""
from __future__ import annotations

from arraypipe.axes.viewer_batch_payloads import (
    ViewerComponentAxisSemantics,
    ViewerComponentAxisSemanticsFactory,
)
from arraypipe.axes.viewer_component_coordinates import ComponentMap
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from arraypipe.runtime.viewer.viewer_control_actions import (
    MessageTypeRegistryMixin,
    ViewerServerPort,
)
from arraypipe.runtime.viewer.viewer_control_protocol import ApplicationViewerServerABC
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchMessageType,
    ViewerBatchWireField,
)

from openhcs.application.zmq_config import OPENHCS_ZMQ_CONFIG

import json
import logging
import queue
import threading
from abc import abstractmethod
from collections.abc import Callable, Mapping
from contextlib import AbstractContextManager
from dataclasses import dataclass
from functools import partial

import numpy as np
import zmq
from metaclass_registry import AutoRegisterMeta
from polystore.streaming.identity import (
    FixedStreamProducerIdentityKind,
    StreamProducerIdentity,
)
from qtpy.QtCore import QTimer
from zmqruntime.config import TransportMode
from zmqruntime.transport import remove_ipc_socket
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.napari_roi_manager import QRoiManager
from openhcs.runtime.napari.napari_control_action_base import (
    NapariAcceptedControlRequest,
    NapariControlAction,
)
from openhcs.runtime.napari.napari_display_coordinator import (
    NapariComponentAwareDisplayCoordinator,
)
from openhcs.runtime.napari.napari_display_pipeline import (
    NapariLayerDisplayPipeline,
)
from openhcs.runtime.napari.napari_layer_route_state import (
    NapariLayerRouteStateStore,
    NapariPendingLayerUpdate,
)
from openhcs.runtime.napari.napari_result_selection import NapariResultSelectionSurface
from openhcs.runtime.napari.napari_server_request import NapariViewerServerRequest
from openhcs.runtime.napari.napari_shape_payloads import PayloadMap
from openhcs.runtime.napari.napari_stream_payloads import (
    load_napari_payload_data,
    NapariImagePayload,
)
import pickle
from abc import ABC
from typing import ClassVar
from arraypipe.runtime.viewer.viewer_protocol import ViewerControlResponseField
from zmqruntime.messages import ControlMessageType
from openhcs.runtime.napari.napari_viewer_models import (
    _ACK_ERROR,
    _ACK_SUCCESS,
    DEFAULT_DIRECT_IMAGE_PATH,
    NapariBatchPayload,
    NapariLayerDisplayWork,
    NapariStreamMessageReply,
    NapariWireValue,
    napari_array_summary,
)
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings
from arraypipe.runtime.viewer.viewer_route_component_tracker import ViewerRouteComponentValueTracker
from openhcs.runtime.viewer.viewer_families import NapariViewer
from openhcs.runtime.napari.napari_streaming_handlers import (
    DEFAULT_LAYER_BATCH_DEBOUNCE_DELAY_MS,
    LayerData,
    NapariComponentGroupStore,
    NapariNativeWindowPresentation,
    NapariStreamLayerItem,
)
from polystore.streaming.receivers.napari import NapariBatchProcessor
from openhcs.application import OpenHCS

import weakref
from concurrent.futures import Future
from contextlib import contextmanager
from typing import Sequence, cast
from arraypipe.runtime.viewer.viewer_protocol import ViewerNavigationControlOptions
from qtpy.QtCore import Qt
from openhcs.runtime.napari.napari_navigation_actions import NapariNavigationControlAction
from openhcs.runtime.napari.napari_result_selection import (
    _DEFAULT_RESULT_SELECTION_HIGHLIGHT_COLOR,
    _DEFAULT_RESULT_SELECTION_HIGHLIGHT_THICKNESS,
    _NAPARI_STOCK_HIGHLIGHT_COLOR,
    NapariResultElementSelections,
    NapariResultElementSelectionState,
    NapariResultSelectionGroupBinding,
    NapariResultSelectionGroupIndex,
    declared_result_selection_group_binding,
    layer_feature_values,
    result_selection_group_index,
)

logger = logging.getLogger(__name__)

class NapariResultSelectionController:
    """Turn native result selection into an unambiguous visible viewer state."""

    def __init__(self, server: object) -> None:
        self.server = server
        self._callbacks: weakref.WeakKeyDictionary[
            object,
            Callable[[object], None],
        ] = weakref.WeakKeyDictionary()
        self._observed_indices: weakref.WeakKeyDictionary[
            object,
            tuple[int, ...],
        ] = weakref.WeakKeyDictionary()
        self._group_indices: weakref.WeakKeyDictionary[
            object,
            NapariResultSelectionGroupIndex,
        ] = weakref.WeakKeyDictionary()
        self._selection_observers: list[Callable[[], None]] = []
        self._pending_generation = 0
        self._refreshing_highlights = False
        self._synchronizing_group_selection = False
        self.ensure_default_highlight_thickness()
        self.ensure_default_highlight_color()

    def for_layer(self, layer: object) -> NapariResultLayerSelection:
        """Bind this controller to one native Napari result layer."""
        return NapariResultLayerSelection(
            selection_controller=self,
            result_layer=layer,
        )

    @contextmanager
    def preserve_selection(
        self,
        route_key: str,
    ):
        """Retain source members across remounts without replaying navigation.

        Selection is translated through native features derived by the original
        source payload builder. There is no persistent row roster, coordinate
        matching, or assumption that an old table index still names that member.
        """
        route_handle = self.server.layer_route_state.route(route_key)
        layer = route_handle.layer()
        layer_selection = self.for_layer(layer)
        state = NapariResultElementSelections(layer).state()
        identities = layer_selection.element_identities(state)
        selected = frozenset(identities[index] for index in state.selected_data_indices)
        binding = self._group_indices.get(layer)
        bound = layer_selection.is_bound()
        synchronizing = self._synchronizing_group_selection
        self._synchronizing_group_selection = True
        self._pending_generation += 1
        try:
            yield
            target = route_handle.layer()
            target_selection = self.for_layer(target)
            target_selections = NapariResultElementSelections(target)
            target_state = target_selections.state()
            target_identities = target_selection.element_identities(target_state)
            indices = tuple(
                index for index, identity in enumerate(target_identities)
                if identity in selected
            )
            displayed = target_selection.displayed_result_indices(indices)
            if displayed != indices:
                raise ValueError(
                    "Rematerialized selected source members have no displayed geometry "
                    "on the current slice."
                )
            if bound:
                if layer is not target:
                    layer.events.highlight.disconnect(
                        self._callbacks.pop(layer)
                    )
                    self._observed_indices.pop(layer, None)
                    self._group_indices.pop(layer, None)
                target_selection.bind(
                    binding.binding if binding is not None else None
                )
            observed = target_selections.select_indices(displayed)
            if bound:
                self._observed_indices[target] = observed.selected_data_indices
        finally:
            self._synchronizing_group_selection = synchronizing
        self._notify_selection_observers()

    @staticmethod
    def _highlight_settings():
        """Return Napari's native, Preferences-backed highlight authority."""

        from napari.settings import get_settings

        return get_settings().appearance.highlight

    def ensure_default_highlight_thickness(self) -> int:
        """Replace Napari's nearly invisible stock width while preserving choices."""

        settings = self._highlight_settings()
        if settings.highlight_thickness == 1:
            settings.highlight_thickness = _DEFAULT_RESULT_SELECTION_HIGHLIGHT_THICKNESS
        return int(settings.highlight_thickness)

    def ensure_default_highlight_color(self) -> tuple[float, float, float, float]:
        """Replace Napari's stock cyan when it would blend into result layers."""

        settings = self._highlight_settings()
        color = tuple(float(component) for component in settings.highlight_color)
        if color == _NAPARI_STOCK_HIGHLIGHT_COLOR:
            settings.highlight_color = list(_DEFAULT_RESULT_SELECTION_HIGHLIGHT_COLOR)
            color = _DEFAULT_RESULT_SELECTION_HIGHLIGHT_COLOR
        return cast(tuple[float, float, float, float], color)

    def set_highlight_thickness(self, thickness: int) -> None:
        """Set the native selected-outline width and redraw current selections."""

        if isinstance(thickness, bool) or not isinstance(thickness, int):
            raise TypeError("Napari result highlight thickness must be an integer.")
        if thickness < 1 or thickness > 10:
            raise ValueError(
                "Napari result highlight thickness must be between 1 and 10."
            )
        settings = self._highlight_settings()
        settings.highlight_thickness = thickness
        self.refresh_highlights()

    def set_highlight_color(self, color: Sequence[float]) -> None:
        """Set the native selected-outline color and redraw current selections."""

        rgba = self._normalize_rgba(color, context="result highlight")
        settings = self._highlight_settings()
        settings.highlight_color = list(rgba)
        self.refresh_highlights()

    @staticmethod
    def _normalize_rgba(
        color: Sequence[float] | np.ndarray,
        *,
        context: str,
    ) -> tuple[float, float, float, float]:
        if isinstance(color, (str, bytes)) or len(color) != 4:
            raise ValueError(f"Napari {context} color must contain RGBA values.")
        rgba = tuple(float(component) for component in color)
        if any(
            not np.isfinite(component) or component < 0 or component > 1
            for component in rgba
        ):
            raise ValueError(
                f"Napari {context} RGBA values must be finite and between 0 and 1."
            )
        return cast(tuple[float, float, float, float], rgba)

    def connect_selection_observer(self, callback: Callable[[], None]) -> None:
        """Observe native group selection or result color changes."""

        self._selection_observers.append(callback)

    def disconnect_selection_observer(self, callback: Callable[[], None]) -> None:
        """Release the exact observer registered by a native mount."""

        self._selection_observers.remove(callback)

    def _notify_selection_observers(self) -> None:
        for callback in tuple(self._selection_observers):
            callback()

    def refresh_highlights(self) -> None:
        """Redraw selected native layers without scheduling navigation again."""

        self._refreshing_highlights = True
        try:
            for layer in tuple(self._callbacks):
                state = NapariResultElementSelections(
                    layer
                ).state()
                if state.selected_data_indices:
                    layer.events.highlight()
        finally:
            self._refreshing_highlights = False

    def _apply_selection(
        self,
        layer_reference: weakref.ReferenceType[object],
        data_index: int,
        generation: int,
    ) -> None:
        self.server.display_pipeline.native_frame_completion(
            include_hidden=True,
        ).add_done_callback(partial(
            self._apply_selection_on_native_frame, layer_reference, data_index, generation,
        ))

    def _apply_selection_on_native_frame(
        self, layer_reference, data_index, generation, frame: Future[None],
    ) -> None:
        try:
            frame.result()
            with self.server.display_pipeline.native_frame_mutation():
                self._apply_resident_selection(layer_reference, data_index, generation)
        except Exception:
            logger.exception("Failed to apply selected Napari result on its native frame")

    def _apply_resident_selection(
        self, layer_reference, data_index, generation,
    ) -> None:
        if generation != self._pending_generation:
            return
        layer = layer_reference()
        if layer is None or layer not in self.server.viewer.layers:
            return
        native_layer = layer
        state = NapariResultElementSelections(native_layer).state()
        if data_index not in state.selected_data_indices:
            return

        result_layer = layer
        result_layer.visible = True
        layer_selection = self.server.viewer.layers.selection
        if layer not in layer_selection or len(layer_selection) <= 1:
            # Napari defines ``active`` as "select only". Preserve an existing
            # multi-layer selection so its combined native Features Table does
            # not collapse after every row click.
            layer_selection.active = layer

        route_key = self.server.layer_route_state.route_for_layer(native_layer)
        if route_key is None:
            logger.warning(
                "Selected Napari result layer is mounted without an OpenHCS route."
            )
            return
        try:
            navigation = NapariNavigationControlAction()
            axis_indices = navigation.result_element_axis_indices(
                self.server,
                native_layer,
                route_key,
                data_index,
            )
            self._refreshing_highlights = True
            try:
                if axis_indices:
                    viewer_step = navigation.axis_step(
                        self.server,
                        native_layer,
                        ViewerNavigationControlOptions.from_overrides(
                            route_key=route_key,
                            axis_indices=axis_indices,
                            data_index=data_index,
                        ),
                    )
                    self.server.viewer.dims.current_step = viewer_step
                # Slice first, then derive the visible members of each linked
                # subject. Never expand an off-slice singleton before navigation.
                self.for_layer(native_layer)._synchronize_linked_group(data_index)
            finally:
                self._refreshing_highlights = False
        except Exception:
            logger.exception(
                "Failed to navigate to selected Napari result element %d on %s",
                data_index,
                route_key,
            )

@dataclass(frozen=True, slots=True)
class NapariResultLayerSelection:
    """Selection controller bound to one native Napari result layer."""

    selection_controller: NapariResultSelectionController
    result_layer: object

    def is_bound(self) -> bool:
        """Return whether this native layer owns OpenHCS result selection."""
        return self.result_layer in self.selection_controller._callbacks

    def element_identities(
        self,
        state: NapariResultElementSelectionState,
    ) -> tuple[object, ...]:
        if state.feature_row_count == 0:
            return ()
        identities = layer_feature_values(
            self.result_layer,
            NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE,
        )
        if identities is None or len(identities) != state.feature_row_count:
            raise ValueError("Selectable stream rows require source element identities.")
        if len(set(identities)) != len(identities):
            raise ValueError("Selectable stream source element identities must be unique.")
        return identities

    def select(self, data_index: int) -> NapariResultElementSelectionState:
        """Select exactly the bound object members and verify native readback."""
        NapariResultElementSelections(self.result_layer).require_data_index(data_index)
        linked = self._synchronize_linked_group(data_index)
        for candidate, member_indices in linked:
            observed = NapariResultElementSelections(candidate).state()
            if observed.selected_data_indices != member_indices:
                raise RuntimeError(
                    "Napari did not retain the linked result selection."
                )
        return NapariResultElementSelections(self.result_layer).state()

    def layer_color(self) -> tuple[float, float, float, float]:
        """Return the first native edge color for this bound result layer."""
        if not self.is_bound():
            raise ValueError("Target layer is not a bound OpenHCS result layer.")
        colors = np.asarray(
            self.result_layer.edge_color,
            dtype=float,
        )
        if colors.ndim == 1:
            color = colors
        elif colors.ndim == 2 and len(colors):
            color = colors[0]
        else:
            raise ValueError("Bound OpenHCS result layer has no native edge color.")
        return self.selection_controller._normalize_rgba(color, context="result layer")

    def set_layer_color(self, color: Sequence[float]) -> None:
        """Apply one native edge color to every ROI in this bound result layer."""
        if not self.is_bound():
            raise ValueError("Target layer is not a bound OpenHCS result layer.")
        rgba = self.selection_controller._normalize_rgba(color, context="result layer")
        self.result_layer.edge_color = list(rgba)
        self.selection_controller._notify_selection_observers()

    def require_selected_state(self) -> NapariResultElementSelectionState:
        state = NapariResultElementSelections(self.result_layer).state()
        if not state.selected_data_indices:
            raise ValueError("Bound OpenHCS result layer has no selected ROI group.")
        return state

    def group_color(self) -> tuple[float, float, float, float]:
        """Return the native edge color for the selected object-owned ROI group."""
        state = self.require_selected_state()
        colors = np.asarray(
            self.result_layer.edge_color,
            dtype=float,
        )
        if colors.ndim == 1:
            color = colors
        elif colors.ndim == 2 and len(colors):
            color = colors[state.selected_data_indices[0]]
        else:
            raise ValueError("Bound OpenHCS result layer has no native edge color.")
        return self.selection_controller._normalize_rgba(color, context="result group")

    def set_group_color(self, color: Sequence[float]) -> None:
        """Recolor every native ROI member of the selected object subject."""
        state = self.require_selected_state()
        rgba = self.selection_controller._normalize_rgba(color, context="result group")
        linked = self._linked_group_members(state.selected_data_indices[0])
        for candidate, member_indices in linked:
            candidate_state = NapariResultElementSelections(candidate).state()
            result_layer = candidate
            colors = np.asarray(result_layer.edge_color, dtype=float)
            if colors.ndim == 1:
                colors = np.broadcast_to(
                    colors,
                    (candidate_state.feature_row_count, 4),
                ).copy()
            elif colors.ndim == 2 and len(colors) == candidate_state.feature_row_count:
                colors = colors.copy()
            else:
                raise ValueError(
                    "Bound OpenHCS result layer edge colors do not align with features."
                )
            colors[np.asarray(member_indices, dtype=int)] = rgba
            result_layer.edge_color = colors
        self.selection_controller._notify_selection_observers()

    def bind(
        self,
        group_binding: NapariResultSelectionGroupBinding | None = None,
    ) -> None:
        """Refresh derived group lookup and bind native selection exactly once."""
        controller = self.selection_controller
        layer = self.result_layer
        result_layer = layer
        NapariResultElementSelections(layer).state()
        resolved_group_binding = (
            group_binding
            if group_binding is not None
            else declared_result_selection_group_binding(layer)
        )
        if resolved_group_binding is None:
            controller._group_indices.pop(layer, None)
        else:
            controller._group_indices[layer] = result_selection_group_index(
                layer,
                resolved_group_binding,
            )
        if layer in controller._callbacks:
            return
        layer_reference = weakref.ref(layer)

        def on_highlight(_event: object = None) -> None:
            bound_layer = layer_reference()
            if bound_layer is None or controller._refreshing_highlights:
                return
            controller.for_layer(bound_layer)._queue_selection()

        result_layer.events.highlight.connect(on_highlight)
        controller._callbacks[layer] = on_highlight
        controller._observed_indices[layer] = NapariResultElementSelections(
            layer
        ).state().selected_data_indices

    def _queue_selection(self) -> None:
        controller = self.selection_controller
        layer = self.result_layer
        if controller._synchronizing_group_selection:
            return
        state = NapariResultElementSelections(layer).state()
        previous_indices = controller._observed_indices.get(layer, ())
        controller._observed_indices[layer] = state.selected_data_indices
        if state.selected_data_indices == previous_indices:
            # Shapes highlight events also report redraws, layer activation,
            # and other presentation changes. Replaying an unchanged result
            # selection here steals focus and can make another layer impossible
            # to select.
            return
        controller._pending_generation += 1
        generation = controller._pending_generation
        if not state.selected_data_indices:
            controller._notify_selection_observers()
            return
        newly_selected = tuple(
            index
            for index in state.selected_data_indices
            if index not in previous_indices
        )
        data_index = (
            newly_selected[-1] if newly_selected else state.selected_data_indices[-1]
        )
        layer_reference = weakref.ref(layer)
        QTimer.singleShot(
            0,
            lambda: controller._apply_selection(
                layer_reference,
                data_index,
                generation,
            ),
        )

    def _linked_group_members(
        self,
        data_index: int,
    ) -> tuple[tuple[object, tuple[int, ...]], ...]:
        controller = self.selection_controller
        layer = self.result_layer
        source_index = controller._group_indices.get(layer)
        if source_index is None:
            return ((layer, (data_index,)),)
        subject_token, subject_id, source_member_indices = source_index.state(
            data_index
        )
        linked: list[tuple[object, tuple[int, ...]]] = []
        for candidate, candidate_index in tuple(controller._group_indices.items()):
            if candidate_index.binding.subject_token != subject_token:
                continue
            member_indices = candidate_index.members_for(subject_id)
            if member_indices:
                linked.append((candidate, member_indices))
        return tuple(linked) or ((layer, source_member_indices),)

    def displayed_result_indices(self, data_indices):
        # Napari deliberately skips data_displayed refresh for invisible
        # layers. Retaining their source selection still requires native slice
        # geometry, without changing visibility or inventing displayed rows.
        layer = self.result_layer
        if not layer.visible:
            layer._slice_dims(self.selection_controller.server.require_viewer().dims)
            layer._refresh_sync(data_displayed=True, force=True)
        return NapariResultElementSelections(layer).displayed_indices(data_indices)

    def _synchronize_linked_group(
        self,
        data_index: int,
    ) -> tuple[tuple[object, tuple[int, ...]], ...]:
        controller = self.selection_controller
        layer = self.result_layer
        linked = tuple(
            (
                candidate,
                controller.for_layer(candidate).displayed_result_indices(member_indices),
            )
            for candidate, member_indices in self._linked_group_members(data_index)
        )
        if not any(
            candidate is layer and data_index in indices
            for candidate, indices in linked
        ):
            raise ValueError(
                f"Viewer data_index {data_index} has no displayed geometry on the current slice."
            )
        controller._synchronizing_group_selection = True
        try:
            for candidate, member_indices in linked:
                observed = NapariResultElementSelections(candidate).select_indices(
                    member_indices,
                )
                controller._observed_indices[candidate] = observed.selected_data_indices
        finally:
            controller._synchronizing_group_selection = False
        controller._notify_selection_observers()
        return linked

def _install_result_selection_toolbar(
    surface: NapariResultSelectionSurface,
    controller: NapariResultSelectionController,
):
    """Expose native selection thickness beside the result-table workflow."""

    from qtpy.QtGui import QColor
    from qtpy.QtWidgets import QColorDialog, QLabel, QPushButton, QSpinBox, QToolBar

    qt_window = surface.dock.window()
    toolbar = QToolBar("OpenHCS ROI selection", qt_window)
    surface.subscriptions.callback(toolbar.deleteLater)
    surface.subscriptions.callback(toolbar.hide)
    toolbar.setObjectName("openhcs_roi_selection_toolbar")
    label = QLabel("Selected ROI outline:", toolbar)
    thickness = QSpinBox(toolbar)
    thickness.setObjectName("openhcs_roi_highlight_thickness")
    thickness.setRange(1, 10)
    thickness.setSuffix(" px")
    thickness.setToolTip(
        "Width of Napari's native selected-ROI outline. Color remains available "
        "under Napari Preferences > Appearance > Highlight."
    )
    thickness.setValue(controller.ensure_default_highlight_thickness())
    thickness.valueChanged.connect(controller.set_highlight_thickness)
    highlight_settings = controller._highlight_settings()
    color_button = QPushButton("Selection color", toolbar)
    color_button.setObjectName("openhcs_roi_highlight_color")
    layer_color_button = QPushButton("ROI layer color", toolbar)
    layer_color_button.setObjectName("openhcs_roi_layer_color")
    group_color_button = QPushButton("ROI group color", toolbar)
    group_color_button.setObjectName("openhcs_roi_group_color")

    def sync_from_preferences(_event: object = None) -> None:
        thickness.setValue(int(highlight_settings.highlight_thickness))

    def apply_color_swatch(
        button: QPushButton,
        rgba: Sequence[float],
        tooltip: str,
    ) -> QColor:
        color = QColor.fromRgbF(*(float(value) for value in rgba))
        foreground = "#000000" if color.lightnessF() > 0.55 else "#ffffff"
        button.setStyleSheet(
            "QPushButton { "
            f"background-color: {color.name()}; color: {foreground}; "
            "padding-left: 8px; padding-right: 8px; }"
        )
        button.setToolTip(tooltip)
        return color

    def pick_rgba(
        initial_rgba: Sequence[float],
        title: str,
    ) -> tuple[float, float, float, float] | None:
        initial = QColor.fromRgbF(*(float(value) for value in initial_rgba))
        chosen = QColorDialog.getColor(initial, qt_window, title)
        if not chosen.isValid():
            return None
        return (chosen.redF(), chosen.greenF(), chosen.blueF(), 1.0)

    def sync_color_from_preferences(_event: object = None) -> None:
        rgba = tuple(float(value) for value in highlight_settings.highlight_color)
        color = QColor.fromRgbF(*rgba)
        apply_color_swatch(
            color_button,
            rgba,
            f"Selected ROI outline color ({color.name()}). Also synchronized "
            "with Napari Preferences > Appearance > Highlight.",
        )

    def active_result_layer() -> NapariResultLayerSelection | None:
        viewer = controller.server.viewer
        if viewer is None:
            return None
        layer = viewer.layers.selection.active
        if layer is None:
            return None
        layer_selection = controller.for_layer(layer)
        if not layer_selection.is_bound():
            return None
        return layer_selection

    def sync_layer_color(_event: object = None) -> None:
        layer_selection = active_result_layer()
        layer_color_button.setEnabled(layer_selection is not None)
        if layer_selection is None:
            layer_color_button.setStyleSheet("")
            layer_color_button.setToolTip(
                "Select one OpenHCS ROI layer to recolor every ROI in that layer."
            )
            return
        apply_color_swatch(
            layer_color_button,
            layer_selection.layer_color(),
            "Apply one edge color to every ROI in the active OpenHCS result layer.",
        )

    def sync_group_color(_event: object = None) -> None:
        layer_selection = active_result_layer()
        state = NapariResultElementSelections(
            None if layer_selection is None else layer_selection.result_layer
        ).state()
        has_group = layer_selection is not None and bool(state.selected_data_indices)
        group_color_button.setEnabled(has_group)
        if layer_selection is None or not has_group:
            group_color_button.setStyleSheet("")
            group_color_button.setToolTip(
                "Select one ROI to recolor every ROI member of its declared object group."
            )
            return
        apply_color_swatch(
            group_color_button,
            layer_selection.group_color(),
            "Recolor the selected object group while preserving other ROI groups.",
        )

    def choose_color() -> None:
        chosen = pick_rgba(
            highlight_settings.highlight_color,
            "Selected ROI outline color",
        )
        if chosen is not None:
            controller.set_highlight_color(chosen)

    def choose_layer_color() -> None:
        layer_selection = active_result_layer()
        if layer_selection is None:
            sync_layer_color()
            return
        chosen = pick_rgba(
            layer_selection.layer_color(),
            "ROI layer color",
        )
        if chosen is not None:
            layer_selection.set_layer_color(chosen)
            sync_layer_color()

    def choose_group_color() -> None:
        layer_selection = active_result_layer()
        if (
            layer_selection is None
            or not NapariResultElementSelections(
                layer_selection.result_layer
            ).state().selected_data_indices
        ):
            sync_group_color()
            return
        chosen = pick_rgba(
            layer_selection.group_color(),
            "ROI group color",
        )
        if chosen is not None:
            layer_selection.set_group_color(chosen)
            sync_group_color()

    surface.connect_event(highlight_settings.events.highlight_thickness, sync_from_preferences)
    surface.connect_event(highlight_settings.events.highlight_color, sync_color_from_preferences)
    color_button.clicked.connect(choose_color)
    layer_color_button.clicked.connect(choose_layer_color)
    group_color_button.clicked.connect(choose_group_color)
    controller.connect_selection_observer(sync_group_color)
    surface.subscriptions.callback(controller.disconnect_selection_observer, sync_group_color)
    controller.server.connect_active_layer_selection_observers(surface, sync_layer_color, sync_group_color)
    toolbar.addWidget(label)
    toolbar.addWidget(thickness)
    toolbar.addWidget(color_button)
    toolbar.addWidget(group_color_button)
    toolbar.addWidget(layer_color_button)
    sync_color_from_preferences()
    sync_layer_color()
    sync_group_color()
    qt_window.addToolBar(Qt.ToolBarArea.BottomToolBarArea, toolbar)
    return toolbar



logger = logging.getLogger(__name__)

class _NapariTransportPump(ABC):
    """Dedicated ZMQ socket owner thread serving one Napari endpoint."""

    _transport_role: ClassVar[str]

    def __init__(self, server: object) -> None:
        self.server = server
        self._stop_event = threading.Event()
        self._ready_event = threading.Event()
        self._thread: threading.Thread | None = None
        self._startup_error: Exception | None = None

    @abstractmethod
    def _port(self) -> int:
        """Return the endpoint port bound by this transport pump."""

    @abstractmethod
    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        """Bind and return the ZMQ socket owned by this transport thread."""

    @abstractmethod
    def _transport_url(self) -> str:
        """Return the diagnostic transport URL for this endpoint."""

    @abstractmethod
    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        """Receive one inbound message and send its reply on this socket."""

    def start(self) -> None:
        """Bind and serve this endpoint from its dedicated owner thread."""

        role = self._transport_role
        port = self._port()
        if self._thread is not None:
            raise RuntimeError(f"Napari {role} transport pump is already started.")
        self._stop_event.clear()
        self._ready_event.clear()
        self._startup_error = None
        self._thread = threading.Thread(
            target=self._serve,
            name=f"napari-{role}-transport-{port}",
            daemon=True,
        )
        self._thread.start()
        if not self._ready_event.wait(timeout=10.0):
            raise TimeoutError(
                f"Napari {role} transport failed to bind port {port}."
            )
        if self._startup_error is not None:
            raise RuntimeError(
                f"Napari {role} transport failed to start on port {port}."
            ) from self._startup_error

    def stop(self) -> None:
        """Stop intake and wait for the socket-owning thread to release it."""

        self._stop_event.set()
        thread = self._thread
        if thread is not None and thread is not threading.current_thread():
            thread.join(timeout=5.0)
            if thread.is_alive():
                logger.warning(
                    "Napari %s transport thread on port %s did not stop promptly",
                    self._transport_role,
                    self._port(),
                )
        self._thread = None

    def _serve(self) -> None:
        role_title = self._transport_role.capitalize()
        context = zmq.Context()
        socket = None
        try:
            socket = self._bind_socket(context)
            poller = zmq.Poller()
            poller.register(socket, zmq.POLLIN)
            self._ready_event.set()
            logger.info(
                "🔬 NAPARI PROCESS: %s transport pump bound %s",
                role_title,
                self._transport_url(),
            )
            while not self._stop_event.is_set() and self.server.is_running():
                if socket not in dict(poller.poll(timeout=50)):
                    continue
                self._handle_socket_message(socket)
        except Exception as error:
            if not self._ready_event.is_set():
                self._startup_error = error
                self._ready_event.set()
            elif not self._stop_event.is_set():
                logger.exception(
                    "🔬 NAPARI PROCESS: %s transport pump failed",
                    role_title,
                )
                self.server.record_transport_failure(error)
        finally:
            if socket is not None:
                socket.close(linger=0)
            context.term()

class NapariDataTransportPump(_NapariTransportPump):
    """Socket-owning stream intake that never waits for Qt rendering."""

    _transport_role: ClassVar[str] = "data"

    def _port(self) -> int:
        return self.server.port

    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        return self.server.bind_data_socket(context)

    def _transport_url(self) -> str:
        return self.server.data_transport_url()

    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        message = socket.recv()
        reply = self.server.accept_stream_message(message)
        socket.send_json(reply.to_wire_mapping())

class NapariControlTransportPump(_NapariTransportPump):
    """Socket owner that keeps typed settlement observable while Qt renders."""

    _transport_role: ClassVar[str] = "control"

    def _port(self) -> int:
        return self.server.control_port

    def _bind_socket(self, context: zmq.Context) -> zmq.Socket:
        return self.server.bind_control_socket(context)

    def _transport_url(self) -> str:
        return self.server.control_transport_url()

    def _handle_socket_message(self, socket: zmq.Socket) -> None:
        payload = self._response_payload(socket.recv())
        socket.send(payload)

    def _response_payload(self, request_payload: bytes) -> bytes:
        """Dispatch a control request to its declared thread owner."""

        try:
            message = pickle.loads(request_payload)
            if not isinstance(message, Mapping):
                raise TypeError("Napari control request must decode to a mapping.")
        except (pickle.PickleError, EOFError, LookupError, TypeError, ValueError) as error:
            return self.server.serialize_control_response(
                self.server.control_error_response(error)
            )

        msg_type = message.get(ViewerControlResponseField.TYPE.value)
        if msg_type == ControlMessageType.PING.value:
            return self.server.control_response_payload(message)
        try:
            action = NapariControlAction.for_message_type(
                msg_type if isinstance(msg_type, str) else None
            )
            request = NapariAcceptedControlRequest.from_wire_mapping(message)
            action.validate_request(request)
            transport_response = action.transport_thread_response(self.server, request.message)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return self.server.serialize_control_response(
                self.server.control_error_response(error)
            )
        if transport_response is not None:
            return self.server.serialize_control_response(transport_response)

        self.server.accepted_control_requests.put(request)
        return request.observe(self.server, self._stop_event)


# Optional napari import - this module should only be imported if napari is available
try:
    import napari
except ImportError:
    napari = None

if napari is None:
    raise ImportError(
        "napari is required for NapariStreamVisualizer. "
        "Install it with: pip install 'openhcs[viz]' or pip install napari"
    )


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariAcceptedStreamBatch:
    """Immutable transport-to-Qt handoff for one accepted stream batch."""

    payload: NapariBatchPayload
    items: tuple[tuple[NapariImagePayload, LayerData], ...]

    def dispatch_to(self, server: NapariViewerServer) -> None:
        """Apply copied payloads to viewer state on the Qt thread."""

        if self.payload.store:
            server.component_name_metadata.merge(self.payload)
            logger.info(
                "🔬 NAPARI PROCESS: Updated component metadata: %s",
                list(self.payload),
            )

        for payload, data in self.items:
            settlement = server.layer_route_state.request_settlement(requested=False)
            with settlement.intake_item():
                server._process_loaded_image(payload, data)


class NapariStreamMessageHandler(MessageTypeRegistryMixin, metaclass=AutoRegisterMeta):
    """Registered handler for one Napari stream message type."""

    @classmethod
    def for_message_type(
        cls,
        message_type: ViewerBatchMessageType,
    ) -> NapariStreamMessageHandler:
        if message_type not in cls.__registry__:
            raise ValueError(
                f"Napari stream messages must be registered message types, got {message_type!r}."
            )
        return cls.__registry__[message_type]()

    @abstractmethod
    def accept(
        self,
        server: NapariViewerServer,
        data: Mapping[str, NapariWireValue],
    ) -> NapariAcceptedStreamBatch:
        """Copy one decoded stream message into receiver-owned memory."""


class NapariViewerServer(
    ViewerServerPort,
    ApplicationViewerServerABC,
):
    """
    ZMQ server for Napari viewer that receives images from clients.

    Inherits from ZMQServer ABC to get ping/pong, port management, etc.
    Uses a REP socket so each streamed payload retains acknowledgement semantics.
    """

    _server_type = NapariViewer.wire_value

    control_actions = NapariControlAction
    viewer_display_name = "Napari"

    @property
    def has_viewer(self) -> bool:
        return self.viewer is not None

    def shut_down_after_reply(self) -> None:
        logger.info("🔬 NAPARI SERVER: shutdown requested, closing viewer")
        self.request_shutdown()
        if self.viewer is not None:
            QTimer.singleShot(100, self.viewer.close)

    def settle_progress(self) -> ViewerSettleProgress:
        return self.display_pipeline.settlement_progress()

    def settle_progress_on_transport_thread(self) -> ViewerSettleProgress:
        with self.layer_route_state.mutation_boundary():
            return self.layer_route_state.request_settlement().progress()

    def settle_failure_message(self) -> str | None:
        return self.layer_route_state.update_failure_message()

    def settle_unavailable_message(self) -> str | None:
        if self.transport_failure is not None:
            return f"Viewer transport failed before settlement: {self.transport_failure}"
        if self.viewer is None:
            return "Napari viewer is not available."
        return None

    def __init__(self, request: NapariViewerServerRequest):
        """
        Initialize Napari viewer server.

        Args:
            request: Typed Napari server construction request.
        """
        # Initialize with REP socket for receiving images (synchronous request/reply)
        # REP socket forces workers to wait for acknowledgment before closing shared memory
        super().__init__(
            request.port,
            viewer_type=NapariViewer.wire_value,
            host=request.process_launch.listen_host,
            log_file_path=request.log_file_path,
            data_socket_type=zmq.REP,
            transport_mode=request.transport_mode,
            config=OPENHCS_ZMQ_CONFIG,
        )
        # Advertise the endpoint application identity on every heartbeat so
        # clients can reject stale viewer endpoints before dispatch.
        self.application = OpenHCS.endpoint_application()
        self.napari_window_title = request.viewer_title
        self.replace_layers = request.replace_layers
        self.process_launch = request.process_launch
        self.viewer = None
        self.result_selection_surface: NapariResultSelectionSurface | None = None
        self.layer_route_state = NapariLayerRouteStateStore.empty()
        self.component_groups = NapariComponentGroupStore()
        self.component_name_metadata = ViewerComponentNameMetadata.empty()

        self.component_values = ViewerRouteComponentValueTracker()
        # Debouncing + locking for layer updates to prevent race conditions
        self.layer_update_lock = threading.Lock()  # Prevent concurrent updates
        self.layer_batch_debounce_delay_ms = DEFAULT_LAYER_BATCH_DEBOUNCE_DELAY_MS
        self._batch_processors: dict[str, NapariBatchProcessor] = {}
        self._batch_processors_lock = threading.Lock()
        self.display_pipeline = NapariLayerDisplayPipeline(self)
        self.result_selection_controller = NapariResultSelectionController(self)
        self.accepted_stream_batches: queue.Queue[NapariAcceptedStreamBatch] = (
            queue.Queue()
        )
        self.accepted_control_requests: queue.Queue[NapariAcceptedControlRequest] = (
            queue.Queue()
        )
        self.data_transport_pump = NapariDataTransportPump(self)
        self.control_transport_pump = NapariControlTransportPump(self)
        self.transport_failure: Exception | None = None

        # Ack socket handled by StreamingVisualizerServer

    def raise_result_selection_surface(self) -> None:
        """Make the authoritative ROI table and Napari window prominent."""

        surface = self.require_result_selection_surface()
        surface.dock.show()
        surface.dock.raise_()
        NapariNativeWindowPresentation(surface.dock.window()).focus()

    def bind_result_selection_layer(self, layer: object) -> None:
        """Bind native selection behavior to one authoritative streamed layer."""

        self.result_selection_controller.for_layer(layer).bind()
        surface = self.require_result_selection_surface()
        surface.manager.connect_layer(layer)
        surface.dock.show()

    def require_result_selection_surface(self) -> NapariResultSelectionSurface:
        """Mount and return the one first-party native ROI selection surface."""

        if self.viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        if self.result_selection_surface is None:

            manager = QRoiManager(self.viewer)
            dock = self.viewer.window.add_dock_widget(
                manager,
                name="OpenHCS ROI Manager",
                area="bottom",
                add_vertical_stretch=False,
            )
            self.result_selection_surface = NapariResultSelectionSurface(
                dock=dock,
                manager=manager,
            )
            surface = self.result_selection_surface
            dock.destroyed.connect(partial(self._result_selection_dock_destroyed, surface))
            manager.about_to_destroy.connect(partial(self._result_selection_manager_retiring, surface))
            manager.destroyed.connect(partial(self._result_selection_manager_destroyed, surface))
            _install_result_selection_toolbar(surface, self.result_selection_controller)
        return self.result_selection_surface

    def _result_selection_dock_destroyed(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Retire this mount, including Napari's detached inner widget."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        surface.manager.close()
        surface.manager.deleteLater()

    def _result_selection_manager_retiring(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Detach the mount before its inner QWidget's deferred destruction."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        self.viewer.window.remove_dock_widget(surface.dock)

    def _result_selection_manager_destroyed(
        self, surface: NapariResultSelectionSurface, _destroyed: object = None,
    ) -> None:
        """Retire immediate native deletion without touching the dying widget."""

        if self.result_selection_surface is not surface:
            return
        self.result_selection_surface = None
        surface.release()
        # The dock still lives. Give Qt ownership of this callback so window
        # teardown cancels it, and detach only after QWidget destruction returns.
        timer = QTimer(surface.dock)
        timer.setSingleShot(True)
        timer.timeout.connect(partial(self.viewer.window.remove_dock_widget, surface.dock))
        timer.start(0)

    def start(self) -> None:
        """Bind each ZMQ endpoint in its dedicated socket-owner thread."""

        with self._lock:
            if self._running:
                return
            self._running = True

        try:
            self.control_transport_pump.start()
            self.data_transport_pump.start()
        except Exception:
            self.stop()
            raise
        logger.info(
            "ZMQ Server started on %s (REP), control %s",
            self.data_transport_url(),
            self.control_transport_url(),
        )

    def stop(self) -> None:
        """Stop each socket from the same thread that created it."""

        with self._lock:
            self._running = False
        self.data_transport_pump.stop()
        self.control_transport_pump.stop()
        with self._lock:
            if self.transport_mode is TransportMode.IPC:
                remove_ipc_socket(self.port, self.config)
                remove_ipc_socket(self.control_port, self.config)
        logger.info("ZMQ Server stopped")

    def record_transport_failure(self, error: Exception) -> None:
        """Retain a terminal intake failure for control-plane diagnostics."""

        self.transport_failure = error

    def require_viewer(self):
        """Resolve native availability at its original lifecycle owner."""
        if self.viewer is None:
            raise RuntimeError("Napari viewer is not available.")
        return self.viewer

    def request_shutdown(self) -> None:
        """Stop accepting display work and cancel every deferred layer update."""

        super().request_shutdown()
        pending_updates = self.layer_route_state.drain_pending_updates()
        self.display_pipeline.clear_display_work()
        if pending_updates:
            logger.info(
                "🔬 NAPARI SERVER: Cancelled %d pending layer update(s) for shutdown",
                len(pending_updates),
            )

    def display_layer_batch(
        self,
        *,
        layer_key: str,
        items: list[NapariStreamLayerItem],
        display_payload: NapariPendingLayerUpdate,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> NapariLayerDisplayWork:
        """Display one debounced batch through the composed display pipeline."""
        return self.display_pipeline.display_layer_batch(
            layer_key=layer_key,
            items=items,
            display_payload=display_payload,
            component_names_metadata=component_names_metadata,
        )

    def clear_stream_state(self) -> None:
        """Cancel intake work without orphaning inspectable mounted payloads.

        A pipeline execution is not a native-layer removal. Mounted raw and
        previous-result routes retain the data and domains that their controls
        inspect; unmounted intake belongs only to the cancelled stream cycle.
        """
        self.layer_route_state.reset_settlement()
        pending_updates = self.layer_route_state.drain_pending_updates()
        self.display_pipeline.clear_display_work()
        if pending_updates:
            logger.info(
                "🔬 NAPARI SERVER: Cancelled %d pending layer update(s) before "
                "clearing stream state",
                len(pending_updates),
            )
        coordinator = NapariComponentAwareDisplayCoordinator(self)
        if self.viewer is not None:
            coordinator.reconcile_deleted_layers()
        retained_routes = frozenset(self.layer_route_state.layers)
        for route_key in tuple(
            self.layer_route_state.layer_titles.keys()
            | self.component_groups.groups.keys()
        ):
            if route_key not in retained_routes:
                coordinator.purge_route(route_key)
        self.component_values.retain_routes(retained_routes)
        self.display_pipeline.reconcile_mounted_axis_projections(rematerialize=True)
        if not retained_routes:
            self.component_name_metadata.clear()
        self.layer_route_state.clear_update_errors()
        with self._batch_processors_lock:
            self._batch_processors.clear()

    def get_or_create_batch_processor(self, layer_key: str) -> NapariBatchProcessor:
        with self._batch_processors_lock:
            if layer_key not in self._batch_processors:
                self._batch_processors[layer_key] = NapariBatchProcessor(
                    napari_server=self,
                )
                logger.info(
                    "NapariViewerServer: Created batch processor for layer '%s'",
                    layer_key,
                )
            return self._batch_processors[layer_key]

    def purge_batch_processor(self, layer_key: str) -> None:
        with self._batch_processors_lock:
            self._batch_processors.pop(layer_key, None)

    def display_image(self, image_data: np.ndarray, metadata: ComponentMap) -> None:
        """Display a single image payload (best-effort helper)."""
        image_info = {
            ViewerWireField.PATH.value: DEFAULT_DIRECT_IMAGE_PATH,
            ViewerWireField.DATA.value: image_data,
            ViewerWireField.SHAPE.value: image_data.shape,
            ViewerWireField.DTYPE.value: image_data.dtype,
            ViewerWireField.METADATA.value: metadata,
            ViewerWireField.PRODUCER_IDENTITY.value: StreamProducerIdentity.fixed_output(
                FixedStreamProducerIdentityKind.DIRECT,
                "direct_image",
            ).to_payload(),
        }
        self._process_single_image(
            image_info,
            ViewerComponentAxisSemanticsFactory.empty(),
            NapariDisplaySettings(),
        )

    def accept_stream_message(self, message: bytes) -> NapariStreamMessageReply:
        """Copy one wire batch and enqueue it before acknowledging ownership."""

        msg_type: ViewerBatchMessageType | None = None
        try:
            data = json.loads(message.decode("utf-8"))
            msg_type = ViewerBatchMessageType(
                str(
                    PayloadMap(data, "Napari message").required(
                        ViewerBatchWireField.TYPE
                    )
                )
            )
            accepted_batch = NapariStreamMessageHandler.for_message_type(
                msg_type
            ).accept(self, data)
            # Record certifies ownership, not display completion. Invalidate a
            # prior terminal settlement before acknowledging this new work.
            with self.layer_route_state.mutation_boundary():
                self.layer_route_state.reset_settlement(accepting_stream=True)
                self.layer_route_state.request_settlement(requested=False)
                self.accepted_stream_batches.put(accepted_batch)
            return NapariStreamMessageReply.success(msg_type)
        except Exception as error:
            logger.error(
                "🔬 NAPARI PROCESS: Failed to accept stream message: %s",
                error,
                exc_info=True,
            )
            return NapariStreamMessageReply.failure(msg_type, str(error))

    def process_accepted_stream_messages(self) -> int:
        """Drain receiver-owned batches into viewer state on the Qt thread."""

        processed_count = 0
        while True:
            try:
                accepted_batch = self.accepted_stream_batches.get_nowait()
            except queue.Empty:
                return processed_count
            try:
                accepted_batch.dispatch_to(self)
            except Exception as error:
                self.layer_route_state.record_unrouted_update_error(error)
                logger.exception("Failed to project accepted Napari batch metadata")
            processed_count += 1

    def process_messages(self) -> None:
        """Drain control actions whose registered owners require the Qt thread."""

        # The transport only admits the cycle. This Qt service binds route
        # updates and stops their timers after the accepted intake barrier.
        progress = self.layer_route_state.existing_settlement_progress(requested_only=True)
        if progress is not None:
            progress.phase.advance_settlement_progress(self.display_pipeline)
        while True:
            try:
                request = self.accepted_control_requests.get_nowait()
            except queue.Empty:
                return
            request.dispatch_to(self)

    def _accept_single_image(
        self,
        image_info: Mapping[str, NapariWireValue],
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> tuple[NapariImagePayload, LayerData]:
        """Materialize one payload without reading or mutating Qt state."""

        payload = NapariImagePayload.from_payload(
            image_info,
            layer_axis_projection_semantics,
            display_config,
        )
        loaded_data = load_napari_payload_data(payload)
        return payload, loaded_data

    def _process_single_image(
        self,
        image_info: Mapping[str, NapariWireValue],
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> None:
        """Materialize and display one direct payload on the Qt thread."""

        self._process_loaded_image(
            *self._accept_single_image(
                image_info,
                layer_axis_projection_semantics,
                display_config,
            )
        )

    def _process_loaded_image(
        self,
        payload: NapariImagePayload,
        data: LayerData,
    ) -> None:
        """Route one receiver-owned payload into deferred Napari display."""

        payload_address = payload.address
        logger.info(
            f"🔍 NAPARI PROCESS: Received {payload_address.stream_layer_data_type} with metadata: {payload_address.components} (path: {payload_address.path})"
        )

        try:
            if isinstance(data, np.ndarray):
                logger.info(
                    "🔬 STREAM RECEIVE: path=%s components=%s %s",
                    payload_address.path,
                    payload_address.components,
                    napari_array_summary(data),
                )
            NapariComponentAwareDisplayCoordinator(self).display(
                data=data,
                stream_layer_context=payload,
            )
            self.send_ack(payload.transfer, status=_ACK_SUCCESS)

        except Exception as e:
            self.layer_route_state.record_unrouted_update_error(e)
            logger.error(
                f"🔬 NAPARI PROCESS: Failed to process {payload_address.stream_layer_data_type} {payload_address.path}: {e}",
                exc_info=True,
            )
            self.send_ack(payload.transfer, status=_ACK_ERROR, error=str(e))

    def has_pending_stream_batches(self) -> bool:
        return not self.accepted_stream_batches.empty()

    def preserve_result_selection(self, route_key: str) -> AbstractContextManager[None]:
        return self.result_selection_controller.preserve_selection(route_key)

    def connect_active_layer_selection_observers(
        self,
        surface: NapariResultSelectionSurface,
        *callbacks: Callable[[], None],
    ) -> None:
        """Connect active-layer selection observers when the viewer is available."""
        if self.viewer is not None:
            for callback in callbacks:
                surface.connect_event(
                    self.viewer.layers.selection.events.active, callback
                )

    def require_available(self) -> NapariViewerServer:
        """Return this server when its managed Napari viewer is still available."""
        if self.viewer is None:
            raise RuntimeError("The managed OpenHCS viewer is no longer available.")
        return self

    def require_2d_native_yx_viewer(self) -> napari.Viewer:
        """Return the active native 2D YX Napari viewer or raise when incompatible."""
        if self.viewer is None or self.viewer.dims.ndisplay != 2:
            raise ValueError("Measurement requires an available 2D viewer.")
        if set(self.viewer.dims.displayed) != set(
            range(self.viewer.dims.ndim - 2, self.viewer.dims.ndim)
        ):
            raise ValueError(
                "Measurement requires the native YX spatial display axes."
            )
        return self.viewer
