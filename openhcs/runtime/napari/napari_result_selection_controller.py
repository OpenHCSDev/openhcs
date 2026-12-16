from __future__ import annotations

import logging
import weakref
from collections.abc import Callable
from concurrent.futures import Future
from contextlib import contextmanager
from dataclasses import dataclass
from functools import partial
from typing import Sequence, cast

import numpy as np
from arraypipe.runtime.viewer.viewer_protocol import ViewerNavigationControlOptions
from qtpy.QtCore import Qt, QTimer

from openhcs.runtime.napari.napari_display_pipeline import NapariDisplayPipelineServerHost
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
    NapariResultSelectionSurface,
)
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariLayerHandle,
    NapariShapesLayerHandle,
    NapariStreamLayerItem,
)


logger = logging.getLogger(__name__)


class NapariResultSelectionController:
    """Turn native result selection into an unambiguous visible viewer state."""

    def __init__(self, server: NapariDisplayPipelineServerHost) -> None:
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

    def for_layer(self, layer: NapariLayerHandle) -> NapariResultLayerSelection:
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
                    cast(NapariShapesLayerHandle, layer).events.highlight.disconnect(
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
                    cast(NapariLayerHandle, layer)
                ).state()
                if state.selected_data_indices:
                    cast(NapariShapesLayerHandle, layer).events.highlight()
        finally:
            self._refreshing_highlights = False

    def _apply_selection(
        self,
        layer_reference: weakref.ReferenceType[NapariLayerHandle],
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
        native_layer = cast(NapariLayerHandle, layer)
        state = NapariResultElementSelections(native_layer).state()
        if data_index not in state.selected_data_indices:
            return

        result_layer = cast(NapariShapesLayerHandle, layer)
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
    result_layer: NapariLayerHandle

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
            cast(NapariShapesLayerHandle, self.result_layer).edge_color,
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
        cast(NapariShapesLayerHandle, self.result_layer).edge_color = list(rgba)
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
            cast(NapariShapesLayerHandle, self.result_layer).edge_color,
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
            result_layer = cast(NapariShapesLayerHandle, candidate)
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
        result_layer = cast(NapariShapesLayerHandle, layer)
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
            controller.for_layer(cast(NapariLayerHandle, bound_layer))._queue_selection()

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
    ) -> tuple[tuple[NapariLayerHandle, tuple[int, ...]], ...]:
        controller = self.selection_controller
        layer = self.result_layer
        source_index = controller._group_indices.get(layer)
        if source_index is None:
            return ((layer, (data_index,)),)
        subject_token, subject_id, source_member_indices = source_index.state(
            data_index
        )
        linked: list[tuple[NapariLayerHandle, tuple[int, ...]]] = []
        for candidate, candidate_index in tuple(controller._group_indices.items()):
            if candidate_index.binding.subject_token != subject_token:
                continue
            member_indices = candidate_index.members_for(subject_id)
            if member_indices:
                linked.append((cast(NapariLayerHandle, candidate), member_indices))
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
    ) -> tuple[tuple[NapariLayerHandle, tuple[int, ...]], ...]:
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
