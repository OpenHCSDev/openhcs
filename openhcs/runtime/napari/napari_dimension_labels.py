from __future__ import annotations

import logging


from openhcs.runtime.napari.napari_axis_presentation import (
    DimensionLabelMap,
    NapariAxisPresentation,
    NapariDimensionLayerState,
)
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_viewer_models import (
    ActiveNonOpenHCSLayerRoute,
    ActiveStreamRoute,
    CompatibleStreamRoute,
    MissingRoute,
    NapariDimensionLabelRouteResolution,
    SelectedOpenHCSLayerRoute,
    UpdatedOpenHCSLayerRoute,
)
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings


logger = logging.getLogger(__name__)


class NapariDimensionLabelOverlayController:
    """Store, resolve, and apply Napari dimension labels and overlay text."""

    def __init__(self, server: NapariViewerServerHost) -> None:
        self.server = server
        self._dimension_label_handler_connected = False
        self._layer_selection_handler_connected = False

    def store_labels(
        self,
        presentation: NapariAxisPresentation,
        *,
        display_config: NapariDisplaySettings | None = None,
    ) -> tuple[str, ...] | None:
        """Validate and store semantic axis labels for one streamed layer route."""
        invalid_labels = [
            label for label in presentation.payload_axis_labels if not isinstance(label, str)
        ]
        if invalid_labels:
            raise TypeError(
                "payload_axis_labels must contain semantic axis-name strings; "
                f"got {invalid_labels!r}."
            )
        axis_projection = presentation.projection
        invalid_offsets = [
            offset for offset in axis_projection.axis_offsets if not isinstance(offset, int)
        ]
        if invalid_offsets:
            raise TypeError(
                "axis_offsets must contain integer coordinate offsets; "
                f"got {invalid_offsets!r}."
            )
        axis_labels = presentation.axis_labels
        component_names_metadata = self.server.component_name_metadata
        scalar_labels = component_names_metadata.scalar_labels(
            axis_projection.scalar_component_values
        )
        route = self.server.layer_route_state.route(presentation.route_key)
        if display_config is None:
            display_config = route.dimension_state().display_config
        if axis_projection.projected_axis_components:
            logger.info(
                "🔬 NAPARI PROCESS: Built axis_labels=%s for projected_axis_components=%s",
                axis_labels,
                axis_projection.projected_axis_components,
            )
            labels: DimensionLabelMap = {
                component: component_names_metadata.axis_labels(
                    component,
                    axis_projection.component_values[component],
                )
                for component in axis_projection.projected_axis_components
            }
        else:
            labels = {}
        route.set_dimension_state(
            NapariDimensionLayerState(
                labels=labels,
                scalar_labels=scalar_labels,
                presentation=presentation,
                display_config=display_config,
            ),
        )
        return axis_labels

    def _viewer_ndim(self) -> int:
        ndim = self.server.viewer.dims.ndim
        try:
            return int(ndim)
        except (TypeError, ValueError):
            raise TypeError(f"Napari viewer dims.ndim must be int-like, got {ndim!r}.")

    def resolve_route(
        self,
        updated_route_key: str | None = None,
    ) -> NapariDimensionLabelRouteResolution:
        """Resolve which route currently owns Napari dimension labels."""
        viewer_ndim = self._viewer_ndim()
        current_step = tuple(int(step) for step in self.server.viewer.dims.current_step)
        selected_route_key = None
        active_layer = self.server.viewer.layers.selection.active
        if active_layer is not None:
            selected_route_key = next(
                (
                    layer_key
                    for layer_key, layer in self.server.layer_route_state.layers.items()
                    if layer is active_layer
                ),
                None,
            )
            if selected_route_key is None:
                return ActiveNonOpenHCSLayerRoute.resolution()

        if updated_route_key is not None and self._route_matches_viewer_context(
            updated_route_key,
            viewer_ndim,
            current_step,
        ):
            return UpdatedOpenHCSLayerRoute.resolution(updated_route_key)

        if selected_route_key is not None and self._route_matches_viewer_context(
            selected_route_key,
            viewer_ndim,
            current_step,
        ):
            return SelectedOpenHCSLayerRoute.resolution(selected_route_key)

        route_key = self.server.layer_route_state.active_dimension_label_route
        if route_key is not None and self._route_matches_viewer_context(
            route_key, viewer_ndim, current_step
        ):
            return ActiveStreamRoute.resolution(route_key)

        for route_key in reversed(
            tuple(self.server.layer_route_state.layer_dimension_states)
        ):
            if self._route_matches_viewer_context(
                route_key,
                viewer_ndim,
                current_step,
            ):
                return CompatibleStreamRoute.resolution(route_key)

        return MissingRoute.resolution()

    def _route_matches_viewer_context(
        self,
        route_key: str,
        viewer_ndim: int,
        current_step: tuple[int, ...],
    ) -> bool:
        route_state = self.server.layer_route_state
        route = route_state.route(route_key)
        if not route.has_layer() or not route.layer().visible:
            return False
        state = route.dimension_state()
        axis_labels = state.axis_labels
        viewer_axis_origins = route_state.axis_origins_for(axis_labels)
        return (
            bool(axis_labels)
            and len(axis_labels) == viewer_ndim
            and state.describes_current_step(current_step, viewer_axis_origins)
        )

    def setup_for_layer(self, layer_key: str) -> None:
        if not self.server.viewer:
            return

        route = self.server.layer_route_state.route(layer_key)
        state = route.dimension_state()
        if not state.axis_labels:
            return

        self._connect_handlers()
        resolution = self.resolve_route(layer_key)
        if resolution.source.unresolved:
            if self._apply_axis_labels(layer_key, state):
                route.activate_dimension_labels()
                self.server.viewer.text_overlay.text = self._dimension_label_text(state)
                logger.info(
                    "🔬 NAPARI PROCESS: Applied route-local axis labels for %s "
                    "without a current value-label overlay.",
                    layer_key,
                )
            return
        self._apply_resolution(resolution)
        logger.info(
            "🔬 NAPARI PROCESS: Active dimension label route resolved to %s (%s)",
            resolution.route_key,
            resolution.source.description,
        )

    def _connect_handlers(self) -> None:
        self._connect_dimension_label_handler()
        self._connect_layer_selection_handler()

    def _connect_dimension_label_handler(self) -> None:
        if self._dimension_label_handler_connected:
            return

        try:
            current_step_event = self.server.viewer.dims.events.current_step
            current_step_event.connect(self._update_overlay)
            self._dimension_label_handler_connected = True
        except Exception as e:
            logger.warning(
                f"🔬 NAPARI PROCESS: Failed to setup dimension label handler: {e}"
            )

    def _connect_layer_selection_handler(self) -> None:
        if self._layer_selection_handler_connected:
            return

        try:
            active_layer_event = self.server.viewer.layers.selection.events.active
            active_layer_event.connect(self._update_overlay)
            self._layer_selection_handler_connected = True
        except Exception as e:
            logger.debug(
                f"🔬 NAPARI PROCESS: Failed to setup active-layer label handler: {e}"
            )

    def _update_overlay(self, event=None) -> None:
        del event
        try:
            self.refresh()
        except Exception as e:
            logger.debug(f"🔬 NAPARI PROCESS: Error updating dimension label: {e}")

    def refresh(self) -> None:
        """Resolve labels from the viewer's current selection and dimensions."""
        if not self.server.viewer:
            return
        self._connect_handlers()
        self._apply_resolution(self.resolve_route())

    def _apply_resolution(
        self,
        resolution: NapariDimensionLabelRouteResolution,
    ) -> None:
        route_key = resolution.route_key
        overlay_text = ""
        if route_key is None:
            self.server.layer_route_state.clear_active_dimension_label_route()
        else:
            route = self.server.layer_route_state.route(route_key)
            route.activate_dimension_labels()
            state = route.dimension_state()
            self._apply_axis_labels(route_key, state)
            overlay_text = self._dimension_label_text(state)
        self.server.viewer.text_overlay.text = overlay_text

    def _apply_axis_labels(
        self,
        layer_key: str,
        state: NapariDimensionLayerState,
    ) -> bool:
        axis_labels = state.axis_labels
        if not axis_labels:
            return False
        ndim = self._viewer_ndim()
        if len(axis_labels) != ndim:
            logger.warning(
                "🔬 NAPARI PROCESS: Refusing axis_labels=%s for route %s because "
                "active viewer ndim is %s.",
                axis_labels,
                layer_key,
                ndim,
            )
            return False
        self.server.viewer.dims.axis_labels = axis_labels
        return True

    def _dimension_label_text(self, state: NapariDimensionLayerState) -> str:
        current_step = tuple(int(step) for step in self.server.viewer.dims.current_step)
        label_parts = state.label_parts_for_current_step(
            current_step,
            self.server.layer_route_state.axis_origins_for(state.axis_labels),
        )
        if label_parts is None:
            return ""
        return " | ".join(label_parts)
