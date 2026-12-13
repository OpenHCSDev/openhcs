from __future__ import annotations

import logging

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.axes.viewer_component_system import ComponentValues

from openhcs.runtime.napari.napari_axis_presentation import (
    DimensionLabelMap,
    NapariAxisPresentation,
    NapariDimensionLayerState,
)
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_streaming_handlers import NapariLayerHandle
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


class NapariDimensionLabelStore:
    """Store semantic axis labels for one streamed layer route."""

    def __init__(self, server: NapariViewerServerHost) -> None:
        self.server = server

    def apply(
        self,
        presentation: NapariAxisPresentation,
        *,
        display_config: NapariDisplaySettings | None = None,
    ) -> tuple[str, ...] | None:
        self._validate_payload_axis_labels(presentation.payload_axis_labels)
        axis_projection = presentation.projection
        self._validate_axis_offsets(axis_projection.axis_offsets)
        axis_labels = presentation.axis_labels
        scalar_labels = self.server.component_name_metadata.scalar_labels(
            axis_projection.scalar_component_values
        )
        if display_config is None:
            display_config = self.server.layer_route_state.dimension_state_for(
                presentation.route_key
            ).display_config
        if axis_projection.projected_axis_components:
            logger.info(
                "🔬 NAPARI PROCESS: Built axis_labels=%s for projected_axis_components=%s",
                axis_labels,
                axis_projection.projected_axis_components,
            )
            labels: DimensionLabelMap = self._dimension_labels(
                axis_projection.projected_axis_components,
                axis_projection.component_values,
                self.server.component_name_metadata,
            )
        else:
            labels = {}
        self.server.layer_route_state.set_dimension_state(
            presentation.route_key,
            NapariDimensionLayerState(
                labels=labels,
                scalar_labels=scalar_labels,
                presentation=presentation,
                display_config=display_config,
            ),
        )
        return axis_labels

    @staticmethod
    def _validate_payload_axis_labels(payload_axis_labels: tuple[str, ...]) -> None:
        invalid_labels = [
            label for label in payload_axis_labels if not isinstance(label, str)
        ]
        if invalid_labels:
            raise TypeError(
                "payload_axis_labels must contain semantic axis-name strings; "
                f"got {invalid_labels!r}."
            )

    @staticmethod
    def _validate_axis_offsets(axis_offsets: tuple[int, ...]) -> None:
        invalid_offsets = [
            offset for offset in axis_offsets if not isinstance(offset, int)
        ]
        if invalid_offsets:
            raise TypeError(
                "axis_offsets must contain integer coordinate offsets; "
                f"got {invalid_offsets!r}."
            )

    def _dimension_labels(
        self,
        active_projected_axis_components: tuple[str, ...],
        active_component_values: ComponentValues,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> DimensionLabelMap:
        dimension_labels = {}
        for component in active_projected_axis_components:
            values = active_component_values[component]
            dimension_labels[component] = component_names_metadata.axis_labels(
                component,
                values,
            )
        return dimension_labels


class NapariDimensionLabelRouteResolver:
    """Resolve which route currently owns Napari dimension labels."""

    def __init__(self, server: NapariViewerServerHost) -> None:
        self.server = server

    def resolve(
        self,
        updated_route_key: str | None = None,
    ) -> NapariDimensionLabelRouteResolution:
        viewer_ndim = self._viewer_ndim()
        current_step = self._viewer_current_step()
        selected_route_key = None
        active_layer = self.server.viewer.layers.selection.active
        if active_layer is not None:
            selected_route_key = self._route_key_for_layer(active_layer)
            if selected_route_key is None:
                return ActiveNonOpenHCSLayerRoute.resolution()

        if updated_route_key is not None and self._route_matches_viewer_context(
            updated_route_key,
            viewer_ndim,
            current_step,
        ):
            return UpdatedOpenHCSLayerRoute.resolution(updated_route_key)

        if selected_route_key is not None:
            if self._route_matches_viewer_context(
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

        route_key = self._latest_compatible_route(viewer_ndim, current_step)
        if route_key is not None:
            return CompatibleStreamRoute.resolution(route_key)

        return MissingRoute.resolution()

    def _route_key_for_layer(self, active_layer: NapariLayerHandle) -> str | None:
        for layer_key, layer in self.server.layer_route_state.layers.items():
            if layer is active_layer:
                return layer_key
        return None

    def _route_matches_viewer_context(
        self,
        route_key: str,
        viewer_ndim: int,
        current_step: tuple[int, ...],
    ) -> bool:
        route_state = self.server.layer_route_state
        if (
            route_key not in route_state.layers
            or not route_state.layer(route_key).visible
        ):
            return False
        state = route_state.dimension_state_for(route_key)
        axis_labels = state.axis_labels
        viewer_axis_origins = route_state.axis_origins_for(axis_labels)
        return (
            bool(axis_labels)
            and len(axis_labels) == viewer_ndim
            and state.describes_current_step(current_step, viewer_axis_origins)
        )

    def _latest_compatible_route(
        self,
        viewer_ndim: int,
        current_step: tuple[int, ...],
    ) -> str | None:
        route_keys = tuple(self.server.layer_route_state.layer_dimension_states)
        for route_key in reversed(route_keys):
            if self._route_matches_viewer_context(
                route_key,
                viewer_ndim,
                current_step,
            ):
                return route_key
        return None

    def _viewer_ndim(self) -> int:
        ndim = self.server.viewer.dims.ndim
        try:
            return int(ndim)
        except (TypeError, ValueError):
            raise TypeError(f"Napari viewer dims.ndim must be int-like, got {ndim!r}.")

    def _viewer_current_step(self) -> tuple[int, ...]:
        return tuple(int(step) for step in self.server.viewer.dims.current_step)


class NapariDimensionLabelOverlayController:
    """Apply resolved dimension labels and overlay text to the viewer."""

    def __init__(
        self,
        server: NapariViewerServerHost,
        route_resolver: NapariDimensionLabelRouteResolver,
    ) -> None:
        self.server = server
        self.route_resolver = route_resolver
        self._dimension_label_handler_connected = False
        self._layer_selection_handler_connected = False

    def setup_for_layer(self, layer_key: str) -> None:
        if not self.server.viewer:
            return

        if not self.server.layer_route_state.dimension_state_for(layer_key).axis_labels:
            return

        self._connect_handlers()
        resolution = self.route_resolver.resolve(layer_key)
        if resolution.source.unresolved:
            state = self.server.layer_route_state.dimension_state_for(layer_key)
            if self._apply_axis_labels(layer_key, state):
                self.server.layer_route_state.set_active_dimension_label_route(
                    layer_key
                )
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
        self._apply_resolution(self.route_resolver.resolve())

    def _apply_resolution(
        self,
        resolution: NapariDimensionLabelRouteResolution,
    ) -> None:
        route_key = resolution.route_key
        self.server.layer_route_state.set_active_dimension_label_route(route_key)
        overlay_text = ""
        if route_key is not None:
            state = self.server.layer_route_state.dimension_state_for(route_key)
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

    def _viewer_ndim(self) -> int:
        ndim = self.server.viewer.dims.ndim
        try:
            return int(ndim)
        except (TypeError, ValueError):
            raise TypeError(f"Napari viewer dims.ndim must be int-like, got {ndim!r}.")

    def _dimension_label_text(self, state: NapariDimensionLayerState) -> str:
        current_step = tuple(int(step) for step in self.server.viewer.dims.current_step)
        label_parts = state.label_parts_for_current_step(
            current_step,
            self.server.layer_route_state.axis_origins_for(state.axis_labels),
        )
        if label_parts is None:
            return ""
        return " | ".join(label_parts)
