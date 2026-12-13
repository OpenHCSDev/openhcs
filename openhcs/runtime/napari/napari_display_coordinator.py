from __future__ import annotations

import logging

from arraypipe.agent.dto.viewer import ViewerWindowLayerRetirementRequest
from polystore.streaming.receivers.napari.viewport_presentation import NapariNativeViewportPresentation

from openhcs.runtime.napari.napari_display_pipeline import NapariDisplayPipelineServerHost
from openhcs.runtime.napari.napari_stream_payloads import (
    NapariLayerRoute,
    NapariStreamLayerContext,
)
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerItem,
)


logger = logging.getLogger(__name__)


class NapariComponentAwareDisplayCoordinator:
    """Route loaded payload data into debounced Napari layer updates."""

    def display(
        self,
        *,
        data: LayerData,
        stream_layer_context: NapariStreamLayerContext,
        server: NapariDisplayPipelineServerHost,
    ) -> None:
        routed_data = data
        self._reconcile_deleted_layers(server)
        route = self._route(
            data=routed_data,
            stream_layer_context=stream_layer_context,
            server=server,
        )
        self._log_route(route)
        group = self._group_for(server, route.route_key)
        self._upsert_item(
            data=routed_data,
            route=route,
            group=group,
        )
        logger.info(
            "🔬 NAPARI PROCESS: Scheduling debounced update for %s (data_type=%s)",
            route.route_key,
            route.item_address.stream_layer_data_type,
        )
        server.display_pipeline.schedule_layer_update(
            route.route_key,
            route.item_address.stream_layer_data_type,
            route,
            route.display_config,
            group,
        )

    @staticmethod
    def _route(
        *,
        data: LayerData,
        stream_layer_context: NapariStreamLayerContext,
        server: NapariDisplayPipelineServerHost,
    ) -> NapariLayerRoute:
        effective_context = (
            stream_layer_context.display_config.variable_size_handling.routing_context(
                stream_layer_context
            )
        )
        route = effective_context.layer_route(
            layer_route_state=server.layer_route_state,
        )
        server.layer_route_state.route(route.route_key).set_title(route.layer_title)
        return route

    @staticmethod
    def _log_route(
        route: NapariLayerRoute,
    ) -> None:
        logger.info(
            "🔍 NAPARI PROCESS: component_modes=%s, layout_role=%s, layer_key='%s'",
            route.layout.component_modes,
            route.payload_layout_role,
            route.route_key,
        )
        logger.info(
            "🔍 NAPARI PROCESS: layer_key='%s', component_info=%s",
            route.route_key,
            route.component_info,
        )

    @staticmethod
    def _reconcile_deleted_layers(
        server: NapariDisplayPipelineServerHost,
    ) -> None:
        """Purge every route whose native layer was removed from the viewer."""

        for layer_key in tuple(server.layer_route_state.layers):
            NapariComponentAwareDisplayCoordinator._reconcile_deleted_layer(
                server,
                layer_key,
            )

    @staticmethod
    def _reconcile_deleted_layer(
        server: NapariDisplayPipelineServerHost,
        layer_key: str,
    ) -> None:
        if (
            layer_key in server.layer_route_state.layers
            and server.layer_route_state.layers[layer_key] not in server.viewer.layers
        ):
            num_items = server.component_groups.item_count(layer_key)
            NapariComponentAwareDisplayCoordinator.purge_route(server, layer_key)
            logger.info(
                "🔬 NAPARI PROCESS: Reconciling state — '%s' was deleted from viewer; "
                "purged stale caches (had %d items in component_groups)",
                layer_key,
                num_items,
            )

    @staticmethod
    def purge_route(server: NapariDisplayPipelineServerHost, route_key: str) -> None:
        """The one route-release recipe, for native deletion and explicit retirement."""
        server.layer_route_state.route(route_key).purge()
        server.display_pipeline.purge_display_work(route_key)
        server.component_groups.purge(route_key)
        server.component_values.purge(route_key)
        server.batch_processors.purge(route_key)

    def retire_layers(
        self, server: NapariDisplayPipelineServerHost, request: ViewerWindowLayerRetirementRequest,
    ) -> tuple[str, ...]:
        """Validate the whole observed set before any ordinary native removal."""
        with server.layer_route_state.mutation_boundary():
            viewer = server.require_viewer()
            request.control_deadline().remaining_seconds()
            server.layer_route_state.require_retirement_boundary()
            server.display_pipeline.require_retirement_boundary()
            if server.has_pending_stream_batches():
                raise RuntimeError("Cannot retire layers with accepted intake; settle first.")
            routes = tuple(request.retirement.expected_producers)
            for route, expected in request.retirement.expected_producers.items():
                route_handle = server.layer_route_state.route(route)
                if not route_handle.has_layer():
                    raise ValueError(f"Retirement route {route!r} is not mounted.")
                layer = route_handle.layer()
                if layer not in viewer.layers:
                    raise ValueError(f"Retirement route {route!r} is already deleted.")
                actual = server.component_groups.producer_identities_for(route)
                if actual != frozenset(expected):
                    raise ValueError(f"Retirement producer incarnation changed for {route!r}.")
            viewport = NapariNativeViewportPresentation.for_viewer(viewer)
            presentation = viewport.snapshot() if viewport is not None else None
            request.control_deadline().remaining_seconds()
            for route in routes:
                viewer.layers.remove(server.layer_route_state.route(route).layer())
                self.purge_route(server, route)
            server.display_pipeline.reconcile_mounted_axis_projections(rematerialize=True)
            if viewport is not None:
                viewport.apply(presentation)
            return routes

    @staticmethod
    def _group_for(
        server: NapariDisplayPipelineServerHost,
        layer_key: str,
    ) -> list[NapariStreamLayerItem]:
        """Stage intake on its pending generation, never overwrite mounted facts."""
        if server.replace_layers:
            return []
        pending = server.layer_route_state.route(layer_key).pending_update()
        if pending is not None:
            return list(pending.items)
        return list(server.component_groups.existing_items_for(layer_key) or ())

    def _upsert_item(
        self,
        *,
        data: LayerData,
        route: NapariLayerRoute,
        group: list[NapariStreamLayerItem],
    ) -> None:
        new_item = NapariStreamLayerItem(
            data=data,
            producer=route.producer,
            address=route.item_address,
            image_metadata=route.image_metadata,
            plane_component_domain=route.plane_component_domain,
        )
        existing_index = None
        for index, item in enumerate(group):
            if item.address.same_layer_slot(route.item_address):
                existing_index = index
                break
        if existing_index is None:
            group.append(new_item)
            logger.info(
                "🔬 NAPARI PROCESS: Added %s to component_groups[%s], now has %d items",
                route.item_address.stream_layer_data_type,
                route.route_key,
                len(group),
            )
            return

        old_data_type = group[existing_index].address.stream_layer_data_type
        group[existing_index] = new_item
        logger.info(
            "🔬 NAPARI PROCESS: Replaced %s item in component_groups[%s] at index %d, "
            "total items: %d",
            old_data_type,
            route.route_key,
            existing_index,
            len(group),
        )


_NAPARI_COMPONENT_DISPLAY_COORDINATOR = NapariComponentAwareDisplayCoordinator()
