from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from itertools import product

from openhcs.runtime.viewer.napari_display_settings import NapariSlots
from openhcs.runtime.viewer.viewer_batch_payloads import ViewerComponentAxisSemantics
from openhcs.runtime.viewer.viewer_component_coordinates import ViewerComponentCoordinates
from openhcs.runtime.viewer.viewer_component_domain import (
    ViewerComponentAddressedItem,
    ViewerComponentValueDomain,
)
from openhcs.runtime.viewer.viewer_component_system import ComponentValues
from openhcs.runtime.viewer.viewer_layer_projection_requests import (
    ComponentCoordinate,
    ViewerLayerAxisProjectionRequest,
)
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering


@dataclass(slots=True)
class ViewerRouteComponentValueTracker:
    """Track observed component values for one routed viewer layer."""

    domains: dict[tuple[str, tuple[str, ...]], ViewerComponentValueDomain] = field(
        default_factory=dict
    )

    def update(
        self,
        route_key: str,
        axis_components: Sequence[str],
        layer_items: Sequence[ViewerComponentAddressedItem],
    ) -> None:
        self.domain_for(route_key, axis_components).replace_observed(layer_items)

    def update_component_values(
        self,
        route_key: str,
        axis_components: Sequence[str],
        component_values: ComponentValues,
    ) -> None:
        self.domain_for(route_key, axis_components).observe_component_values(
            component_values
        )

    def declare_component_values(
        self,
        route_key: str,
        axis_components: Sequence[str],
        component_values: ComponentValues,
    ) -> None:
        """Record the exact declared axis domain for one route generation."""

        self.domain_for(route_key, axis_components).declare(component_values)

    def domain_for(
        self,
        route_key: str,
        axis_components: Sequence[str],
    ) -> ViewerComponentValueDomain:
        domain_key = self.domain_key(route_key, axis_components)
        if domain_key not in self.domains:
            self.domains[domain_key] = ViewerComponentValueDomain.for_axes(
                axis_components
            )
        return self.domains[domain_key]

    def values_for(
        self,
        domain_key: tuple[str, tuple[str, ...]],
        axis_components: Sequence[str],
    ) -> ComponentValues:
        if domain_key not in self.domains:
            return {component: [] for component in axis_components}
        return self.domains[domain_key].observed()

    def purge(self, route_key: str) -> None:
        """Remove every component domain owned by one retired route."""

        for domain_key in tuple(self.domains):
            if domain_key[0] == route_key:
                self.domains.pop(domain_key)

    def retain_routes(self, route_keys: frozenset[str]) -> None:
        """Retain declared and observed domains for exactly the mounted routes."""

        for domain_key in tuple(self.domains):
            if domain_key[0] not in route_keys:
                self.domains.pop(domain_key)

    @staticmethod
    def domain_key(
        route_key: str,
        axis_components: Sequence[str],
    ) -> tuple[str, tuple[str, ...]]:
        return (route_key, tuple(axis_components))

    def shared_values_for(
        self,
        axis_components: Sequence[str],
        *,
        replacement_route: str | None = None,
        replacement_domain: ViewerComponentValueDomain | None = None,
        additional_component_values: ComponentValues | None = None,
    ) -> ComponentValues:
        """Derive the viewer-wide coordinate domain from routed domains.

        Route domains remain independently owned so route-local selection keeps
        its exact indices.  The shared domain is only a derived coordinate view:
        equal semantic values must occupy equal viewer coordinates even when the
        values arrived through different stream requests.
        """

        domains = tuple(
            domain
            for key, domain in self.domains.items()
            if key[0] != replacement_route
        )
        if replacement_domain is not None:
            domains += (replacement_domain,)
        return {
            component: sorted(
                {
                    value
                    for domain in domains
                    for value in domain.coordinate_values(component)
                }
                | set((additional_component_values or {}).get(component, ())),
                key=ViewerComponentValueOrdering.key,
            )
            for component in axis_components
        }


class ViewerLayerAxisProjectionRequestBuilder:
    """Build viewer-axis projection requests from component-axis semantics."""

    @staticmethod
    def from_component_axis_semantics(
        *,
        route_key: str,
        component_axis_semantics: ViewerComponentAxisSemantics,
        layer_items: Sequence[ViewerComponentAddressedItem],
        route_value_tracker: ViewerRouteComponentValueTracker,
        aggregate_component_values: ComponentValues,
        geometric_component_values: ComponentValues,
        publish: bool = True,
        viewer_component_values: ComponentValues | None = None,
    ) -> ViewerLayerAxisProjectionRequest:
        axis_components = component_axis_semantics.layout.components_in(
            NapariSlots.Stack
        )
        domain = (
            route_value_tracker.domain_for(route_key, axis_components)
            if publish
            else ViewerComponentValueDomain.for_axes(axis_components)
        )
        domain.replace_observed(layer_items)
        if aggregate_component_values:
            domain.observe_component_values(aggregate_component_values)
        if geometric_component_values:
            domain.observe_component_values(geometric_component_values)
        declared_component_values = component_axis_semantics.required_component_values(
            axis_components
        )
        domain.declare(declared_component_values)
        if viewer_component_values is None:
            viewer_component_values = route_value_tracker.shared_values_for(
                axis_components,
                replacement_route=route_key,
                replacement_domain=domain,
            )
        return ViewerLayerAxisProjectionRequest.from_component_values(
            projected_axis_components=axis_components,
            route_component_coordinates=(
                ViewerLayerAxisProjectionRequestBuilder.route_coordinates(
                    axis_components=axis_components,
                    layer_items=layer_items,
                    aggregate_component_values=aggregate_component_values,
                )
            ),
            route_component_values=domain.observed(),
            viewer_component_values=viewer_component_values,
            declared_component_values=(
                component_axis_semantics.required_component_values(axis_components)
            ),
        )

    @staticmethod
    def route_coordinates(
        *,
        axis_components: Sequence[str],
        layer_items: Sequence[ViewerComponentAddressedItem],
        aggregate_component_values: ComponentValues,
    ) -> tuple[ComponentCoordinate, ...]:
        """Return exact routed coordinates, preserving cross-axis identity."""

        aggregate_components = tuple(
            component
            for component in axis_components
            if component in aggregate_component_values
        )
        aggregate_coordinates = tuple(
            product(
                *(
                    aggregate_component_values[component]
                    for component in aggregate_components
                )
            )
        )
        if not aggregate_coordinates:
            aggregate_coordinates = ((),)

        coordinates: set[ComponentCoordinate] = set()
        for item in layer_items:
            for aggregate_coordinate in aggregate_coordinates:
                components = {
                    **item.address.components,
                    **dict(
                        zip(
                            aggregate_components,
                            aggregate_coordinate,
                            strict=True,
                        )
                    ),
                }
                coordinates.add(
                    ViewerComponentCoordinates.value_tuple(
                        components,
                        axis_components,
                        context="viewer routed item",
                    )
                )
        return tuple(sorted(coordinates, key=ViewerComponentValueOrdering.tuple_key))
