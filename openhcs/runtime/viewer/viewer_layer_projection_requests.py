from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from itertools import product
from typing import TypeAlias

from openhcs.runtime.viewer.napari_display_settings import NapariSlots
from openhcs.runtime.viewer.viewer_batch_payloads import ViewerComponentAxisSemantics
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentCoordinates,
)
from openhcs.runtime.viewer.viewer_component_domain import (
    ViewerComponentAddressedItem,
    ViewerComponentValueDomain,
)
from openhcs.runtime.viewer.viewer_component_system import ComponentValues
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering

ComponentCoordinate: TypeAlias = tuple[ComponentValue, ...]


@dataclass(frozen=True)
class ViewerComponentValueDomainView:
    """Named view over component values used by layer-axis projection."""

    values: ComponentValues
    domain_name: str

    def required_values(self, component: str) -> list[ComponentValue]:
        if component not in self.values:
            raise ValueError(
                f"{self.domain_name} component domain missing '{component}'."
            )
        component_values = self.values[component]
        if len(component_values) == 0:
            raise ValueError(
                f"{self.domain_name} component domain for '{component}' is empty; "
                f"domain={self.values!r}."
            )
        return component_values

    def require_contains(
        self,
        component: str,
        route_values: Sequence[ComponentValue],
        *,
        owner: str,
    ) -> None:
        domain_values = self.required_values(component)
        missing = tuple(value for value in route_values if value not in domain_values)
        if missing:
            raise ValueError(
                f"{owner} component domain for '{component}' does not contain "
                f"route value(s) {missing!r}; domain={domain_values!r}."
            )

    def has_multiple_values(self, component: str) -> bool:
        if component not in self.values:
            return False
        return len(self.values[component]) > 1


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


@dataclass(frozen=True)
class ViewerLayerAxisProjectedComponent:
    """One component axis after route-local projection into viewer coordinates."""

    component: str
    values: list[ComponentValue]
    routed_values: list[ComponentValue]
    axis_offset: int


@dataclass(frozen=True)
class ViewerLayerAxisProjectionStep:
    """Projection decision for one component axis."""

    component: str
    request: ViewerLayerAxisProjectionRequest

    def projected_axis(self) -> ViewerLayerAxisProjectedComponent | None:
        route_values = self.route_domain_values()
        if self.collapses_to_coordinate_singleton(route_values):
            return None
        values, offset = self.project_component_values()
        return ViewerLayerAxisProjectedComponent(
            component=self.component,
            values=values,
            routed_values=list(route_values),
            axis_offset=offset,
        )

    def collapsed_component_values(self) -> list[ComponentValue] | None:
        route_values = self.route_domain_values()
        if not self.collapses_to_coordinate_singleton(route_values):
            return None
        return list(route_values)

    def collapses_to_coordinate_singleton(
        self,
        coordinate_values: Sequence[ComponentValue],
    ) -> bool:
        return len(coordinate_values) == 1 and not (
            self.request.declared_domain.has_multiple_values(self.component)
            or self.request.viewer_domain.has_multiple_values(self.component)
        )

    def route_domain_values(self) -> list[ComponentValue]:
        if not self.request.route_domain.values.get(self.component, []):
            raise ValueError(
                f"route component domain for '{self.component}' is empty; "
                f"route_domain={self.request.route_domain.values!r}; "
                f"declared_domain={self.request.declared_domain.values!r}; "
                f"viewer_domain={self.request.viewer_domain.values!r}."
            )
        route_values = self.request.route_domain.required_values(self.component)
        self.request.declared_domain.require_contains(
            self.component,
            route_values,
            owner="declared",
        )
        self.request.viewer_domain.require_contains(
            self.component,
            route_values,
            owner="viewer",
        )
        return route_values

    def project_component_values(self) -> tuple[list[ComponentValue], int]:
        route_values = self.route_domain_values()
        coordinate_values = self.request.viewer_domain.required_values(self.component)
        route_indices = tuple(
            self.viewer_index(value, coordinate_values) for value in route_values
        )
        start_index = min(route_indices)
        stop_index = max(route_indices) + 1
        return list(coordinate_values[start_index:stop_index]), start_index

    def viewer_index(
        self,
        value: ComponentValue,
        viewer_values: Sequence[ComponentValue],
    ) -> int:
        try:
            return list(viewer_values).index(value)
        except ValueError as error:
            raise ValueError(
                f"Route component value {value!r} for '{self.component}' is absent "
                f"from viewer domain {list(viewer_values)!r}."
            ) from error


@dataclass(frozen=True)
class ViewerLayerAxisProjectionRequest:
    """Typed domain bundle for projecting layer-local axes into viewer axes."""

    requested_components: tuple[str, ...]
    route_component_coordinates: tuple[ComponentCoordinate, ...]
    route_domain: ViewerComponentValueDomainView
    viewer_domain: ViewerComponentValueDomainView
    declared_domain: ViewerComponentValueDomainView

    @classmethod
    def from_component_values(
        cls,
        *,
        projected_axis_components: Sequence[str],
        route_component_coordinates: Sequence[Sequence[ComponentValue]] = (),
        route_component_values: ComponentValues,
        viewer_component_values: ComponentValues,
        declared_component_values: ComponentValues,
    ) -> ViewerLayerAxisProjectionRequest:
        return cls(
            requested_components=tuple(projected_axis_components),
            route_component_coordinates=tuple(
                tuple(coordinate) for coordinate in route_component_coordinates
            ),
            route_domain=ViewerComponentValueDomainView(
                route_component_values,
                "route",
            ),
            viewer_domain=ViewerComponentValueDomainView(
                viewer_component_values,
                "viewer",
            ),
            declared_domain=ViewerComponentValueDomainView(
                declared_component_values,
                "declared",
            ),
        )

    def projection_steps(self) -> tuple[ViewerLayerAxisProjectionStep, ...]:
        return tuple(
            ViewerLayerAxisProjectionStep(
                component=component,
                request=self,
            )
            for component in self.requested_components
        )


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
