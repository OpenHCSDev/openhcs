from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from itertools import product
from typing import TypeAlias

from openhcs.runtime.viewer.napari_display_settings import NapariSlots
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentCoordinates,
)
from openhcs.runtime.viewer.viewer_component_domain import (
    ViewerComponentAddressedItem,
    ViewerComponentAxisSemantics,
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
class ViewerLayerAxisProjection:
    """Route-local component axes projected into a shared viewer coordinate domain."""

    projected_axis_components: tuple[str, ...]
    component_values: ComponentValues
    routed_component_values: ComponentValues
    axis_offsets: tuple[int, ...]
    scalar_component_values: ComponentValues = field(default_factory=dict)
    routed_component_coordinates: tuple[ComponentCoordinate, ...] = field(
        default_factory=tuple
    )

    def axis_shape(self) -> tuple[int, ...]:
        """Return the viewer-domain stack shape for projected component axes."""
        return tuple(
            len(self.component_values[component])
            for component in self.projected_axis_components
        )

    def coordinate_index(
        self,
        components: Mapping[str, ComponentValue],
        *,
        context: str,
    ) -> tuple[int, ...]:
        """Return the projected viewer coordinate for one component address."""
        self.require_matching_scalar_components(components, context=context)
        return tuple(
            ViewerComponentCoordinates.index(
                components=components,
                component_values=self.component_values,
                component=component,
                context=context,
            )
            for component in self.projected_axis_components
        )

    def invalid_missing_indices(
        self,
        items: Sequence[ViewerComponentAddressedItem],
    ) -> tuple[tuple[int, ...], ...]:
        """Return route-local projected coordinates without payloads."""
        expected_indices = self.expected_indices()
        occupied_indices = {
            self.coordinate_index(item.address.components, context="viewer item")
            for item in items
        }
        return tuple(sorted(expected_indices - occupied_indices))

    def expected_indices(self) -> set[tuple[int, ...]]:
        """Return viewer coordinates backed by routed payload identities."""
        if not self.projected_axis_components:
            return {()}
        return {
            tuple(
                ViewerComponentCoordinates.value_index(
                    value=value,
                    component_values=self.component_values,
                    component=component,
                    context="viewer routed coordinate",
                )
                for component, value in zip(
                    self.projected_axis_components,
                    coordinate,
                    strict=True,
                )
            )
            for coordinate in self.routed_component_coordinates
        }

    def require_matching_scalar_components(
        self,
        components: Mapping[str, ComponentValue],
        *,
        context: str,
    ) -> None:
        """Validate component values collapsed out of the viewer axis projection."""
        for component, values in self.scalar_component_values.items():
            if len(values) != 1:
                raise ValueError(
                    f"Collapsed component {component!r} must have one value, "
                    f"got {values!r}."
                )
            value = ViewerComponentCoordinates.required_value(
                components,
                component,
                context=context,
            )
            if value != values[0]:
                raise ValueError(
                    f"{context} for collapsed component {component!r} has "
                    f"value {value!r}; expected {values[0]!r}."
                )

    def axis_offset(self, axis_index: int) -> int:
        """Return the viewer-domain offset for a projected axis."""
        if axis_index >= len(self.axis_offsets):
            return 0
        return self.axis_offsets[axis_index]

    def translate(self, payload_axis_labels: tuple[str, ...] = ()) -> tuple[float, ...]:
        return tuple(
            [
                *(float(offset) for offset in self.axis_offsets),
                *(0.0 for _ in payload_axis_labels),
                0.0,
                0.0,
            ]
        )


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


class ViewerLayerAxisProjector:
    """Project route component values into the current viewer axis domain."""

    def project(
        self,
        request: ViewerLayerAxisProjectionRequest,
    ) -> ViewerLayerAxisProjection:
        steps = request.projection_steps()
        projected_axes = tuple(
            projected_axis
            for step in steps
            if (projected_axis := step.projected_axis()) is not None
        )
        scalar_component_values = {
            step.component: values
            for step in steps
            if (values := step.collapsed_component_values()) is not None
        }

        return ViewerLayerAxisProjection(
            projected_axis_components=tuple(axis.component for axis in projected_axes),
            component_values={axis.component: axis.values for axis in projected_axes},
            routed_component_values={
                axis.component: axis.routed_values for axis in projected_axes
            },
            routed_component_coordinates=tuple(
                dict.fromkeys(
                    tuple(
                        coordinate[request.requested_components.index(axis.component)]
                        for axis in projected_axes
                    )
                    for coordinate in request.route_component_coordinates
                )
            ),
            axis_offsets=tuple(axis.axis_offset for axis in projected_axes),
            scalar_component_values=scalar_component_values,
        )


class ViewerDimensionValues:
    """Collect and index tuple-valued dimensions for viewer coordinate systems."""

    @classmethod
    def collect_from_payloads(
        cls,
        items: Sequence[Mapping[str, ComponentValue | Mapping[str, ComponentValue]]],
        components: Sequence[str],
    ) -> list[tuple]:
        if not components:
            return [()]

        values = {cls.value_tuple(cls.metadata(item), components) for item in items}
        return sorted(values, key=ViewerComponentValueOrdering.tuple_key)

    @staticmethod
    def merge(
        stored_values: Sequence[tuple], new_values: Sequence[tuple]
    ) -> list[tuple]:
        return sorted(
            set(stored_values) | set(new_values),
            key=ViewerComponentValueOrdering.tuple_key,
        )

    @staticmethod
    def metadata(
        item: Mapping[str, ComponentValue | Mapping[str, ComponentValue]],
    ) -> Mapping[str, ComponentValue]:
        metadata = item["metadata"]
        if not isinstance(metadata, Mapping):
            raise TypeError("Viewer payload metadata must be a mapping.")
        return metadata

    @staticmethod
    def value_tuple(
        metadata: Mapping[str, ComponentValue],
        components: Sequence[str],
    ) -> tuple:
        return ViewerComponentCoordinates.value_tuple(
            metadata,
            components,
            context="Viewer dimension metadata",
        )

    @classmethod
    def index(
        cls,
        metadata: Mapping[str, ComponentValue],
        components: Sequence[str],
        dimension_values: Sequence[tuple],
    ) -> int:
        key = cls.value_tuple(metadata, components)
        try:
            return list(dimension_values).index(key)
        except ValueError as error:
            raise ValueError(
                "Viewer dimension metadata tuple "
                f"{key!r} is outside axis domain {list(dimension_values)!r}."
            ) from error
