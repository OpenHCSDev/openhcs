from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field

from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentCoordinates,
)
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentAddressedItem
from openhcs.runtime.viewer.viewer_component_system import ComponentValues
from openhcs.runtime.viewer.viewer_layer_projection_requests import (
    ComponentCoordinate,
    ViewerLayerAxisProjectionRequest,
)
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering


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
