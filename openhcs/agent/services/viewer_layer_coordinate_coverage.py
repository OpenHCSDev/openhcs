from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import product

from python_introspect import JsonObject, JsonValue

from openhcs.agent.dto.viewer import ViewerWindowLayerState
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentValueParser,
)
from openhcs.runtime.viewer.viewer_component_system import ComponentValues
from openhcs.runtime.viewer.viewer_layer_projection import ViewerLayerAxisProjection
from openhcs.runtime.viewer.viewer_payload_summary import ViewerPayloadSummary

ComponentIndex = tuple[int, ...]


ComponentIndexSet = set[ComponentIndex]


@dataclass(frozen=True, slots=True)
class ViewerPayloadComponentProjection:
    """Viewer payload component values prepared for axis-coordinate projection."""

    components: Mapping[str, ComponentValue]
    aggregate_values: Mapping[str, tuple[ComponentValue, ...]]

    @classmethod
    def from_summary(
        cls,
        payload_summary: ViewerPayloadSummary,
    ) -> ViewerPayloadComponentProjection:
        return cls(
            components=payload_summary.coordinate_components(),
            aggregate_values=payload_summary.aggregate_values,
        )

    def projected_values(self, component: str) -> tuple[ComponentValue, ...]:
        if component in self.aggregate_values:
            return self.aggregate_values[component]
        if component not in self.components:
            raise ValueError(
                f"Viewer payload summary missing stack component {component!r}."
            )
        return (self.components[component],)

    def coordinate_components(
        self,
        *,
        projected_axis_components: Sequence[str],
        coordinate_values: Sequence[ComponentValue],
    ) -> dict[str, ComponentValue]:
        return {
            **self.components,
            **dict(
                zip(
                    projected_axis_components,
                    coordinate_values,
                    strict=True,
                )
            ),
        }


@dataclass(frozen=True, slots=True)
class ViewerLayerPayloadCoordinateSet:
    """Payload coordinates projected through the shared viewer-axis projection."""

    indices: tuple[ComponentIndex, ...]
    invalid_payload_count: int

    @property
    def unique_indices(self) -> ComponentIndexSet:
        return set(self.indices)

    @property
    def duplicate_count(self) -> int:
        return len(self.indices) - len(self.unique_indices)

    @classmethod
    def from_layer_projection(
        cls,
        *,
        projection: ViewerLayerAxisProjection,
        payload_summaries: Sequence[ViewerPayloadSummary],
    ) -> ViewerLayerPayloadCoordinateSet:
        indices: list[ComponentIndex] = []
        invalid_payload_count = 0
        for payload_summary in payload_summaries:
            try:
                indices.extend(cls._payload_indices(projection, payload_summary))
            except (TypeError, ValueError):
                invalid_payload_count += 1
        return cls(
            indices=tuple(indices),
            invalid_payload_count=invalid_payload_count,
        )

    @classmethod
    def _payload_indices(
        cls,
        projection: ViewerLayerAxisProjection,
        payload_summary: JsonObject,
    ) -> tuple[ComponentIndex, ...]:
        payload_projection = ViewerPayloadComponentProjection.from_summary(
            payload_summary
        )
        return tuple(
            projection.coordinate_index(
                payload_projection.coordinate_components(
                    projected_axis_components=projection.projected_axis_components,
                    coordinate_values=coordinate_values,
                ),
                context="viewer payload summary",
            )
            for coordinate_values in cls._payload_coordinates(
                projection.projected_axis_components,
                payload_projection,
            )
        )

    @staticmethod
    def _payload_coordinates(
        projected_axis_components: Sequence[str],
        payload_projection: ViewerPayloadComponentProjection,
    ) -> tuple[tuple[ComponentValue, ...], ...]:
        projected_values = tuple(
            payload_projection.projected_values(component)
            for component in projected_axis_components
        )
        return tuple(product(*projected_values))


@dataclass(frozen=True, slots=True)
class ViewerLayerValidationProjection:
    """Viewer-state layer axes converted into the common projection contract."""

    projection: ViewerLayerAxisProjection

    @property
    def viewer_coordinate_count(self) -> int:
        if not self.projection.projected_axis_components:
            return 1
        count = 1
        for axis_size in self.projection.axis_shape():
            count *= axis_size
        return count

    @property
    def expected_indices(self) -> ComponentIndexSet:
        return self.projection.expected_indices()

    @classmethod
    def from_layer(
        cls,
        layer: ViewerWindowLayerState,
    ) -> ViewerLayerValidationProjection:
        return cls(
            projection=ViewerLayerAxisProjection(
                projected_axis_components=layer.stack_axes,
                component_values=cls._component_values(
                    layer.axis_component_values,
                    layer.stack_axes,
                    context="viewer layer axis domains",
                ),
                routed_component_values=cls._component_values(
                    layer.routed_component_values,
                    layer.stack_axes,
                    context="viewer layer routed domains",
                ),
                routed_component_coordinates=layer.routed_component_coordinates,
                axis_offsets=layer.axis_offsets,
            )
        )

    @staticmethod
    def _component_values(
        payload: Mapping[str, JsonValue],
        components: Sequence[str],
        *,
        context: str,
    ) -> ComponentValues:
        component_values: ComponentValues = {}
        for component in components:
            if component not in payload:
                raise ValueError(f"{context} missing component {component!r}.")
            values = payload[component]
            if isinstance(values, str) or not isinstance(values, Sequence):
                raise TypeError(
                    f"{context} component {component!r} must be a sequence."
                )
            if not values:
                raise ValueError(f"{context} component {component!r} is empty.")
            component_values[component] = [
                ViewerComponentValueParser.parse(
                    value,
                    context=f"{context} component {component!r}",
                )
                for value in values
            ]
        return component_values


@dataclass(frozen=True, slots=True)
class ViewerLayerCoordinateCoverage:
    """Concrete stack-coordinate coverage for one viewer layer."""

    viewer_coordinate_count: int
    expected_coordinate_count: int
    payload_coordinate_count: int
    missing_payload_coordinate_count: int
    duplicate_payload_coordinate_count: int
    payload_without_coordinate_count: int

    @property
    def coordinate_gap_count(self) -> int:
        if self.viewer_coordinate_count <= self.expected_coordinate_count:
            return 0
        return self.viewer_coordinate_count - self.expected_coordinate_count

    @property
    def valid(self) -> bool:
        return (
            self.missing_payload_coordinate_count == 0
            and self.duplicate_payload_coordinate_count == 0
            and self.payload_without_coordinate_count == 0
        )

    @classmethod
    def from_layer(
        cls,
        layer: ViewerWindowLayerState,
    ) -> ViewerLayerCoordinateCoverage:
        projection = ViewerLayerValidationProjection.from_layer(layer)
        expected_indices = projection.expected_indices
        payload_coordinates = ViewerLayerPayloadCoordinateSet.from_layer_projection(
            projection=projection.projection,
            payload_summaries=layer.payload_summaries,
        )
        return cls(
            viewer_coordinate_count=projection.viewer_coordinate_count,
            expected_coordinate_count=len(expected_indices),
            payload_coordinate_count=len(payload_coordinates.unique_indices),
            missing_payload_coordinate_count=len(
                expected_indices - payload_coordinates.unique_indices
            ),
            duplicate_payload_coordinate_count=payload_coordinates.duplicate_count,
            payload_without_coordinate_count=(
                payload_coordinates.invalid_payload_count
            ),
        )
