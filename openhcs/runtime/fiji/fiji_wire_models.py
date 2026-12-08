from __future__ import annotations

import logging
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import TypeAlias

from polystore.streaming.receivers.core import GroupedWindowItems

from openhcs.runtime.fiji.fiji_batch_settlement import FijiPayloadLocalPlaneExpander
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiDisplayItemContext,
    FijiImagePayload,
    FijiWireItem,
)
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentAxisSemantics
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentNameMetadata
from openhcs.runtime.viewer.viewer_layer_projection import ViewerDimensionValues
from openhcs.runtime.viewer.viewer_payload_summary import ViewerComponentValueOrdering
from openhcs.runtime.viewer.viewer_component_coordinates import ComponentValue
from openhcs.runtime.viewer.viewer_display import FijiSlots


FijiDimensionComponents: TypeAlias = list[str]


FijiDimensionValues: TypeAlias = list[tuple]


FijiCoordinateKey: TypeAlias = tuple[tuple, tuple, tuple]


FijiFixedLabels: TypeAlias = tuple[tuple[str, ComponentValue], ...]


@dataclass(frozen=True)
class FijiDimensionStorage:
    """Stored ImageJ C/Z/T domains for one Fiji window."""

    c: FijiDimensionValues
    z: FijiDimensionValues
    t: FijiDimensionValues


@dataclass(frozen=True)
class FijiDimensionAxis:
    """One ImageJ hyperstack axis backed by one or more OpenHCS components."""

    name: str
    components: FijiDimensionComponents
    values: FijiDimensionValues

    @classmethod
    def collect(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        items: Sequence[FijiWireItem],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(item.metadata, components)
            for item in items
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    @classmethod
    def collect_from_images(
        cls,
        *,
        name: str,
        components: FijiDimensionComponents,
        images: Sequence[FijiImagePayload],
    ) -> FijiDimensionAxis:
        if not components:
            return cls(name=name, components=components, values=[()])
        values = {
            ViewerDimensionValues.value_tuple(image.metadata, components)
            for image in images
        }
        return cls(
            name=name,
            components=components,
            values=sorted(values, key=ViewerComponentValueOrdering.tuple_key),
        )

    def with_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return FijiDimensionAxis(
            name=self.name,
            components=self.components,
            values=values,
        )

    def merge_values(self, values: FijiDimensionValues) -> FijiDimensionAxis:
        return self.with_values(
            ViewerDimensionValues.merge(
                self.values,
                values,
            )
        )

    def value_tuple(self, metadata: Mapping[str, ComponentValue]) -> tuple:
        return ViewerDimensionValues.value_tuple(metadata, self.components)

    def index(self, metadata: Mapping[str, ComponentValue]) -> int:
        return ViewerDimensionValues.index(
            metadata,
            self.components,
            self.values,
        )

    def label_for_value(
        self,
        axis_value: Sequence[ComponentValue],
        component_names_metadata: ViewerComponentNameMetadata,
        *,
        fallback_label: str,
    ) -> str:
        labels = component_names_metadata.compact_tuple_labels(
            self.components,
            axis_value,
            context=f"Fiji {self.name!r} axis",
        )
        if labels:
            return " | ".join(labels)
        return fallback_label

    def labels_for_position(
        self,
        one_based_position: int,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> list[str]:
        if not self.components or not self.values:
            return []
        if one_based_position <= 0 or one_based_position > len(self.values):
            return []
        return component_names_metadata.compact_tuple_labels(
            self.components,
            self.values[one_based_position - 1],
            context=f"Fiji {self.name!r} axis",
        )


@dataclass(frozen=True)
class FijiHyperstackCoordinates:
    """Complete ImageJ C/Z/T coordinate domain for one Fiji window."""

    c: FijiDimensionAxis
    z: FijiDimensionAxis
    t: FijiDimensionAxis

    def axes(self) -> tuple[FijiDimensionAxis, FijiDimensionAxis, FijiDimensionAxis]:
        """The hyperstack dimensions in ImageJ's C, Z, T order."""

        return (self.c, self.z, self.t)

    def merge_storage(
        self,
        stored: FijiDimensionStorage,
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=self.c.merge_values(stored.c),
            z=self.z.merge_values(stored.z),
            t=self.t.merge_values(stored.t),
        )

    def storage(self) -> FijiDimensionStorage:
        return FijiDimensionStorage(
            c=self.c.values,
            z=self.z.values,
            t=self.t.values,
        )

    def dimensions(self) -> tuple[int, int, int]:
        return tuple(len(axis.values) for axis in self.axes())

    def key(self, metadata: Mapping[str, ComponentValue]) -> FijiCoordinateKey:
        return tuple(axis.value_tuple(metadata) for axis in self.axes())

    def imagej_position(
        self,
        metadata: Mapping[str, ComponentValue],
    ) -> tuple[int, int, int]:
        return tuple(axis.index(metadata) + 1 for axis in self.axes())

    def stack_index(self, key: FijiCoordinateKey) -> int:
        """Return the 1-based ImageJ stack position for a C/Z/T key."""
        c_key, z_key, t_key = key
        c_idx = self.c.values.index(c_key)
        z_idx = self.z.values.index(z_key)
        t_idx = self.t.values.index(t_key)
        n_channels, n_slices, _ = self.dimensions()
        return (t_idx * n_slices * n_channels) + (z_idx * n_channels) + c_idx + 1

    def contains_axis_values(self, key: FijiCoordinateKey) -> bool:
        return all(
            axis_key in axis.values
            for axis_key, axis in zip(key, self.axes(), strict=True)
        )

    def label_text_for_position(
        self,
        *,
        imp,
        component_names_metadata: ViewerComponentNameMetadata,
        fixed_labels: FijiFixedLabels,
    ) -> str | None:
        labels = [
            component_names_metadata.compact_label(component, value)
            for component, value in fixed_labels
        ]
        labels.extend(
            self.c.labels_for_position(
                imp.getChannel(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.z.labels_for_position(
                imp.getSlice(),
                component_names_metadata,
            )
        )
        labels.extend(
            self.t.labels_for_position(
                imp.getFrame(),
                component_names_metadata,
            )
        )
        if not labels:
            return None
        return " | ".join(labels)

logger = logging.getLogger(__name__)


FijiDisplayRange: TypeAlias = tuple[float, float]


FijiDisplayRanges: TypeAlias = list[FijiDisplayRange]


@dataclass(frozen=True)
class FijiHyperstackCoordinateComponents:
    """OpenHCS components assigned to ImageJ C/Z/T dimensions."""

    c: FijiDimensionComponents
    z: FijiDimensionComponents
    t: FijiDimensionComponents

    def collect(self, items: Sequence[FijiWireItem]) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect(
                name="c",
                components=self.c,
                items=items,
            ),
            z=FijiDimensionAxis.collect(
                name="z",
                components=self.z,
                items=items,
            ),
            t=FijiDimensionAxis.collect(
                name="t",
                components=self.t,
                items=items,
            ),
        )

    def collect_images(
        self,
        images: Sequence[FijiImagePayload],
    ) -> FijiHyperstackCoordinates:
        return FijiHyperstackCoordinates(
            c=FijiDimensionAxis.collect_from_images(
                name="c",
                components=self.c,
                images=images,
            ),
            z=FijiDimensionAxis.collect_from_images(
                name="z",
                components=self.z,
                images=images,
            ),
            t=FijiDimensionAxis.collect_from_images(
                name="t",
                components=self.t,
                images=images,
            ),
        )


@dataclass(frozen=True)
class FijiWindowProcessingRequest(FijiDisplayItemContext):
    """Inputs for processing one Fiji window projection."""

    window_key: str
    projection: FijiWindowItemProjection

    @property
    def items(self) -> list[FijiWireItem]:
        return self.projection.windows[self.window_key]

    @property
    def coordinate_components(self) -> FijiHyperstackCoordinateComponents:
        return self.projection.coordinate_components

    @property
    def fixed_labels(self) -> FijiFixedLabels:
        return self.projection.fixed_window_labels[self.window_key]


@dataclass(frozen=True)
class FijiWindowItemProjection(GroupedWindowItems[FijiWireItem]):
    """Fiji-owned bridge from component layout to windowed item processing."""

    coordinate_components: FijiHyperstackCoordinateComponents
    component_value_counts: tuple[tuple[str, int], ...]

    @classmethod
    def from_items(
        cls,
        items: Sequence[FijiWireItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> FijiWindowItemProjection:
        projected_items = FijiPayloadLocalPlaneExpander(
            component_axis_semantics.layout.declared_axes
        ).expand_items(items)
        layout = component_axis_semantics.layout
        projection = layout.group_window_payload_providers(projected_items)
        return cls(
            window_components=projection.window_components,
            coordinate_components=FijiHyperstackCoordinateComponents(
                c=layout.components_in(FijiSlots.HyperstackChannel),
                z=layout.components_in(FijiSlots.HyperstackSlice),
                t=layout.components_in(FijiSlots.HyperstackFrame),
            ),
            windows=projection.windows,
            fixed_window_labels=projection.fixed_window_labels,
            component_value_counts=component_axis_semantics.component_value_counts(
                component_axis_semantics.layout.component_order
            ),
        )

    def log_summary(self) -> None:
        logger.info(
            "🔍 FIJI SERVER: Component cardinality: %s",
            list(self.component_value_counts),
        )
        logger.info("🗂️  FIJI SERVER: Dimension mapping:")
        logger.info("  WINDOW: %s", self.window_components)
        logger.info("  CHANNEL: %s", self.coordinate_components.c)
        logger.info("  SLICE: %s", self.coordinate_components.z)
        logger.info("  FRAME: %s", self.coordinate_components.t)


@dataclass(frozen=True)
class FijiWindowCoordinateResolution:
    """Coordinate domain resolved against stored per-window dimensions."""

    coordinates: FijiHyperstackCoordinates
    stored: FijiDimensionStorage | None = None

    @property
    def has_stored_dimensions(self) -> bool:
        return False

    def expanded_dimensions(self) -> bool:
        if self.stored is None:
            return False
        return (
            len(self.coordinates.c.values) > len(self.stored.c)
            or len(self.coordinates.z.values)
            > len(self.stored.z)
            or len(self.coordinates.t.values) > len(self.stored.t)
        )

    def when_has_stored_dimensions(self, request, coordinates, logger) -> None:
        """Handle has_stored_dimensions branch on FijiWindowCoordinateResolution."""
        logger.info(f"🔬 FIJI SERVER: First batch for window '{request.window_key}': {len(coordinates.c.values)}C x {len(coordinates.z.values)}Z x {len(coordinates.t.values)}T")


@dataclass(frozen=True)
class HasStoredDimensionsFijiWindowCoordinateResolution(FijiWindowCoordinateResolution):
    """FijiWindowCoordinateResolution subtype where has_stored_dimensions holds."""

    @property
    def has_stored_dimensions(self) -> bool:
        return True

    def when_has_stored_dimensions(self, request, coordinates, logger) -> None:
        stored = self.stored
        if self.expanded_dimensions():
            logger.info(f"🔬 FIJI SERVER: Expanded dimensions for window '{request.window_key}': {len(stored.c)}→{len(coordinates.c.values)}C, {len(stored.z)}→{len(coordinates.z.values)}Z, {len(stored.t)}→{len(coordinates.t.values)}T")
        else:
            logger.info(f"🔬 FIJI SERVER: Reusing stored dimension values for window '{request.window_key}'")


class FijiWindowState:
    """Mutable state for one Fiji window/hyperstack identity."""

    __slots__ = (
        "dimension_storage",
        "fixed_labels",
        "image_plus",
        "images",
        "roi_group_id",
        "window_key",
    )

    def __init__(
        self,
        window_key: str,
        image_plus=None,
        images: Sequence[FijiImagePayload] = (),
    ) -> None:
        self.window_key = window_key
        self.image_plus = image_plus
        self.images = list(images)
        self.dimension_storage: FijiDimensionStorage | None = None
        self.fixed_labels: FijiFixedLabels = ()
        self.roi_group_id: int | None = None

    def has_hyperstack(self) -> bool:
        return self.image_plus is not None

    def is_visible(self) -> bool:
        if self.image_plus is None:
            return False
        try:
            window = self.image_plus.getWindow()
            return window is not None and window.isVisible()
        except (RuntimeError, OSError, TypeError, ValueError):
            return False

    def close_hyperstack(self) -> None:
        if self.image_plus is None:
            return
        try:
            self.image_plus.close()
        except (RuntimeError, OSError, TypeError, ValueError):
            pass
        self.image_plus = None

    def for_state_count_with_dimensions(self):
        """Handle state presence for FijiWindowRegistry.count_with_dimensions."""
        if self.dimension_storage is not None:
            return 1
        return 0

    def for_state_group_id(self, owner: FijiWindowRegistry) -> None:
        """Handle state presence for FijiWindowRegistry.group_id."""
        if self.roi_group_id is None:
            self.roi_group_id = owner._next_group_id
            owner._next_group_id += 1

    def for_state_store_hyperstack(self, image_plus) -> None:
        """Handle state presence for FijiWindowRegistry.store_hyperstack."""
        if self.image_plus is not None and self.image_plus is not image_plus:
            self.close_hyperstack()

    def for_state_resolve_coordinates(self, current_coordinates: FijiHyperstackCoordinates) -> FijiWindowCoordinateResolution:
        """Handle state presence for FijiWindowRegistry.resolve_coordinates."""
        if self.dimension_storage is None:
            return FijiWindowCoordinateResolution(current_coordinates)
        return HasStoredDimensionsFijiWindowCoordinateResolution(current_coordinates.merge_storage(self.dimension_storage), self.dimension_storage)


class FijiWindowRegistry:
    """Own Fiji window state and keep window-scoped identities consistent."""

    def __init__(self) -> None:
        self._states: dict[str, FijiWindowState] = {}
        self._next_group_id = 1

    def state_for(self, window_key: str) -> FijiWindowState:
        if window_key not in self._states:
            self._states[window_key] = FijiWindowState(window_key)
        return self._states[window_key]

    def count_with_dimensions(self) -> int:
        return sum(state.for_state_count_with_dimensions() for state in self._states.values())

    def clear_dimensions_and_labels(self) -> None:
        for state in self._states.values():
            state.dimension_storage = None
            state.fixed_labels = ()

    def resolve_coordinates(
        self,
        window_key: str,
        current_coordinates: FijiHyperstackCoordinates,
    ) -> FijiWindowCoordinateResolution:
        state = self._states.get(window_key)
        if state is None:
            return FijiWindowCoordinateResolution(current_coordinates)
        return state.for_state_resolve_coordinates(current_coordinates)

    def store_dimensions(
        self,
        window_key: str,
        coordinates: FijiHyperstackCoordinates,
    ) -> None:
        self.state_for(window_key).dimension_storage = coordinates.storage()

    def store_fixed_labels(
        self,
        window_key: str,
        fixed_labels: Sequence[tuple[str, ComponentValue]],
    ) -> None:
        self.state_for(window_key).fixed_labels = tuple(fixed_labels)

    def fixed_labels(self, window_key: str) -> FijiFixedLabels:
        state = self._states.get(window_key)
        if state is None:
            return ()
        return state.fixed_labels

    def open_hyperstack(self, window_key: str):
        state = self._states.get(window_key)
        if state is None or not state.has_hyperstack():
            return None
        if state.is_visible():
            return state.image_plus
        self.remove(window_key, close_hyperstack=False)
        return None

    def images(self, window_key: str) -> list[FijiImagePayload]:
        return list(self.state_for(window_key).images)

    def replace_images(
        self,
        window_key: str,
        images: Sequence[FijiImagePayload],
    ) -> None:
        self.state_for(window_key).images = list(images)

    def store_hyperstack(
        self,
        window_key: str,
        image_plus,
        images: Sequence[FijiImagePayload],
    ) -> None:
        state = self.state_for(window_key)
        state.for_state_store_hyperstack(image_plus)
        state.image_plus = image_plus
        state.images = list(images)

    def remove(self, window_key: str, *, close_hyperstack: bool = True) -> None:
        state = self._states.pop(window_key, None)
        if state is not None and close_hyperstack:
            state.close_hyperstack()

    def group_id(self, window_key: str) -> int:
        state = self.state_for(window_key)
        state.for_state_group_id(self)
        return state.roi_group_id
