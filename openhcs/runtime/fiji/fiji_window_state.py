from __future__ import annotations

import logging
from collections.abc import Sequence
from dataclasses import dataclass

from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from polystore.streaming.receivers.core import GroupedWindowItems

from openhcs.runtime.fiji.fiji_payload_plane_expander import FijiPayloadLocalPlaneExpander
from openhcs.runtime.fiji.fiji_wire_models import (
    FijiDimensionStorage,
    FijiFixedLabels,
    FijiHyperstackCoordinateComponents,
    FijiHyperstackCoordinates,
)
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiDisplayItemContext,
    FijiImagePayload,
    FijiWireItem,
)
from openhcs.runtime.viewer.fiji_display_settings import FijiSlots


logger = logging.getLogger(__name__)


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
        projection = layout.group_window_payload_providers(
            projected_items,
            window_slot=FijiSlots.Window,
        )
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

    def group_id(self, owner: FijiWindowRegistry) -> int:
        """Return or allocate this window's ROI group identifier."""
        if self.roi_group_id is None:
            self.roi_group_id = owner.allocate_group_id()
        return self.roi_group_id

    def store_dimensions(self, coordinates: FijiHyperstackCoordinates) -> None:
        self.dimension_storage = coordinates.storage()

    def store_fixed_labels(
        self,
        fixed_labels: Sequence[tuple[str, ComponentValue]],
    ) -> None:
        self.fixed_labels = tuple(fixed_labels)

    def image_list(self) -> list[FijiImagePayload]:
        return list(self.images)

    def replace_images(self, images: Sequence[FijiImagePayload]) -> None:
        self.images = list(images)

    def store_hyperstack(
        self,
        image_plus,
        images: Sequence[FijiImagePayload],
    ) -> None:
        if self.image_plus is not None and self.image_plus is not image_plus:
            self.close_hyperstack()
        self.image_plus = image_plus
        self.images = list(images)

    def resolve_coordinates(
        self,
        current_coordinates: FijiHyperstackCoordinates,
    ) -> FijiWindowCoordinateResolution:
        if self.dimension_storage is None:
            return FijiWindowCoordinateResolution(current_coordinates)
        return HasStoredDimensionsFijiWindowCoordinateResolution(
            current_coordinates.merge_storage(self.dimension_storage),
            self.dimension_storage,
        )


@dataclass(frozen=True, slots=True)
class FijiWindowSlot:
    """Bind one Fiji window key to its owning FijiWindowRegistry."""

    registry: FijiWindowRegistry
    window_key: str

    def state(self) -> FijiWindowState:
        if self.window_key not in self.registry._states:
            self.registry._states[self.window_key] = FijiWindowState(self.window_key)
        return self.registry._states[self.window_key]

    def fixed_labels(self) -> FijiFixedLabels:
        state = self.registry._states.get(self.window_key)
        if state is None:
            return ()
        return state.fixed_labels

    def open_hyperstack(self):
        state = self.registry._states.get(self.window_key)
        if state is None or not state.has_hyperstack():
            return None
        if state.is_visible():
            return state.image_plus
        self.remove(close_hyperstack=False)
        return None

    def remove(self, *, close_hyperstack: bool = True) -> None:
        state = self.registry._states.pop(self.window_key, None)
        if state is not None and close_hyperstack:
            state.close_hyperstack()


class FijiWindowRegistry:
    """Own Fiji window state and keep window-scoped identities consistent."""

    def __init__(self) -> None:
        self._states: dict[str, FijiWindowState] = {}
        self._next_group_id = 1

    def __getitem__(self, window_key: str) -> FijiWindowSlot:
        return FijiWindowSlot(self, window_key)

    def allocate_group_id(self) -> int:
        group_id = self._next_group_id
        self._next_group_id += 1
        return group_id

    def count_with_dimensions(self) -> int:
        return sum(state.for_state_count_with_dimensions() for state in self._states.values())

    def clear_dimensions_and_labels(self) -> None:
        for state in self._states.values():
            state.dimension_storage = None
            state.fixed_labels = ()
