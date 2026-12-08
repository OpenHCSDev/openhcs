"""Shared Napari streaming handler axis declarations."""

from __future__ import annotations

import colorsys
import logging
import threading
import weakref
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence, Sized
from contextlib import contextmanager
from dataclasses import dataclass, field
from enum import Enum
from typing import TYPE_CHECKING, ClassVar, TypeAlias

import numpy as np
from napari.layers.shapes._shapes_constants import ShapeType
from napari.utils.transforms import Affine
from openhcs._presence import OptionalPresence
from polystore.streaming.identity import StreamProducerIdentity
from polystore.streaming_constants import StreamingDataType
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.axes.axis_declarations import StackAxis
from openhcs.core.artifacts.relations import ObjectArtifactSubjectBinding
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentMap,
    ComponentValue,
    ViewerComponentCoordinates,
)
from openhcs.runtime.viewer.viewer_display import NapariDisplaySettings, NapariSlots
from openhcs.core.io.roi_source_metadata import ROIArchiveSourceMetadata, ROIPlaneMetadata
from openhcs.core.payload.runtime_image_values import (
    ImagePayloadMetadata,
)
from openhcs.core.source.common_runtime_value import CommonRuntimeValue
from openhcs.runtime.viewer.viewer_component_system import (
    ComponentValues,
    ViewerComponentAxisSemantics,
    ViewerComponentLayout,
    ViewerComponentValueDomainPayload,
    ViewerRouteComponentValueTracker,
    ViewerLayerAxisProjection,
)
from openhcs.runtime.viewer.viewer_protocol import (
    ViewerComponentValueOrdering,
    SettlementFailed,
    SettlementRunning,
    ViewerNativeWindowGeometry,
    ViewerNativeWindowPresentation,
    ViewerNativeWindowState,
)
from openhcs.runtime.viewer.viewer_contract_types import (
    ViewerSettlePhase,
    SettlementComplete,
    ViewerSettleProgress,
)
from openhcs.core.axes.axis_declarations import ColourAxis

if TYPE_CHECKING:
    from qtpy.QtWidgets import QWidget
    from polystore.streaming.receivers.napari import NapariBatchProcessor

    from openhcs.runtime.napari.napari_viewer_server import NapariViewerServer


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariNativeWindowPresentation(ViewerNativeWindowPresentation):
    """The existing detached Qt window owns geometry and focus, not a cache."""

    window: QWidget

    def focus(self) -> None:
        if self.window.isMinimized():
            self.window.showNormal()
        self.window.show()
        self.window.raise_()
        self.window.activateWindow()

    def position(self, geometry: ViewerNativeWindowGeometry) -> None:
        from qtpy.QtCore import QRect

        rectangle = QRect(geometry.x, geometry.y, geometry.width, geometry.height)
        screen = self.window.screen()
        if screen is None or not screen.availableGeometry().contains(rectangle):
            raise ValueError("Window geometry must fit the current native screen.")
        if (
            geometry.width < self.window.minimumWidth()
            or geometry.height < self.window.minimumHeight()
        ):
            raise ValueError("Window geometry is smaller than the native minimum size.")
        if self.window.isMaximized() or self.window.isMinimized():
            self.window.showNormal()
        self.window.setGeometry(rectangle)

    def snapshot(self) -> ViewerNativeWindowState:
        geometry = self.window.geometry()
        return ViewerNativeWindowState(
            geometry=ViewerNativeWindowGeometry(
                geometry.x(), geometry.y(), geometry.width(), geometry.height()
            ),
            visible=self.window.isVisible(),
            active=self.window.isActiveWindow(),
            minimized=self.window.isMinimized(),
        )


LayerKwargValue: TypeAlias = str | int | float | bool | tuple | list | dict | None
LayerData: TypeAlias = np.ndarray | list | tuple | str | int | float | bool | None
DimensionLabelMap: TypeAlias = dict[str, list[str]]
ShapePayloadValue: TypeAlias = LayerData | dict
ShapePayloadMap: TypeAlias = Mapping[str, ShapePayloadValue]


class VisualMetadataField(str, Enum):
    """Optional visual metadata fields attached to Napari shape payloads."""

    CENTROID = "centroid"
    LABEL = "label"
    AREA = "area"
    COMPONENT = "component"


class NapariLayerHandle(ABC):
    """Nominal marker for concrete layer objects returned by a Napari viewer."""

    visible: bool


class NapariHighlightEmitterABC(ABC):
    """Native Napari highlight event used by selectable layers."""

    @abstractmethod
    def connect(self, callback: Callable[[object], None]) -> None:
        """Connect one selection-change callback."""

    @abstractmethod
    def __call__(self) -> None:
        """Request a native selection-highlight redraw."""


class NapariSelectableLayerEventsABC(ABC):
    """Native event collection exposed by a selectable Napari layer."""

    highlight: NapariHighlightEmitterABC


class NapariShapesLayerHandle(NapariLayerHandle):
    """Public mutation surface used for incremental native Shapes updates."""

    data: Sequence[object]
    features: Sized
    metadata: Mapping[str, object]
    selected_data: set[int]
    edge_color: object
    face_color: str
    edge_color_mode: str
    face_color_mode: str
    edge_color_cycle: Sequence[tuple[float, float, float, float]]
    face_color_cycle: Sequence[tuple[float, float, float, float]]
    events: NapariSelectableLayerEventsABC

    @abstractmethod
    def add(
        self,
        data: Sequence[np.ndarray],
        *,
        shape_type: Sequence[str],
        edge_color: Sequence[tuple[float, float, float, float]],
        face_color: Sequence[tuple[float, float, float, float]],
    ) -> None:
        """Append one bounded batch of Shapes data."""


class NapariLayerSelectionController(ABC):
    """Minimal layer-selection contract used by OpenHCS streaming."""

    @property
    @abstractmethod
    def active(self) -> NapariLayerHandle | None:
        """Return the currently selected Napari layer."""

    @active.setter
    @abstractmethod
    def active(self, layer: NapariLayerHandle | None) -> None:
        """Set the currently selected Napari layer."""


class NapariLayerCollection(ABC):
    """Minimal layer collection contract used by OpenHCS streaming."""

    selection: NapariLayerSelectionController

    @abstractmethod
    def remove(self, layer: NapariLayerHandle) -> None:
        """Remove a concrete Napari layer from the viewer."""

    @abstractmethod
    def __contains__(self, layer: NapariLayerHandle) -> bool:
        """Return whether the concrete Napari layer is still mounted."""


class NapariDimsController(ABC):
    """Subset of napari dims state mutated by streaming updates."""

    axis_labels: tuple[str, ...]
    ndim: int


class NapariViewerLayerCreator(ABC):
    """Explicit layer creation contract instead of reflective add_* lookup."""

    layers: NapariLayerCollection
    dims: NapariDimsController

    @abstractmethod
    def add_layer(self, layer: NapariLayerHandle) -> NapariLayerHandle:
        """Mount an already materialized native layer."""

    @abstractmethod
    def add_image(
        self,
        data: LayerData,
        *,
        name: str,
        **kwargs: LayerKwargValue,
    ) -> NapariLayerHandle:
        """Create an image layer."""

    @abstractmethod
    def add_shapes(
        self,
        data: LayerData,
        *,
        name: str,
        **kwargs: LayerKwargValue,
    ) -> NapariLayerHandle:
        """Create a shapes layer."""

    @abstractmethod
    def add_points(
        self,
        data: LayerData,
        *,
        name: str,
        **kwargs: LayerKwargValue,
    ) -> NapariLayerHandle:
        """Create a points layer."""

    @abstractmethod
    def add_labels(
        self,
        data: LayerData,
        *,
        name: str,
        **kwargs: LayerKwargValue,
    ) -> NapariLayerHandle:
        """Create a labels layer."""


class NapariTimerHandle(ABC):
    """Timer contract stored by layer state."""

    @abstractmethod
    def stop(self) -> None:
        """Stop the pending layer update."""


@dataclass(frozen=True)
class NapariPendingLayerUpdate(ViewerComponentAxisSemantics):
    """Queued debounced layer update with flush-local runtime residue."""

    timer: NapariTimerHandle
    data_type: StreamingDataType
    display_config: NapariDisplaySettings
    items: list[NapariStreamLayerItem] = field(default_factory=list)

    @classmethod
    def from_semantics(
        cls,
        *,
        timer: NapariTimerHandle,
        data_type: StreamingDataType,
        semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
        items: list[NapariStreamLayerItem] | None = None,
    ) -> NapariPendingLayerUpdate:
        return cls(
            entries=semantics.entries,
            layout=semantics.layout,
            timer=timer,
            data_type=data_type,
            display_config=display_config,
            items=[] if items is None else items,
        )

    def stop_timer(self) -> None:
        """Stop the Qt timer that would otherwise execute this update later."""

        self.timer.stop()

    def retained_callback(
        self, callback: Callable[[NapariPendingLayerUpdate], None],
    ) -> Callable[[], None]:
        """Qt continuations borrow the update; route/settlement state owns it."""
        update_ref = weakref.ref(self)

        def advance() -> None:
            update = update_ref()
            if update is not None:
                callback(update)

        return advance


@dataclass(slots=True)
class NapariLayerSettlementState:
    """Own one incremental drain of queued Napari layer updates."""

    # None is an accepted cycle awaiting the Qt intake barrier. An empty tuple
    # is different: Qt has bound the cycle and found no pending route updates.
    updates: tuple[tuple[str, NapariPendingLayerUpdate], ...] | None
    requested: bool = True
    processed_intake_item_count: int = 0
    intake_item_active: bool = False
    completed_update_count: int = 0
    active_route: str | None = None
    active_route_work_unit_count: int = 0
    active_route_work_unit_active: bool = False
    failed: bool = False
    _lock: threading.RLock = field(
        default_factory=threading.RLock,
        repr=False,
        compare=False,
    )

    @property
    def awaiting_updates(self) -> bool:
        with self._lock:
            return self.updates is None

    def require_no_active_route(self) -> None:
        """Raise if a settlement route is already active."""
        if self.active_route is not None:
            raise RuntimeError(
                f"Napari settlement route {self.active_route!r} is already active."
            )

    def can_schedule_next_update(self) -> bool:
        """Return whether this settlement cycle is idle and ready to launch its next route."""
        with self._lock:
            return not (
                self.failed
                or self.active_route is not None
                or self.updates is None
            )

    def bind_updates(
        self, updates: tuple[tuple[str, NapariPendingLayerUpdate], ...]
    ) -> None:
        """Bind the exact Qt-owned updates once the accepted intake is drained."""
        with self._lock:
            if self.updates is not None:
                raise RuntimeError("Napari settlement updates are already bound.")
            if self.intake_item_active:
                raise RuntimeError("Cannot bind settlement during active intake.")
            if self.active_route is not None:
                raise RuntimeError("Cannot bind settlement during native route work.")
            self.updates = updates

    def request(self) -> None:
        with self._lock:
            self.requested = True

    @contextmanager
    def intake_item(self):
        """Expose the actual Qt dispatch lifetime, not a polling heartbeat."""
        with self._lock:
            if self.updates is not None or self.intake_item_active:
                raise RuntimeError("Cannot enter intake for a bound or active cycle.")
            self.intake_item_active = True
        try:
            yield
        finally:
            with self._lock:
                self.processed_intake_item_count += 1
                self.intake_item_active = False

    @contextmanager
    def debounced_work_unit(self, route_key: str):
        """Keep pre-settlement native work observable to a first late request."""
        with self._lock:
            if self.updates is not None or self.active_route is not None:
                raise RuntimeError("Cannot enter debounced work for a bound or active cycle.")
            self.active_route = route_key
            self.begin_active_work_unit(route_key)
        try:
            yield
        finally:
            with self._lock:
                self.complete_active_work_unit(route_key)
                self.active_route = None
                self.active_route_work_unit_count = 0

    @property
    def phase(self) -> type[ViewerSettlePhase]:
        with self._lock:
            if self.failed:
                return SettlementFailed
            if (
                self.updates is not None
                and self.completed_update_count == len(self.updates)
                and self.active_route is None
            ):
                return SettlementComplete
            return SettlementRunning

    def begin_next(
        self,
    ) -> tuple[str, NapariPendingLayerUpdate] | None:
        """Claim the next exact update for one Qt callback."""

        with self._lock:
            if self.updates is None:
                return None
            return self.phase.handle_begin_next(self)

    def begin_active_work_unit(self, route_key: str) -> None:
        """Declare entry into one native display mutation."""

        with self._lock:
            if self.active_route != route_key:
                raise RuntimeError(
                    f"Cannot begin Napari work for route {route_key!r}; active "
                    f"route is {self.active_route!r}."
                )
            if self.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {route_key!r} already has active work."
                )
            self.active_route_work_unit_active = True

    def complete_active_work_unit(self, route_key: str) -> None:
        """Record one bounded unit of forward progress for the active route."""

        with self._lock:
            if self.active_route != route_key:
                raise RuntimeError(
                    f"Cannot advance Napari settlement route {route_key!r}; active "
                    f"route is {self.active_route!r}."
                )
            if not self.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {route_key!r} has no active work "
                    "unit to complete."
                )
            self.active_route_work_unit_active = False
            self.active_route_work_unit_count += 1

    def complete_active(self, route_key: str) -> None:
        """Record successful completion of the claimed update."""

        with self._lock:
            if self.active_route != route_key:
                raise RuntimeError(
                    f"Cannot complete Napari settlement route {route_key!r}; active "
                    f"route is {self.active_route!r}."
                )
            if not self.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {route_key!r} has no active work "
                    "unit to finish."
                )
            self.completed_update_count += 1
            self.active_route = None
            self.active_route_work_unit_count = 0
            self.active_route_work_unit_active = False

    def fail_active(self, route_key: str) -> None:
        """Record terminal failure of the claimed update."""

        with self._lock:
            if self.active_route != route_key:
                raise RuntimeError(
                    f"Cannot fail Napari settlement route {route_key!r}; active route "
                    f"is {self.active_route!r}."
                )
            self.failed = True
            self.active_route = None
            self.active_route_work_unit_count = 0
            self.active_route_work_unit_active = False

    def fail(self) -> None:
        """Record a terminal settlement failure without an active route."""

        with self._lock:
            if self.active_route is not None:
                raise RuntimeError(
                    "Napari settlement has an active route; use fail_active()."
                )
            self.failed = True

    def require_retirement_boundary(self) -> None:
        """Requested settlement must finish; unrequested intake can be cancelled."""
        with self._lock:
            self.phase.require_not_running_for_retirement(requested=self.requested)
            if self.active_route is not None:
                raise RuntimeError("Cannot retire layers during active settlement.")
            if self.active_route_work_unit_active or self.intake_item_active:
                raise RuntimeError("Cannot retire a native mutation in flight.")

    def purge_route(self, route_key: str) -> None:
        """Release only the retired payload references, including failed work."""
        with self._lock:
            self.require_retirement_boundary()
            if self.updates is None:
                return  # Unbound intake owns no route payloads to purge.
            self.completed_update_count = sum(
                key != route_key
                for key, _ in self.updates[:self.completed_update_count]
            )
            self.updates = tuple(
                (key, update) for key, update in self.updates if key != route_key
            )

    def progress(self) -> ViewerSettleProgress:
        """Project current settlement state onto the shared wire contract."""

        with self._lock:
            return ViewerSettleProgress.classified(
                phase=self.phase,
                completed_update_count=self.completed_update_count,
                total_update_count=0 if self.updates is None else len(self.updates),
                active_route=self.active_route,
                active_route_work_unit_count=self.active_route_work_unit_count,
                active_route_work_unit_active=self.active_route_work_unit_active,
                processed_intake_item_count=self.processed_intake_item_count,
                intake_item_active=self.intake_item_active,
            )

    def for_settlement_settlement_progress(self, owner) -> None:
        """Handle settlement presence for NapariLayerDisplayPipeline.settlement_progress."""
        if self.active_route is None:
            owner._schedule_next_settlement_update(self)


@dataclass(frozen=True)
class NapariStreamLayerAddress:
    """Component/path/data-type identity for one staged stream payload."""

    components: ComponentMap
    path: str
    stream_layer_data_type: StreamingDataType

    def with_components(self, components: ComponentMap) -> NapariStreamLayerAddress:
        """Return the same payload address after component normalization."""
        return NapariStreamLayerAddress(
            components=components,
            path=self.path,
            stream_layer_data_type=self.stream_layer_data_type,
        )

    def same_layer_slot(self, other: NapariStreamLayerAddress) -> bool:
        """Return whether two payloads replace the same component/data-type slot."""
        return (
            self.components == other.components
            and self.stream_layer_data_type == other.stream_layer_data_type
        )


@dataclass(frozen=True, kw_only=True)
class NapariStreamLayerMetadataFields:
    """Shared producer, address, image metadata, and plane domain for streamed Napari layers."""

    producer: StreamProducerIdentity
    address: NapariStreamLayerAddress
    image_metadata: ImagePayloadMetadata
    plane_component_domain: ViewerComponentValueDomainPayload


@dataclass(frozen=True, kw_only=True)
class NapariStreamLayerItem(NapariStreamLayerMetadataFields):
    """One component-addressed payload staged for a Napari layer update."""

    data: LayerData

    ELEMENT_IDENTITY_FEATURE: ClassVar[str] = "openhcs_source_element"

    def element_identity(self, member_index: int, coordinate_index: int = 0) -> str:
        """Identify a source member independently of projected axes or table order.

        Native features carry this derived, opaque key; the source item remains
        its owner. Member positions refer to this unchanged streamed payload,
        not to rows in a subsequently assembled native layer.
        """
        return repr((
            self.producer,
            tuple(sorted(self.address.components.items())),
            self.address.path,
            member_index,
            coordinate_index,
        ))


class NapariImagePayloadAxisLabelPolicy:
    """Labels payload-local image stack axes before the spatial y/x axes."""

    SPATIAL_AXIS_COUNT = 2

    @classmethod
    def axis_labels(
        cls,
        data: LayerData,
        image_metadata: ImagePayloadMetadata,
        consumed_payload_axes: tuple[int, ...] = (),
    ) -> tuple[str, ...]:
        local_axis_count = len(cls.local_axis_indices(data, image_metadata))
        consumed = frozenset(consumed_payload_axes)
        unbound_axes = tuple(
            index for index in range(local_axis_count) if index not in consumed
        )
        if unbound_axes:
            raise ValueError(
                "Napari image payload exposes non-spatial, non-color axes without "
                "an exact OpenHCS component-axis binding: "
                f"{unbound_axes!r}."
            )
        return ()

    @classmethod
    def local_axis_indices(
        cls,
        data: LayerData,
        image_metadata: ImagePayloadMetadata,
    ) -> tuple[int, ...]:
        ndim = int(np.ndim(data))
        spatial_axes = image_metadata.spatial_axes_yx(data)
        if spatial_axes is None:
            raise ValueError("Napari image payload requires two declared spatial axes.")
        channel_axis = image_metadata.axis_index(ColourAxis, data)
        return tuple(
            axis
            for axis in range(ndim)
            if axis not in spatial_axes and axis != channel_axis
        )


@dataclass(frozen=True)
class NapariAggregateAxisBinding:
    """Bind one payload-local plane axis to one viewer component axis."""

    component: str
    payload_axis: int
    values: tuple[ComponentValue, ...]

    @property
    def extent(self) -> int:
        return len(self.values)

    def component_value_for_payload_index(self, index: int) -> ComponentValue:
        if index < 0 or index >= len(self.values):
            raise ValueError(
                f"Payload index {index} is outside aggregate axis "
                f"{self.component!r} extent {len(self.values)}."
            )
        return self.values[index]


@dataclass(frozen=True)
class NapariAggregateAxisBindingSet:
    """Aggregate axis bindings for one Napari display route."""

    bindings: tuple[NapariAggregateAxisBinding, ...] = ()

    @property
    def component_values(self) -> ComponentValues:
        return {binding.component: list(binding.values) for binding in self.bindings}

    @property
    def payload_axes(self) -> tuple[int, ...]:
        return tuple(binding.payload_axis for binding in self.bindings)

    @property
    def scalar_component_values(self) -> ComponentMap:
        """Return payload-axis components whose exact domain is one value."""

        return {
            binding.component: binding.values[0]
            for binding in self.bindings
            if binding.extent == 1
        }

    def item_scalar_components(self, item: NapariStreamLayerItem) -> ComponentMap:
        """Return the exact scalar identity represented by one payload item."""

        return {
            **item.address.components,
            **self.scalar_component_values,
        }

    def item_component_values(
        self,
        item: NapariStreamLayerItem,
        payload_indices: tuple[int, ...],
    ) -> ComponentMap:
        components = dict(item.address.components)
        if len(payload_indices) != len(self.bindings):
            raise ValueError(
                "Aggregate payload index cardinality mismatch: "
                f"{payload_indices!r} for {len(self.bindings)} binding(s)."
            )
        for binding, payload_index in zip(self.bindings, payload_indices):
            components[binding.component] = binding.component_value_for_payload_index(
                payload_index
            )
        return components

    def shape_component_values(
        self,
        item: NapariStreamLayerItem,
        shape_dict: ShapePayloadMap,
    ) -> ComponentMap:
        if not self.bindings:
            return dict(item.address.components)
        plane_indices = ROIPlaneMetadata.from_shape_payload(shape_dict).indices()
        return self.item_component_values(item, plane_indices)


class NapariAggregateAxisBindingBuilder:
    """Bind payload-local axes through their exact declared component domains."""

    @classmethod
    def bindings(
        cls,
        items: Sequence[NapariStreamLayerItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> NapariAggregateAxisBindingSet:
        if not items:
            return NapariAggregateAxisBindingSet()
        axis_components = component_axis_semantics.layout.components_in(NapariSlots.Stack)
        declared_component_values = component_axis_semantics.required_component_values(
            axis_components
        )
        extents = cls._aggregate_extents(items)
        if not extents:
            if any(item.plane_component_domain for item in items):
                raise ValueError(
                    "Napari payload declares plane component values without a "
                    "payload-local plane axis."
                )
            return NapariAggregateAxisBindingSet()
        plane_domains = tuple(item.plane_component_domain.entries for item in items)
        present_domains = tuple(domain for domain in plane_domains if domain)
        if not present_domains:
            raise ValueError(
                "Napari aggregate payload axes require an exact "
                "plane_component_values declaration."
            )
        first_domain = present_domains[0]
        if len(present_domains) != len(items) or any(
            domain != first_domain for domain in present_domains[1:]
        ):
            raise ValueError(
                "Napari aggregate payload route has inconsistent plane component "
                f"domains: {plane_domains!r}."
            )
        if len(first_domain) > len(extents):
            raise ValueError(
                "Napari aggregate payload declares more component axes than its "
                f"payload shape exposes: {len(first_domain)} > {len(extents)}."
            )

        route_component_values = cls._route_component_values(items, axis_components)
        bindings: list[NapariAggregateAxisBinding] = []
        used_components: set[str] = set()
        for payload_axis, entry in enumerate(first_domain):
            component = entry.component
            values = tuple(entry.values)
            if component not in axis_components:
                raise ValueError(
                    "Napari aggregate payload component axis is not configured for "
                    f"stack display: {component!r}."
                )
            if component in used_components:
                raise ValueError(
                    "Napari aggregate payload declares component axis more than once: "
                    f"{component!r}."
                )
            if len(values) != extents[payload_axis]:
                raise ValueError(
                    "Napari aggregate payload component axis cardinality mismatch: "
                    f"{component!r} declares {len(values)} value(s) for extent "
                    f"{extents[payload_axis]}."
                )
            unknown_values = tuple(
                value
                for value in values
                if value not in declared_component_values[component]
            )
            if unknown_values:
                raise ValueError(
                    "Napari aggregate payload component axis contains values outside "
                    f"the viewer domain for {component!r}: {unknown_values!r}."
                )
            if len(route_component_values[component]) > 1:
                raise ValueError(
                    "Napari aggregate payload component axis is also varying across "
                    f"routed items: {component!r}."
                )
            bindings.append(
                NapariAggregateAxisBinding(
                    component=component,
                    payload_axis=payload_axis,
                    values=values,
                )
            )
            used_components.add(component)
        return NapariAggregateAxisBindingSet(tuple(bindings))

    @staticmethod
    def _route_component_values(
        items: Sequence[NapariStreamLayerItem],
        axis_components: Sequence[str],
    ) -> ComponentValues:
        return {
            component: sorted(
                {
                    item.address.components[component]
                    for item in items
                    if component in item.address.components
                },
                key=ViewerComponentValueOrdering.key,
            )
            for component in axis_components
        }

    @classmethod
    def _aggregate_extents(
        cls,
        items: Sequence[NapariStreamLayerItem],
    ) -> tuple[int, ...]:
        extents = tuple(cls._item_aggregate_extents(item) for item in items)
        present = tuple(value for value in extents if value)
        if not present:
            return ()
        first = present[0]
        if any(value != first for value in present):
            raise ValueError(
                "Napari aggregate payload route has inconsistent internal "
                f"axis extents: {present!r}."
            )
        return first

    @classmethod
    def _item_aggregate_extents(
        cls,
        item: NapariStreamLayerItem,
    ) -> tuple[int, ...]:
        if item.address.stream_layer_data_type is StreamingDataType.IMAGE:
            return cls._image_aggregate_extents(item)
        if item.address.stream_layer_data_type is StreamingDataType.SHAPES:
            return cls._shape_aggregate_extents(item.data)
        return ()

    @staticmethod
    def _image_aggregate_extents(
        item: NapariStreamLayerItem,
    ) -> tuple[int, ...]:
        shape = tuple(int(dimension) for dimension in np.shape(item.data))
        return tuple(
            shape[axis]
            for axis in NapariImagePayloadAxisLabelPolicy.local_axis_indices(
                item.data,
                item.image_metadata,
            )
        )

    @staticmethod
    def _shape_aggregate_extents(data: LayerData) -> tuple[int, ...]:
        if not isinstance(data, Sequence) or isinstance(data, (str, bytes)):
            return ()
        return ROIPlaneMetadata.common_shape(tuple(
            ROIPlaneMetadata.from_shape_payload(shape_dict).metadata
            for shape_dict in data if isinstance(shape_dict, Mapping)
        ))


class NapariLayerKind(ABC):
    """One napari layer type a stream route is displayed as; each is a subclass."""

    name: ClassVar[str]
    """Napari's name for the layer type."""
    holds_items: ClassVar[bool] = False
    """The layer's data is a sequence of items (shapes, points), not an array."""

    @classmethod
    @abstractmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        raise NotImplementedError

    @classmethod
    def create(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        layer_name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        layer = cls._add_layer(viewer, data, name=layer_name, layer_kwargs=layer_kwargs)
        cls.answer_holds_items(layer_name, data)
        return layer

    @classmethod
    def answer_holds_items(cls, layer_name: str, data) -> None:
        """Answer holds_items branch on openhcs.runtime.napari.napari_streaming_handlers.NapariLayerKind."""
        logger.info('🔬 NAPARI PROCESS: Created %s layer %s', cls.name, layer_name)


class NapariImageLayer(NapariLayerKind):
    name = "image"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_image(data, name=name, **dict(layer_kwargs))


class AnswerHoldsItemsNapariLayerKind(NapariLayerKind):
    """Shared answer_holds_items override beneath NapariLayerKind."""

    holds_items = True

    @classmethod
    def answer_holds_items(cls, layer_name: str, data) -> None:
        logger.info('🔬 NAPARI PROCESS: Created %s layer %s with %d %s', cls.name, layer_name, len(data), cls.name)


class NapariShapesLayer(AnswerHoldsItemsNapariLayerKind):
    name = "shapes"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_shapes(data, name=name, **dict(layer_kwargs))


class NapariPointsLayer(AnswerHoldsItemsNapariLayerKind):
    name = "points"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_points(data, name=name, **dict(layer_kwargs))


class NapariLabelsLayer(NapariLayerKind):
    name = "labels"

    @classmethod
    def _add_layer(
        cls,
        viewer: NapariViewerLayerCreator,
        data: LayerData,
        *,
        name: str,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        return viewer.add_labels(data, name=name, **dict(layer_kwargs))


class NapariImageLayerPresentationPolicy(ABC):
    """Formal defaults for streamed Napari image layer presentation."""

    DEFAULT_COLORMAP = "gray"
    DEFAULT_BLEND_MODE = "additive"
    payload_axis_labels: ClassVar[tuple[str, ...]] = ()

    @classmethod
    def colormap(cls, colormap: str | None) -> str:
        if colormap is None:
            return cls.DEFAULT_COLORMAP
        return colormap

    def layer_kwargs(
        self,
        colormap: str | None,
    ) -> dict[str, LayerKwargValue]:
        return {"blending": self.DEFAULT_BLEND_MODE, **self.color_kwargs(colormap)}

    @abstractmethod
    def color_kwargs(self, colormap: str | None) -> dict[str, LayerKwargValue]:
        """Supply the native scalar-band or RGB color interpretation."""

    def present_data(self, data: np.ndarray) -> np.ndarray:
        """Retain the original native layout unless a declared band needs moving."""
        return data

    @classmethod
    def for_payload(
        cls,
        image_data: LayerData,
        image_metadata: ImagePayloadMetadata,
    ) -> NapariImageLayerPresentationPolicy:
        """Decode the declared channel layout into Napari's native interpretations."""
        channel_axis = image_metadata.axis_index(ColourAxis, image_data)
        if channel_axis is None:
            return NapariScalarImageLayerPresentationPolicy()
        shape = tuple(int(dimension) for dimension in np.shape(image_data))
        channel_count = shape[channel_axis]
        if channel_count < 1:
            raise ValueError("Napari source channel axis requires at least one value.")
        if channel_count not in (3, 4):
            return NapariSourceChannelImageLayerPresentationPolicy(
                relative_channel_axis=channel_axis - len(shape)
            )
        if channel_axis != len(shape) - 1:
            raise ValueError(
                "Napari RGB payload requires its declared source channel axis "
                f"to be last; got axis {channel_axis} for shape {shape!r}."
            )
        return NapariRGBImageLayerPresentationPolicy()


class NapariScalarImageLayerPresentationPolicy(NapariImageLayerPresentationPolicy):
    """Scalar images explicitly disable Napari's shape-based RGB guessing."""

    def color_kwargs(self, colormap: str | None) -> dict[str, LayerKwargValue]:
        return {"rgb": False, "colormap": self.colormap(colormap)}


@dataclass(frozen=True)
class NapariSourceChannelImageLayerPresentationPolicy(
    NapariScalarImageLayerPresentationPolicy
):
    """Present declared non-RGB bands as dimensionless selectors before native YX."""

    relative_channel_axis: int
    payload_axis_labels: ClassVar[tuple[str, ...]] = ("source_channel",)

    def present_data(self, data: np.ndarray) -> np.ndarray:
        return np.moveaxis(data, self.relative_channel_axis, -3)


class NapariRGBImageLayerPresentationPolicy(NapariImageLayerPresentationPolicy):
    """RGB/RGBA keep their trailing channel carrier outside native dimensions."""

    def color_kwargs(self, colormap: str | None) -> dict[str, LayerKwargValue]:
        return {"rgb": True}


@dataclass(frozen=True)
class NapariLayerSelectionSnapshot:
    """Selection state before an automatic layer replacement."""

    active_layer: NapariLayerHandle | None
    replacing_active_layer: bool

    def for_snapshot_restore(self, viewer: NapariViewerLayerCreator, replacement_layer: NapariLayerHandle, owner: type[NapariLayerSelection]) -> None:
        """Handle snapshot presence for NapariLayerSelection.restore."""
        if self.active_layer is None:
            return
        if self.replacing_active_layer:
            owner._set_active_layer(viewer, replacement_layer)
            return
        if self.active_layer in viewer.layers:
            owner._set_active_layer(viewer, self.active_layer)


class NapariLayerSelection:
    """Preserve user layer selection across automatic streaming updates."""

    @classmethod
    def capture(
        cls,
        viewer: NapariViewerLayerCreator,
        replaced_layer: NapariLayerHandle | None,
    ) -> NapariLayerSelectionSnapshot:
        active_layer = cls._active_layer(viewer)
        return NapariLayerSelectionSnapshot(
            active_layer=active_layer,
            replacing_active_layer=active_layer is not None
            and active_layer is replaced_layer,
        )

    @classmethod
    def restore(
        cls,
        viewer: NapariViewerLayerCreator,
        snapshot: NapariLayerSelectionSnapshot,
        replacement_layer: NapariLayerHandle,
    ) -> None:
        snapshot.for_snapshot_restore(viewer, replacement_layer, cls)

    @staticmethod
    def _active_layer(
        viewer: NapariViewerLayerCreator,
    ) -> NapariLayerHandle | None:
        return viewer.layers.selection.active

    @staticmethod
    def _set_active_layer(
        viewer: NapariViewerLayerCreator,
        layer: NapariLayerHandle,
    ) -> None:
        viewer.layers.selection.active = layer


class NapariLayerUpdates:
    """Owns create-or-replace mechanics for Napari streaming layers."""

    def create_or_update(
        self,
        *,
        layer_kind: type[NapariLayerKind],
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
        layer_name: str,
        data: LayerData,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> NapariLayerHandle:
        selection = NapariLayerSelection.capture(
            viewer,
            self._existing_layer(viewer=viewer, layers=layers, route_key=route_key),
        )
        new_layer = layer_kind.create(viewer, data, layer_name, layer_kwargs)
        self.mount(
            viewer=viewer,
            layers=layers,
            route_key=route_key,
            layer=new_layer,
            selection=selection,
        )
        return new_layer

    def mount(
        self,
        *,
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
        layer: NapariLayerHandle,
        selection: NapariLayerSelectionSnapshot | None = None,
    ) -> None:
        """Replace a mounted route only with a fully materialized native layer."""
        existing_layer = self._existing_layer(
            viewer=viewer,
            layers=layers,
            route_key=route_key,
        )
        if selection is None:
            selection = NapariLayerSelection.capture(viewer, existing_layer)
        if existing_layer is not None:
            viewer.layers.remove(existing_layer)
            layers.pop(route_key, None)
        layers[route_key] = layer
        if layer not in viewer.layers:
            viewer.add_layer(layer)
        NapariLayerSelection.restore(
            viewer,
            selection,
            layer,
        )

    @staticmethod
    def _existing_layer(
        *,
        viewer: NapariViewerLayerCreator,
        layers: dict[str, NapariLayerHandle],
        route_key: str,
    ) -> NapariLayerHandle | None:
        if route_key not in layers:
            return None
        layer = layers[route_key]
        if layer in viewer.layers:
            return layer
        return None


@dataclass(slots=True)
class NapariDimensionLayerState:
    """Semantic dimension-label state for one streamed Napari layer."""

    labels: DimensionLabelMap
    scalar_labels: tuple[str, ...] = ()
    presentation: NapariAxisPresentation | None = None
    display_config: NapariDisplaySettings = field(default_factory=NapariDisplaySettings)

    @classmethod
    def empty(cls) -> NapariDimensionLayerState:
        return cls(labels={})

    def collect_display_layout(
        self, layouts: list[ViewerComponentLayout]
    ) -> None:
        """Append the mounted presentation's participating layout when present."""
        if self.presentation is not None:
            layouts.append(self.presentation.layout)

    @property
    def presentation_presence(self) -> OptionalPresence[NapariAxisPresentation]:
        """Return zero-or-one presence of this dimension state's axis presentation."""
        return OptionalPresence.from_optional(self.presentation)

    @property
    def stack_axes(self) -> tuple[str, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.projection.projected_axis_components

    @property
    def axis_labels(self) -> tuple[str, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.axis_labels

    @property
    def axis_offsets(self) -> tuple[int, ...]:
        if self.presentation is None:
            return ()
        return self.presentation.projection.axis_offsets

    def label_parts_for_current_step(
        self,
        current_step: tuple[int, ...],
        viewer_axis_origins: tuple[int, ...] = (),
    ) -> tuple[str, ...] | None:
        """Return overlay labels for the current viewer position, or None if out of domain."""
        if self.presentation is None:
            return None

        label_parts = tuple(
            label
            for label in self.scalar_labels
            if label and str(label).lower() != "none"
        )
        stack_label_parts = []
        for axis_index, component in enumerate(self.stack_axes):
            viewer_axis_index = self.presentation.viewer_axis_index(axis_index)
            if viewer_axis_index >= len(current_step) or component not in self.labels:
                return None
            labels = self.labels[component]
            label_index = self.presentation.label_index(
                current_step[viewer_axis_index],
                axis_index,
                viewer_axis_origin=(
                    viewer_axis_origins[viewer_axis_index]
                    if viewer_axis_index < len(viewer_axis_origins)
                    else 0
                ),
            )
            if label_index < 0 or label_index >= len(labels):
                return None
            label = labels[label_index]
            if label and str(label).lower() != "none":
                stack_label_parts.append(label)
        return (*label_parts, *stack_label_parts)

    def describes_current_step(
        self,
        current_step: tuple[int, ...],
        viewer_axis_origins: tuple[int, ...] = (),
    ) -> bool:
        """Return whether this route has labels for the current viewer position."""
        return (
            self.label_parts_for_current_step(
                current_step,
                viewer_axis_origins,
            )
            is not None
        )

    def for_dimension_state_component_values_for(self):
        """Handle dimension_state presence for NapariViewerProjectionABC.component_values_for."""
        return self.presentation.aggregate_axis_bindings if self.presentation is not None else NapariAggregateAxisBindingSet()

    def for_dimension_state_payload_summaries_for(self):
        """Handle dimension_state presence for NapariViewerProjectionABC.payload_summaries_for."""
        return self.presentation.aggregate_axis_bindings if self.presentation is not None else NapariAggregateAxisBindingSet()

    def for_dimension_state_semantic_axis_indices_match(self, semantic_axis_indices: Mapping[str, int], axis_indices: tuple[int, ...]) -> bool:
        """Handle dimension_state presence for NapariViewerPayloadProjection.semantic_axis_indices_match."""
        if self.presentation is None:
            if semantic_axis_indices:
                raise ValueError('Napari payload axis_indices require a route with semantic axis presentation.')
            return True
        return self.presentation.route_local_component_indices_match(axis_indices, semantic_axis_indices, context='Napari payload axis_indices')

    def for_state_axis_origins_for(self, axis_index):
        """Handle state presence for NapariLayerRouteStateStore.axis_origins_for."""
        if self.presentation is not None:
            yield self.presentation.axis_offset(axis_index)

    def for_state_refresh(self, route, owner) -> None:
        """Handle state presence for OpenHCSOrthogonalWidget.refresh."""
        if self.presentation is not None:
            owner.routes.addItem(owner.server.layer_route_state.layer_titles[route], route)

    def for_state_shared_component_values(self):
        """Handle state presence for NapariLayerRouteStateStore.shared_component_values."""
        if self.presentation is not None:
            yield self.presentation.component_values()


@dataclass(frozen=True)
class NapariAxisPresentation(ViewerComponentAxisSemantics):
    """Layer-local axis semantics projected into the viewer coordinate space."""

    route_key: str
    projection: ViewerLayerAxisProjection
    payload_axis_labels: tuple[str, ...] = ()
    aggregate_axis_bindings: NapariAggregateAxisBindingSet = field(
        default_factory=NapariAggregateAxisBindingSet
    )

    def __post_init__(self) -> None:
        if len(set(self.display_axis_components)) != len(self.display_axis_components):
            raise ValueError(
                "Napari display-axis components must be unique; got "
                f"{self.display_axis_components!r}."
            )
        projected_indices = self.projected_display_axis_indices
        if projected_indices != tuple(sorted(projected_indices)):
            raise ValueError(
                "Napari route axes must preserve the declaration-owned display-axis "
                f"order; got route {self.projection.projected_axis_components!r} "
                f"within {self.display_axis_components!r}."
            )

    @property
    def display_axis_components(self) -> tuple[str, ...]:
        """Return the declaration-owned shared stack slots for this presentation."""

        return self.layout.components_in(NapariSlots.Stack)

    @property
    def projected_display_axis_indices(self) -> tuple[int, ...]:
        """Return the display slot owned by each route-local projected axis."""

        missing = tuple(
            component
            for component in self.projection.projected_axis_components
            if component not in self.display_axis_components
        )
        if missing:
            raise ValueError(
                "Napari projected axes are absent from the declared display axes: "
                f"{missing!r}."
            )
        return tuple(
            self.display_axis_components.index(component)
            for component in self.projection.projected_axis_components
        )

    @property
    def route_local_component_axes(self) -> tuple[str, ...]:
        """Return component axes addressable in this route's local domain.

        Multi-valued components remain projected axes. Components collapsed out
        of the native payload shape still own one real route-local coordinate at
        index zero; they are not display padding and remain valid selectors.
        """

        available = {
            *self.projection.projected_axis_components,
            *self.projection.scalar_component_values,
        }
        return tuple(
            component
            for component in self.display_axis_components
            if component in available
        )

    def route_local_component_indices(
        self,
        projected_indices: Sequence[int],
        *,
        context: str,
    ) -> dict[str, int]:
        """Derive every component index from one projected payload coordinate."""

        projected = tuple(projected_indices)
        projected_axes = self.projection.projected_axis_components
        if len(projected) != len(projected_axes):
            raise ValueError(
                f"{context} projected coordinate rank {len(projected)} does not "
                f"match route axes {projected_axes!r}."
            )
        indices = dict(zip(projected_axes, projected, strict=True))
        indices.update(
            {component: 0 for component in self.projection.scalar_component_values}
        )
        return {
            component: indices[component]
            for component in self.route_local_component_axes
        }

    def route_local_component_indices_match(
        self,
        projected_indices: Sequence[int],
        requested_indices: Mapping[str, int],
        *,
        context: str,
    ) -> bool:
        """Match projected and collapsed coordinates through one route authority."""

        available_axes = self.route_local_component_axes
        unknown_axes = tuple(
            axis_name
            for axis_name in requested_indices
            if axis_name not in available_axes
        )
        if unknown_axes:
            raise ValueError(
                f"{context} contains unknown component axes {unknown_axes!r}; "
                f"available route-local component axes are {available_axes!r}."
            )

        local_indices = self.route_local_component_indices(
            projected_indices,
            context=context,
        )
        for axis_name, requested_index in requested_indices.items():
            if axis_name in self.projection.component_values:
                extent = len(self.projection.component_values[axis_name])
            else:
                extent = len(self.projection.scalar_component_values[axis_name])
            if requested_index >= extent:
                raise ValueError(
                    f"{context} index {requested_index} for axis {axis_name!r} is "
                    f"outside the route-local extent {extent}."
                )
            if local_indices[axis_name] != requested_index:
                return False
        return True

    @property
    def axis_labels(self) -> tuple[str, ...]:
        return tuple(
            [
                *self.display_axis_components,
                *self.payload_axis_labels,
                "y",
                "x",
            ]
        )

    def viewer_axis_index(self, projected_axis_index: int) -> int:
        """Return the shared-viewer slot for one route-local axis index."""

        try:
            return self.projected_display_axis_indices[projected_axis_index]
        except IndexError as error:
            raise IndexError(
                "Napari projected axis index is outside the route projection: "
                f"{projected_axis_index}."
            ) from error

    @property
    def spatial_axis_labels(self) -> tuple[str, ...]:
        """Spatial review axes, excluding acquisition selectors and payload bands."""
        return tuple(
            axis
            for axis in (
                *self.layout.names_with_role(StackAxis),
                "y",
                "x",
            )

            if axis in self.axis_labels
        )

    def viewer_dimension_indices(self, viewer_ndim: int) -> tuple[int, ...]:
        """Map aligned layer dimensions into Napari's right-aligned viewer space."""
        offset = viewer_ndim - len(self.axis_labels)
        if offset < 0:
            raise ValueError("Route dimension rank exceeds native viewer rank.")
        return tuple(range(offset, viewer_ndim))

    @contextmanager
    def preserve_native_axes(
        self, dims, replacement: NapariAxisPresentation,
        items: Sequence[NapariStreamLayerItem],
    ):
        """Carry source positions/order through semantic slot or domain changes.

        This is a transient presentation snapshot, not a second component domain.
        Values come from native Dims and names from the original presentations.
        Restore before selectable handlers check geometry on the current slice.
        """
        dimensions = self.viewer_dimension_indices(dims.ndim)
        names = dict(zip(dimensions, self.axis_labels, strict=True))
        points = {name: dims.point[axis] for axis, name in names.items()}
        ranges = {name: dims.range[axis] for axis, name in names.items()}
        order = tuple(names[axis] for axis in dims.order if axis in names)
        original_transform = Affine(**self.spatial_layer_kwargs(items, self.payload_axis_labels))
        local_points = original_transform.inverse(tuple(points[name] for name in self.axis_labels))
        yield
        target_dimensions = replacement.viewer_dimension_indices(dims.ndim)
        target_axes = dict(zip(replacement.axis_labels, target_dimensions, strict=True))
        point = list(dims.point)
        native_ranges = list(dims.range)
        for name, value in points.items():
            point[target_axes[name]] = value
            native_ranges[target_axes[name]] = ranges[name]
        transform = Affine(**replacement.spatial_layer_kwargs(items, replacement.payload_axis_labels))
        original_values = self.projection.component_values | self.projection.scalar_component_values
        replacement_values = (
            replacement.projection.component_values | replacement.projection.scalar_component_values
        )
        for name, values in original_values.items():
            if name not in points or name not in replacement_values:
                continue
            original_axis = self.axis_labels.index(name)
            local_point = local_points[original_axis]
            source_index = round(local_point)
            # An out-of-route frame or a retired source has no surviving identity
            # to retain. Native mounted-layer bounds still own its clipping.
            if not 0 <= source_index < len(values):
                continue
            source_value = values[source_index]
            if source_value not in replacement_values[name]:
                continue
            index = ViewerComponentCoordinates.value_index(
                value=source_value, component_values=replacement_values,
                component=name, context="rematerialized native source frame",
            )
            axis = replacement.axis_labels.index(name)
            scale = transform.scale[axis]
            translate = transform.translate[axis]
            # Preserve within-plane world position too; source geometry is not
            # rounded when a component changes its shared-domain ordinal.
            point[target_axes[name]] = transform.set_slice((axis,))(
                (index + local_point - source_index,)
            )[0]
            native_ranges[target_axes[name]] = (
                translate, translate + (len(replacement_values[name]) - 1) * scale, scale,
            )
        for name in replacement.display_axis_components:
            if name in points:
                continue
            routed_values = replacement.projection.routed_component_values[name]
            if len(routed_values) != 1:
                raise ValueError(
                    f"New native slot {name!r} requires an unambiguous original route value."
                )
            axis = replacement.axis_labels.index(name)
            # This newly inserted singleton's source-local index is zero.
            # The original transform already contains its shared-domain offset.
            point[target_axes[name]] = transform.translate[axis]
            native_ranges[target_axes[name]] = (
                point[target_axes[name]], point[target_axes[name]], transform.scale[axis],
            )
        # Dims clips points to its ranges. Remap the detached snapshot's bounds
        # first; the live viewer's bounds remain owned by its mounted layers.
        dims.range = tuple(native_ranges)
        dims.point = tuple(point)
        retained_order = tuple(target_axes[name] for name in order)
        dims.order = tuple(
            axis for axis in dims.order if axis not in retained_order
        ) + retained_order

    def display_order(
        self, display_axes: tuple[str, str], current_order: tuple[int, ...]
    ) -> tuple[int, ...]:
        """Admit a semantic spatial pair and retain all other native axis ordering."""
        if any(axis not in self.spatial_axis_labels for axis in display_axes):
            raise ValueError(
                f"Route {self.route_key!r} display_axes must select spatial axes "
                f"from {self.spatial_axis_labels!r}, got {display_axes!r}."
            )
        dimensions = self.viewer_dimension_indices(len(current_order))
        pair = tuple(dimensions[self.axis_labels.index(axis)] for axis in display_axes)
        return tuple(axis for axis in current_order if axis not in pair) + pair

    def axis_offset(self, display_axis_index: int) -> int:
        """Return a route offset in shared display-axis coordinates."""

        try:
            projected_axis_index = self.projected_display_axis_indices.index(
                display_axis_index
            )
        except ValueError:
            return 0
        return self.projection.axis_offset(projected_axis_index)

    def align_array(self, data: np.ndarray) -> np.ndarray:
        """Insert singleton slots for semantic display axes absent from this route."""

        projected_rank = len(self.projection.projected_axis_components)
        if data.ndim < projected_rank:
            raise ValueError(
                "Napari layer data rank is smaller than its projected component rank: "
                f"shape={data.shape!r}, axes="
                f"{self.projection.projected_axis_components!r}."
            )
        aligned_stack_shape = [1] * len(self.display_axis_components)
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            aligned_stack_shape[display_index] = data.shape[projected_index]
        return data.reshape((*aligned_stack_shape, *data.shape[projected_rank:]))

    def aligned_component_shape(self) -> tuple[int, ...]:
        """Return the native layer extents owned by semantic display axes."""

        shape = [1] * len(self.display_axis_components)
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            component = self.projection.projected_axis_components[projected_index]
            shape[display_index] = len(self.projection.component_values[component])
        return tuple(shape)

    def align_coordinates(self, coordinates: np.ndarray) -> np.ndarray:
        """Insert zero-valued columns for absent semantic display axes."""

        projected_rank = len(self.projection.projected_axis_components)
        if coordinates.ndim != 2 or coordinates.shape[1] < projected_rank:
            raise ValueError(
                "Napari coordinates must be a 2-D array containing every projected "
                f"axis column; got shape {coordinates.shape!r}."
            )
        payload_coordinates = coordinates[:, projected_rank:]
        aligned_stack_coordinates = np.zeros(
            (len(coordinates), len(self.display_axis_components)),
            dtype=coordinates.dtype,
        )
        for projected_index, display_index in enumerate(
            self.projected_display_axis_indices
        ):
            aligned_stack_coordinates[:, display_index] = coordinates[
                :, projected_index
            ]
        return np.concatenate(
            (aligned_stack_coordinates, payload_coordinates),
            axis=1,
        )

    def translate(
        self,
        payload_axis_labels: tuple[str, ...] = (),
        *,
        scale: Sequence[float],
    ) -> tuple[float, ...]:
        """Place route offsets in the same native world units as layer scale."""

        offsets = (
            *(
                float(self.axis_offset(index))
                for index in range(len(self.display_axis_components))
            ),
            *(0.0 for _ in payload_axis_labels),
            0.0,
            0.0,
        )
        return tuple(
            offset * spacing for offset, spacing in zip(offsets, scale, strict=True)
        )

    def spatial_layer_kwargs(
        self,
        items: Sequence[NapariStreamLayerItem],
        payload_axis_labels: tuple[str, ...] = (),
    ) -> dict[str, LayerKwargValue]:
        """Project declared spatial calibration onto every aligned layer kind.

        Only a real three-axis source declaration calibrates projected Z.
        Acquisition selectors and internal payload bands remain dimensionless.
        """
        spacing = CommonRuntimeValue.from_values(
            item.image_metadata.source_voxel_spacing for item in items
        ).single
        if spacing is None:
            raise ValueError(
                "A native viewer route requires consistent source voxel spacing."
            )
        coordinate_kwargs = spacing.layer_coordinate_kwargs(
            (*self.display_axis_components, *payload_axis_labels, "y", "x")
        )
        return {
            **coordinate_kwargs,
            "translate": self.translate(
                payload_axis_labels, scale=coordinate_kwargs["scale"]
            ),
        }

    def label_index(
        self,
        viewer_step: int,
        axis_index: int,
        *,
        viewer_axis_origin: int = 0,
    ) -> int:
        """Project one shared-viewer coordinate into this route's local axis."""
        return (
            viewer_step + viewer_axis_origin - self.projection.axis_offset(axis_index)
        )

    def viewer_step(
        self,
        label_index: int,
        display_axis_index: int,
        *,
        viewer_axis_origin: int = 0,
    ) -> int:
        """Project one route-local label index into the shared viewer axis."""
        return label_index + self.axis_offset(display_axis_index) - viewer_axis_origin


@dataclass(slots=True)
class NapariLayerRouteStateStore:
    """Own per-layer Napari runtime state that must stay keyed together."""

    layers: dict[str, NapariLayerHandle]
    layer_titles: dict[str, str]
    layer_dimension_states: dict[str, NapariDimensionLayerState]
    layer_pending_updates: dict[str, NapariPendingLayerUpdate]
    # None identifies accepted work that failed before a route was available.
    layer_update_errors: dict[str | None, str]
    active_dimension_label_route: str | None
    layer_settlement: NapariLayerSettlementState | None
    _settlement_lock: threading.RLock = field(
        default_factory=threading.RLock,
        repr=False,
        compare=False,
    )

    @classmethod
    def empty(cls) -> NapariLayerRouteStateStore:
        return cls(
            layers={},
            layer_titles={},
            layer_dimension_states={},
            layer_pending_updates={},
            layer_update_errors={},
            active_dimension_label_route=None,
            layer_settlement=None,
        )

    def set_title(self, layer_key: str, title: str) -> None:
        self.layer_titles[layer_key] = title

    def title_for(self, layer_key: str) -> str:
        return self.layer_titles[layer_key]

    def title_collides(self, layer_key: str, title: str) -> bool:
        return any(
            other_key != layer_key and other_title == title
            for other_key, other_title in self.layer_titles.items()
        )

    def purge_route(self, layer_key: str) -> None:
        with self._settlement_lock:
            if self.layer_settlement is not None:
                self.layer_settlement.purge_route(layer_key)
            self.layer_update_errors.pop(layer_key, None)
        self.cancel_pending_update(layer_key)
        self.layers.pop(layer_key, None)
        self.layer_titles.pop(layer_key, None)
        self.layer_dimension_states.pop(layer_key, None)
        self.layer_pending_updates.pop(layer_key, None)
        if self.active_dimension_label_route == layer_key:
            self.active_dimension_label_route = None

    def dimension_state_for(self, layer_key: str) -> NapariDimensionLayerState:
        if layer_key not in self.layer_dimension_states:
            return NapariDimensionLayerState.empty()
        return self.layer_dimension_states[layer_key]

    def set_dimension_state(
        self,
        layer_key: str,
        state: NapariDimensionLayerState,
    ) -> None:
        self.layer_dimension_states[layer_key] = state

    def mounted_dimension_states(
        self,
    ) -> tuple[tuple[str, NapariDimensionLayerState], ...]:
        """Return mounted route presentations in receiver insertion order."""

        return tuple(
            (layer_key, state)
            for layer_key, state in self.layer_dimension_states.items()
            if layer_key in self.layers
        )

    def shared_display_layout(
        self, layout: ViewerComponentLayout
    ) -> ViewerComponentLayout:
        """Derive native slots from declarations of actually mounted routes."""
        mounted_layouts: list[ViewerComponentLayout] = []
        for _route, state in self.mounted_dimension_states():
            state.collect_display_layout(mounted_layouts)
        return layout.with_shared_stack_axes(tuple(mounted_layouts))

    def shared_component_values(
        self,
        tracker: ViewerRouteComponentValueTracker,
        layout: ViewerComponentLayout,
        *,
        replacement_route: str,
        additional_component_values: ComponentValues,
    ) -> ComponentValues:
        """Project mounted declarations, including axes previously shown as layers.

        The tracker owns observed stack coordinates. A newly shared stack slot
        must also include the original source declarations of mounted peers;
        those values were not stack coordinates in their former presentation.
        No route domain is mutated during this preview.
        """
        declarations = (
            additional_component_values,
            *(_item for route, state in self.mounted_dimension_states() if route != replacement_route for _item in state.for_state_shared_component_values()),
        )
        axes = layout.components_in(NapariSlots.Stack)
        return tracker.shared_values_for(
            axes,
            replacement_route=replacement_route,
            additional_component_values={
                component: [value for declaration in declarations
                            for value in declaration.get(component, ())]
                for component in axes
            },
        )

    def axis_origins_for(self, axis_labels: tuple[str, ...]) -> tuple[int, ...]:
        """Return normalized-viewer origins derived from mounted route offsets."""
        compatible_states = tuple(
            state
            for state in self.layer_dimension_states.values()
            if state.axis_labels == axis_labels
        )
        return tuple(
            min(
                (_item for state in compatible_states for _item in state.for_state_axis_origins_for(axis_index)),
                default=0,
            )
            for axis_index in range(len(axis_labels))
        )

    def set_active_dimension_label_route(self, layer_key: str | None) -> None:
        self.active_dimension_label_route = layer_key

    def cancel_pending_update(self, layer_key: str) -> bool:
        if layer_key not in self.layer_pending_updates:
            return False
        update = self.layer_pending_updates[layer_key]
        update.stop_timer()
        return True

    def set_pending_update(
        self,
        layer_key: str,
        update: NapariPendingLayerUpdate,
    ) -> None:
        with self._settlement_lock:
            if (
                self.layer_settlement is not None
                and not self.layer_settlement.awaiting_updates
            ):
                self.layer_settlement.phase.require_not_running_for_pending_update()
                self.layer_settlement = None
        self.layer_pending_updates[layer_key] = update

    def pop_pending_update(self, layer_key: str) -> NapariPendingLayerUpdate | None:
        if layer_key not in self.layer_pending_updates:
            return None
        return self.layer_pending_updates.pop(layer_key)

    def pending_update_for(
        self,
        layer_key: str,
    ) -> NapariPendingLayerUpdate | None:
        """Return the exact queued update generation for one route."""

        return self.layer_pending_updates.get(layer_key)

    def drain_pending_updates(self) -> tuple[tuple[str, NapariPendingLayerUpdate], ...]:
        updates = tuple(self.layer_pending_updates.items())
        self.layer_pending_updates.clear()
        for _, update in updates:
            update.stop_timer()
        return updates

    def begin_settlement(self) -> NapariLayerSettlementState:
        """Bind queued updates on Qt after the accepted intake barrier."""

        with self._settlement_lock:
            settlement = self.request_settlement()
            if settlement.awaiting_updates:
                settlement.bind_updates(self.drain_pending_updates())
            return settlement

    def request_settlement(
        self, *, requested: bool = True
    ) -> NapariLayerSettlementState:
        """Track intake or request its settlement, without touching Qt timers."""
        with self._settlement_lock:
            if self.layer_settlement is None:
                self.layer_settlement = NapariLayerSettlementState(None, requested=requested)
            if requested:
                self.layer_settlement.request()
            return self.layer_settlement

    def existing_settlement_progress(
        self, *, requested_only: bool = False
    ) -> ViewerSettleProgress | None:
        """Return a thread-safe snapshot without starting Qt display work."""

        with self._settlement_lock:
            settlement = self.layer_settlement
        if settlement is None or (requested_only and not settlement.requested):
            return None
        return settlement.progress()

    def reset_settlement(self, *, accepting_stream: bool = False) -> None:
        """Begin a new stream cycle after any observed terminal settlement.

        Route failures remain attached to their route until a successful update
        or clear-state. Failures without a route belong to the completed intake
        cycle; retain them until that cycle has reached settlement.
        """

        with self._settlement_lock:
            if (
                accepting_stream
                and self.layer_settlement is not None
                and self.layer_settlement.awaiting_updates
            ):
                return  # Intake continues until Qt binds this accepted cycle.
            if self.layer_settlement is not None:
                self.layer_settlement.require_retirement_boundary()
                self.layer_update_errors.pop(None, None)
            self.layer_settlement = None

    @contextmanager
    def mutation_boundary(self):
        """Serialize accepted intake and Qt retirement on the original lock."""
        with self._settlement_lock:
            yield

    def require_retirement_boundary(self) -> None:
        """Reject unresolved pending work, not known terminal failures."""
        with self._settlement_lock:
            if self.layer_pending_updates:
                raise RuntimeError("Cannot retire layers with pending updates; settle first.")
            if self.layer_settlement is not None:
                self.layer_settlement.require_retirement_boundary()

    def record_update_error(self, layer_key: str | None, error: Exception) -> None:
        """Retain a display failure, including intake without a resolved route."""

        with self._settlement_lock:
            self.layer_update_errors[layer_key] = str(error)

    def clear_update_error(self, layer_key: str) -> None:
        with self._settlement_lock:
            self.layer_update_errors.pop(layer_key, None)

    def clear_update_errors(self) -> None:
        with self._settlement_lock:
            self.layer_update_errors.clear()

    def require_updates_succeeded(self) -> None:
        failure_message = self.update_failure_message()
        if failure_message is None:
            return

        raise RuntimeError(f"Napari layer updates failed: {failure_message}")

    def update_failure_message(self) -> str | None:
        """Return recorded display failures without inventing missing routes."""

        with self._settlement_lock:
            if not self.layer_update_errors:
                return None
            return "; ".join(
                message if layer_key is None else f"{layer_key}: {message}"
                for layer_key, message in self.layer_update_errors.items()
            )

    def has_layer(self, layer_key: str) -> bool:
        return layer_key in self.layers

    def layer(self, layer_key: str) -> NapariLayerHandle:
        return self.layers[layer_key]

    def set_layer(self, layer_key: str, layer: NapariLayerHandle) -> None:
        self.layers[layer_key] = layer

    def route_for_layer(self, layer: NapariLayerHandle) -> str | None:
        """Return the authoritative route owning ``layer``, if it is streamed."""

        return next(
            (
                layer_key
                for layer_key, candidate in self.layers.items()
                if candidate is layer
            ),
            None,
        )


@dataclass(slots=True)
class NapariComponentGroupStore:
    """Own accumulated stream items by Napari layer route."""

    groups: dict[str, list[NapariStreamLayerItem]] = field(default_factory=dict)

    def producer_identities_for(self, layer_key: str) -> frozenset[StreamProducerIdentity]:
        return frozenset(
            item.producer for item in self.existing_items_for(layer_key) or ()
        )

    def items_for(self, layer_key: str) -> list[NapariStreamLayerItem]:
        if layer_key not in self.groups:
            self.groups[layer_key] = []
        return self.groups[layer_key]

    def existing_items_for(
        self,
        layer_key: str,
    ) -> list[NapariStreamLayerItem] | None:
        if layer_key not in self.groups:
            return None
        return self.groups[layer_key]

    def item_count(self, layer_key: str) -> int:
        items = self.existing_items_for(layer_key)
        if items is None:
            return 0
        return len(items)

    def purge(self, layer_key: str) -> None:
        self.groups.pop(layer_key, None)

    def clear(self) -> None:
        self.groups.clear()

    def __len__(self) -> int:
        return len(self.groups)

    def __iter__(self):
        return iter(self.groups)


@dataclass(slots=True)
class NapariLayerBatchDebouncePolicy:
    """Shared debounce policy for Napari layer updates and batch processors."""

    delay_ms: int = 1000

    def start_timer(self, timer: NapariTimerHandle) -> None:
        timer.start(self.delay_ms)

    def create_processor(
        self,
        *,
        napari_server: NapariViewerServer,
    ) -> NapariBatchProcessor:
        from polystore.streaming.receivers.napari import NapariBatchProcessor

        return NapariBatchProcessor(
            napari_server=napari_server,
        )


@dataclass(slots=True)
class NapariBatchProcessorStore:
    """Own lazy NapariBatchProcessor instances by layer key."""

    debounce_policy: NapariLayerBatchDebouncePolicy = field(
        default_factory=NapariLayerBatchDebouncePolicy
    )
    processors: dict[str, NapariBatchProcessor] = field(default_factory=dict)
    lock: threading.Lock = field(default_factory=threading.Lock)

    def purge(self, layer_key: str) -> None:
        with self.lock:
            self.processors.pop(layer_key, None)

    def get_or_create(
        self,
        *,
        layer_key: str,
        napari_server: NapariViewerServer,
    ) -> NapariBatchProcessor:
        with self.lock:
            if layer_key not in self.processors:
                self.processors[layer_key] = self.debounce_policy.create_processor(
                    napari_server=napari_server,
                )
                logger.info(
                    "NapariViewerServer: Created batch processor for layer '%s'",
                    layer_key,
                )
            return self.processors[layer_key]


class NapariShapeLabels:
    """Own validation and allocation of streamed ROI object identities."""

    MAX_LABEL: ClassVar[int] = int(np.iinfo(np.uint32).max)

    @staticmethod
    def declared_label(shape_dict: ShapePayloadMap) -> int | None:
        metadata = shape_dict.get(ViewerWireField.METADATA.value)
        if not isinstance(metadata, Mapping):
            return None
        label = metadata.get(VisualMetadataField.LABEL.value)
        if isinstance(label, np.integer):
            label = int(label)
        if isinstance(label, bool) or not isinstance(label, int):
            return None
        if label <= 0:
            raise ValueError(
                "Napari ROI shape metadata label must be a positive integer, "
                f"got {label!r}."
            )
        if label > NapariShapeLabels.MAX_LABEL:
            raise ValueError(
                "Napari ROI shape metadata label exceeds the uint32 ROI-label "
                f"domain: {label!r}."
            )
        return label

    @classmethod
    def declared_labels(
        cls,
        layer_items: Sequence[NapariStreamLayerItem],
    ) -> set[int]:
        return {
            label_id
            for item in layer_items
            for shape_dict in item.data
            if (label_id := cls.declared_label(shape_dict)) is not None
        }


@dataclass(slots=True)
class NapariShapeLabelAllocator:
    """Allocate stable fallback identities without colliding with declared labels."""

    reserved_labels: set[int]
    next_fallback_label: int = 1

    @classmethod
    def for_items(
        cls,
        layer_items: Sequence[NapariStreamLayerItem],
    ) -> NapariShapeLabelAllocator:
        return cls(NapariShapeLabels.declared_labels(layer_items))

    def label_for(self, shape_dict: ShapePayloadMap) -> int:
        declared_label = NapariShapeLabels.declared_label(shape_dict)
        if declared_label is not None:
            return declared_label
        while self.next_fallback_label in self.reserved_labels:
            self.next_fallback_label += 1
        label = self.next_fallback_label
        self.next_fallback_label += 1
        return label


@dataclass(slots=True)
class NapariShapeFeatureColumns:
    """Accumulate native feature columns without materializing row mirrors."""

    values: dict[str, list[object]] = field(default_factory=dict)
    row_count: int = 0

    def append(
        self,
        metadata: Mapping[str, ShapePayloadValue],
        *,
        label: int,
        path: str,
        element_identity: str,
    ) -> None:
        """Append one metadata row while preserving first-seen column order."""

        for column_values in self.values.values():
            column_values.append(None)
        for name, value in ROIArchiveSourceMetadata.feature_metadata(metadata).items():
            if name in (
                ObjectArtifactSubjectBinding.SUBJECT_FEATURE,
                ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE,
            ):
                continue
            self._set_last(str(name), NapariShapeLayerPayload._feature_value(value))
        self._set_last(VisualMetadataField.LABEL.value, label)
        self._set_last(ViewerWireField.PATH.value, path)
        self._set_last(NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE, element_identity)
        self.row_count += 1

    def _set_last(self, name: str, value: object) -> None:
        if name not in self.values:
            self.values[name] = [None] * self.row_count + [value]
            return
        self.values[name][-1] = value


@dataclass(frozen=True)
class NapariShapeColorProjection:
    """One authoritative label-to-color projection for a Shapes payload."""

    cycle: list[tuple[float, float, float, float]]
    member_colors: list[tuple[float, float, float, float]]

    @classmethod
    def from_labels(
        cls,
        labels: Sequence[object],
    ) -> NapariShapeColorProjection:
        """Build the cycle and member projection in one label-domain pass."""

        label_order = tuple(dict.fromkeys(labels))
        golden_ratio_conjugate = 0.618033988749895
        cycle = [
            (
                *colorsys.hsv_to_rgb(
                    (int(label) * golden_ratio_conjugate) % 1.0,
                    0.78,
                    1.0,
                ),
                1.0,
            )
            for label in label_order
        ]
        colors_by_label = dict(zip(label_order, cycle))
        return cls(
            cycle=cycle,
            member_colors=[colors_by_label[label] for label in labels],
        )


@dataclass(frozen=True)
class NapariShapeLayerPayload:
    """Native N-D Napari Shapes data assembled from streamed ROI payloads."""

    data: list[np.ndarray]
    shape_types: list[ShapeType]
    features: dict[str, list[object]]
    ndim: int
    result_metadata: dict[str, object] = field(default_factory=dict)

    @property
    def color_projection(self) -> NapariShapeColorProjection:
        """Project the payload's authoritative labels to one color domain."""

        labels = self.features.get(VisualMetadataField.LABEL.value, ())
        return NapariShapeColorProjection.from_labels(labels)

    def chunks(
        self,
        *,
        max_shape_count: int,
        max_vertex_count: int,
    ) -> tuple[NapariShapeLayerPayload, ...]:
        """Partition members in order into bounded native Shapes work units."""

        if max_shape_count <= 0 or max_vertex_count <= 0:
            raise ValueError("Napari Shapes chunk limits must be positive.")
        if not self.data:
            return (self,)

        bounds: list[tuple[int, int]] = []
        start = 0
        vertex_count = 0
        for index, coordinates in enumerate(self.data):
            member_vertex_count = max(1, len(coordinates))
            shape_limit_reached = index - start >= max_shape_count
            vertex_limit_reached = (
                index > start and vertex_count + member_vertex_count > max_vertex_count
            )
            if shape_limit_reached or vertex_limit_reached:
                bounds.append((start, index))
                start = index
                vertex_count = 0
            vertex_count += member_vertex_count
        bounds.append((start, len(self.data)))
        return tuple(self._slice(start, stop) for start, stop in bounds)

    def _slice(self, start: int, stop: int) -> NapariShapeLayerPayload:
        result_metadata = dict(self.result_metadata)
        subject_ids = result_metadata.get(
            ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
        )
        if isinstance(subject_ids, tuple):
            result_metadata[ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE] = (
                subject_ids[start:stop]
            )
        return NapariShapeLayerPayload(
            data=self.data[start:stop],
            shape_types=self.shape_types[start:stop],
            features={
                name: values[start:stop] for name, values in self.features.items()
            },
            ndim=self.ndim,
            result_metadata=result_metadata,
        )

    def align_display_axes(
        self,
        presentation: NapariAxisPresentation,
    ) -> NapariShapeLayerPayload:
        """Project every ROI into the viewer's declaration-owned axis slots."""

        return NapariShapeLayerPayload(
            data=[
                presentation.align_coordinates(coordinates) for coordinates in self.data
            ],
            shape_types=self.shape_types,
            features=self.features,
            ndim=len(presentation.display_axis_components) + 2,
            result_metadata=self.result_metadata,
        )

    @classmethod
    def build(
        cls,
        *,
        layer_items: Sequence[NapariStreamLayerItem],
        axis_projection: ViewerLayerAxisProjection,
        aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
    ) -> NapariShapeLayerPayload:
        if aggregate_axis_bindings is None:
            aggregate_axis_bindings = NapariAggregateAxisBindingSet()

        shape_data: list[np.ndarray] = []
        shape_types: list[ShapeType] = []
        feature_columns = NapariShapeFeatureColumns()
        object_subject_tokens: list[object] = []
        object_subject_ids: list[object] = []
        subject_metadata_member_count = 0
        label_allocator = NapariShapeLabelAllocator.for_items(layer_items)

        for item in layer_items:
            if not isinstance(item.data, Sequence) or isinstance(
                item.data,
                (str, bytes),
            ):
                raise TypeError(
                    "Napari SHAPES payload data must be a sequence of shape mappings."
                )
            for member_index, shape_dict in enumerate(item.data):
                if not isinstance(shape_dict, Mapping):
                    raise TypeError(
                        "Napari SHAPES payload entries must be shape mappings."
                    )
                shape_type_value = shape_dict.get(ViewerWireField.TYPE.value)
                if not isinstance(shape_type_value, str) or not shape_type_value:
                    raise TypeError(
                        "Napari SHAPES payload type must be a non-empty string."
                    )
                shape_type = ShapeType(shape_type_value)
                coordinates = np.asarray(shape_dict["coordinates"], dtype=float)
                if coordinates.ndim != 2 or coordinates.shape[1] != 2:
                    raise ValueError(
                        "Napari streamed ROI coordinates must be an Nx2 YX array, "
                        f"got shape {coordinates.shape!r}."
                    )
                components = aggregate_axis_bindings.shape_component_values(
                    item,
                    shape_dict,
                )
                indices = axis_projection.coordinate_index(
                    components,
                    context="Napari shape item",
                )
                if indices:
                    prefix = np.broadcast_to(
                        np.asarray(indices, dtype=float),
                        (len(coordinates), len(indices)),
                    )
                    coordinates = np.concatenate((prefix, coordinates), axis=1)

                metadata = shape_dict.get(ViewerWireField.METADATA.value, {})
                if not isinstance(metadata, Mapping):
                    raise TypeError("Napari SHAPES payload metadata must be a mapping.")
                subject_token = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_FEATURE
                )
                subject_id = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
                )
                if subject_token is not None or subject_id is not None:
                    if subject_token is None or subject_id is None:
                        raise ValueError(
                            "OpenHCS ROI subject metadata requires both subject and ID."
                        )
                    subject_metadata_member_count += 1
                    object_subject_tokens.append(cls._feature_value(subject_token))
                    object_subject_ids.append(cls._feature_value(subject_id))
                feature_columns.append(
                    metadata,
                    label=label_allocator.label_for(shape_dict),
                    path=item.address.path,
                    element_identity=item.element_identity(member_index),
                )

                shape_data.append(coordinates)
                shape_types.append(shape_type)
        result_metadata: dict[str, object] = {}
        if subject_metadata_member_count:
            if subject_metadata_member_count != len(shape_data):
                raise ValueError(
                    "One Napari result layer cannot mix subject-bound and unbound ROIs."
                )
            subject_tokens = tuple(dict.fromkeys(object_subject_tokens))
            if len(subject_tokens) != 1:
                raise ValueError(
                    "One Napari result layer cannot mix multiple object subjects."
                )
            result_metadata = {
                ObjectArtifactSubjectBinding.SUBJECT_FEATURE: subject_tokens[0],
                ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE: tuple(
                    object_subject_ids
                ),
            }
        return cls(
            data=shape_data,
            shape_types=shape_types,
            features=feature_columns.values,
            ndim=len(axis_projection.projected_axis_components) + 2,
            result_metadata=result_metadata,
        )

    @staticmethod
    def _feature_value(value: object) -> object:
        """Keep Napari feature columns scalar while retaining metadata detail."""

        if isinstance(value, np.generic):
            return value.item()
        if value is None or isinstance(value, (str, int, float, bool)):
            return value
        return repr(value)
