from __future__ import annotations

import threading
import weakref
from collections.abc import Callable
from contextlib import contextmanager
from dataclasses import dataclass, field

from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_system import (
    ComponentValues,
    ViewerComponentLayout,
)
from arraypipe.execution.viewer_contract_types import (
    SettlementComplete,
    ViewerSettlePhase,
    ViewerSettleProgress,
)
from arraypipe.runtime.viewer.viewer_control_protocol import (
    SettlementFailed,
    SettlementRunning,
)
from polystore.streaming_constants import StreamingDataType

from openhcs.runtime.napari.napari_axis_presentation import NapariDimensionLayerState
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariLayerHandle,
    NapariStreamLayerItem,
    NapariTimerHandle,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)
from arraypipe.runtime.viewer.viewer_route_component_tracker import ViewerRouteComponentValueTracker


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

    def for_route(self, route_key: str) -> NapariRouteSettlementHandle:
        """Bind route-scoped settlement transitions to ``route_key``."""
        return NapariRouteSettlementHandle(self, route_key)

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


@dataclass(frozen=True, slots=True)
class NapariRouteSettlementHandle:
    """Route-scoped settlement transitions bound to one ``route_key``."""

    settlement: NapariLayerSettlementState
    route_key: str

    @contextmanager
    def debounced_work_unit(self):
        """Keep pre-settlement native work observable to a first late request."""
        settlement = self.settlement
        with settlement._lock:
            if settlement.updates is not None or settlement.active_route is not None:
                raise RuntimeError(
                    "Cannot enter debounced work for a bound or active cycle."
                )
            settlement.active_route = self.route_key
            self.begin_active_work_unit()
        try:
            yield
        finally:
            with settlement._lock:
                self.complete_active_work_unit()
                settlement.active_route = None
                settlement.active_route_work_unit_count = 0

    def begin_active_work_unit(self) -> None:
        """Declare entry into one native display mutation."""
        settlement = self.settlement
        with settlement._lock:
            if settlement.active_route != self.route_key:
                raise RuntimeError(
                    f"Cannot begin Napari work for route {self.route_key!r}; active "
                    f"route is {settlement.active_route!r}."
                )
            if settlement.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {self.route_key!r} already has active work."
                )
            settlement.active_route_work_unit_active = True

    def complete_active_work_unit(self) -> None:
        """Record one bounded unit of forward progress for the active route."""
        settlement = self.settlement
        with settlement._lock:
            if settlement.active_route != self.route_key:
                raise RuntimeError(
                    f"Cannot advance Napari settlement route {self.route_key!r}; active "
                    f"route is {settlement.active_route!r}."
                )
            if not settlement.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {self.route_key!r} has no active work "
                    "unit to complete."
                )
            settlement.active_route_work_unit_active = False
            settlement.active_route_work_unit_count += 1

    def complete_active(self) -> None:
        """Record successful completion of the claimed update."""
        settlement = self.settlement
        with settlement._lock:
            if settlement.active_route != self.route_key:
                raise RuntimeError(
                    f"Cannot complete Napari settlement route {self.route_key!r}; active "
                    f"route is {settlement.active_route!r}."
                )
            if not settlement.active_route_work_unit_active:
                raise RuntimeError(
                    f"Napari settlement route {self.route_key!r} has no active work "
                    "unit to finish."
                )
            settlement.completed_update_count += 1
            settlement.active_route = None
            settlement.active_route_work_unit_count = 0
            settlement.active_route_work_unit_active = False

    def fail_active(self) -> None:
        """Record terminal failure of the claimed update."""
        settlement = self.settlement
        with settlement._lock:
            if settlement.active_route != self.route_key:
                raise RuntimeError(
                    f"Cannot fail Napari settlement route {self.route_key!r}; active route "
                    f"is {settlement.active_route!r}."
                )
            settlement.failed = True
            settlement.active_route = None
            settlement.active_route_work_unit_count = 0
            settlement.active_route_work_unit_active = False

    def purge(self) -> None:
        """Release only the retired payload references, including failed work."""
        settlement = self.settlement
        with settlement._lock:
            settlement.require_retirement_boundary()
            if settlement.updates is None:
                return  # Unbound intake owns no route payloads to purge.
            settlement.completed_update_count = sum(
                key != self.route_key
                for key, _ in settlement.updates[:settlement.completed_update_count]
            )
            settlement.updates = tuple(
                (key, update)
                for key, update in settlement.updates
                if key != self.route_key
            )


@dataclass(frozen=True, slots=True)
class NapariLayerRouteHandle:
    """Per-route Napari state operations bound to one ``layer_key``."""

    store: NapariLayerRouteStateStore
    layer_key: str

    def set_title(self, title: str) -> None:
        self.store.layer_titles[self.layer_key] = title

    def title(self) -> str:
        return self.store.layer_titles[self.layer_key]

    def title_collides(self, title: str) -> bool:
        return any(
            other_key != self.layer_key and other_title == title
            for other_key, other_title in self.store.layer_titles.items()
        )

    def purge(self) -> None:
        store = self.store
        with store._settlement_lock:
            if store.layer_settlement is not None:
                store.layer_settlement.for_route(self.layer_key).purge()
            store.layer_update_errors.pop(self.layer_key, None)
        self.cancel_pending_update()
        store.layers.pop(self.layer_key, None)
        store.layer_titles.pop(self.layer_key, None)
        store.layer_dimension_states.pop(self.layer_key, None)
        store.layer_pending_updates.pop(self.layer_key, None)
        if store.active_dimension_label_route == self.layer_key:
            store.active_dimension_label_route = None

    def dimension_state(self) -> NapariDimensionLayerState:
        if self.layer_key not in self.store.layer_dimension_states:
            return NapariDimensionLayerState.empty()
        return self.store.layer_dimension_states[self.layer_key]

    def set_dimension_state(self, state: NapariDimensionLayerState) -> None:
        self.store.layer_dimension_states[self.layer_key] = state

    def activate_dimension_labels(self) -> None:
        self.store.active_dimension_label_route = self.layer_key

    def cancel_pending_update(self) -> bool:
        if self.layer_key not in self.store.layer_pending_updates:
            return False
        self.store.layer_pending_updates[self.layer_key].stop_timer()
        return True

    def set_pending_update(self, update: NapariPendingLayerUpdate) -> None:
        store = self.store
        with store._settlement_lock:
            if (
                store.layer_settlement is not None
                and not store.layer_settlement.awaiting_updates
            ):
                store.layer_settlement.phase.require_not_running_for_pending_update()
                store.layer_settlement = None
        store.layer_pending_updates[self.layer_key] = update

    def pop_pending_update(self) -> NapariPendingLayerUpdate | None:
        if self.layer_key not in self.store.layer_pending_updates:
            return None
        return self.store.layer_pending_updates.pop(self.layer_key)

    def pending_update(self) -> NapariPendingLayerUpdate | None:
        """Return the exact queued update generation for this route."""
        return self.store.layer_pending_updates.get(self.layer_key)

    def record_update_error(self, error: Exception) -> None:
        """Retain a display failure for this route."""
        with self.store._settlement_lock:
            self.store.layer_update_errors[self.layer_key] = str(error)

    def clear_update_error(self) -> None:
        with self.store._settlement_lock:
            self.store.layer_update_errors.pop(self.layer_key, None)

    def has_layer(self) -> bool:
        return self.layer_key in self.store.layers

    def layer(self) -> NapariLayerHandle:
        return self.store.layers[self.layer_key]

    def set_layer(self, layer: NapariLayerHandle) -> None:
        self.store.layers[self.layer_key] = layer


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

    def route(self, layer_key: str) -> NapariLayerRouteHandle:
        """Bind route-scoped layer state operations to ``layer_key``."""
        return NapariLayerRouteHandle(self, layer_key)

    def clear_active_dimension_label_route(self) -> None:
        self.active_dimension_label_route = None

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
        return layout.with_shared_stack_axes(
            tuple(mounted_layouts),
            stack_slot=NapariSlots.Stack,
        )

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

    def record_unrouted_update_error(self, error: Exception) -> None:
        """Retain an intake display failure before any route was resolved."""

        with self._settlement_lock:
            self.layer_update_errors[None] = str(error)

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
