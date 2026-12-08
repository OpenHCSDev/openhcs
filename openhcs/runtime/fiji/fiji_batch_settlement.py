from __future__ import annotations

import logging
import threading
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field

import numpy as np
from polystore.streaming import StreamingSharedMemoryAuthority
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis
from openhcs.runtime.fiji.fiji_wire_payloads import FijiWireItem, FijiWireValue
from openhcs.runtime.viewer.declared_axes import DeclaredAxes
from openhcs.runtime.viewer.viewer_component_coordinates import ComponentValue
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentValueDomainPayload
from openhcs.runtime.viewer.viewer_component_metadata import ViewerComponentMetadataNormalizer
from openhcs.runtime.viewer.viewer_contract_types import (
    SettlementComplete,
    ViewerSettleProgress,
)
from openhcs.runtime.viewer.viewer_control_protocol import (
    SettlementFailed,
    SettlementRunning,
)


logger = logging.getLogger(__name__)


@dataclass(slots=True)
class FijiBatchSettlementState:
    """Own queued and active Fiji display-batch settlement progress."""

    _lock: threading.Lock = field(default_factory=threading.Lock)
    _pending_item_count: int = 0
    _active_update: bool = False
    _active_item_count: int = 0
    _completed_update_count: int = 0
    _total_update_count: int = 0
    _active_route: str | None = None
    _active_route_work_unit_count: int = 0
    _route_serial: int = 0
    _failure_message: str | None = None

    def queue_items(self, item_count: int) -> None:
        """Record exact pending items independently of debounce drain timing."""

        if item_count <= 0:
            raise ValueError("Fiji settlement queue item count must be positive.")
        with self._lock:
            self._pending_item_count += item_count
            self._total_update_count += item_count

    def begin_pending_update(self, item_count: int) -> str:
        """Claim the exact pending debounce aggregate for native processing."""

        if item_count <= 0:
            raise ValueError("Fiji settlement active item count must be positive.")
        with self._lock:
            if self._active_update:
                raise RuntimeError(
                    f"Fiji settlement route {self._active_route!r} is already active."
                )
            if item_count > self._pending_item_count:
                raise RuntimeError(
                    f"Fiji settlement cannot claim {item_count} item(s); only "
                    f"{self._pending_item_count} are pending."
                )
            self._pending_item_count -= item_count
            self._active_update = True
            self._active_item_count = item_count
            self._route_serial += 1
            self._active_route = f"fiji-display-batch-{self._route_serial}"
            self._active_route_work_unit_count = 0
            return self._active_route

    def complete_active_work_unit(self, route: str) -> None:
        """Record one bounded native Fiji work unit."""

        with self._lock:
            self._require_active_route(route)
            self._active_route_work_unit_count += 1

    def complete_active_update(self, route: str) -> None:
        """Release one successfully rendered debounce aggregate."""

        with self._lock:
            self._require_active_route(route)
            self._active_update = False
            self._completed_update_count += self._active_item_count
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0

    def fail_active_update(self, route: str, error: Exception) -> None:
        """Retain a terminal native-rendering failure for settle callers."""

        with self._lock:
            self._require_active_route(route)
            self._active_update = False
            self._active_item_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0
            self._failure_message = str(error)

    def progress(self) -> ViewerSettleProgress:
        """Project the thread-safe Fiji state onto the shared settle contract."""

        with self._lock:
            if self._failure_message is not None:
                phase = SettlementFailed
            elif (
                self._completed_update_count == self._total_update_count
                and not self._pending_item_count
                and not self._active_update
            ):
                phase = SettlementComplete
            else:
                phase = SettlementRunning
            return ViewerSettleProgress.classified(
                phase=phase,
                completed_update_count=self._completed_update_count,
                total_update_count=self._total_update_count,
                active_route=self._active_route,
                active_route_work_unit_count=(
                    self._active_route_work_unit_count
                    if self._active_route is not None
                    else 0
                ),
            )

    def failure_message(self) -> str | None:
        """Return the retained native-rendering failure, if any."""

        with self._lock:
            return self._failure_message

    def reset(self) -> None:
        """Reset terminal settlement state before a new persistent-viewer run."""

        with self._lock:
            if self._pending_item_count or self._active_update:
                raise RuntimeError(
                    "Cannot reset Fiji settlement while display work is pending "
                    "or active."
                )
            self._active_item_count = 0
            self._completed_update_count = 0
            self._total_update_count = 0
            self._active_route = None
            self._active_route_work_unit_count = 0
            self._failure_message = None

    def _require_active_route(self, route: str) -> None:
        if not self._active_update or self._active_route != route:
            raise RuntimeError(
                f"Cannot advance Fiji settlement route {route!r}; active route "
                f"is {self._active_route!r}."
            )


@dataclass(frozen=True)
class FijiPayloadLocalPlaneExpander:
    """Project one ordered payload-local plane axis into scalar Fiji items."""

    declared_axes: DeclaredAxes

    def expand_items(
        self,
        items: Sequence[FijiWireItem],
    ) -> list[FijiWireItem]:
        return [projected for item in items for projected in self.expand_item(item)]

    def expand_item(self, item: FijiWireItem) -> tuple[FijiWireItem, ...]:
        domain = self._plane_component_domain(item)
        if not domain.entries:
            return (item,)
        if len(domain.entries) != 1:
            raise ValueError(
                "Fiji payload-local plane projection requires exactly one "
                "component declaration."
            )
        self._require_plane_axis(item)
        entry = domain.entries[0]
        if not entry.values:
            raise ValueError(
                "Fiji payload-local plane projection requires at least one "
                f"coordinate for component {entry.component!r}."
            )
        self._require_consistent_scalar_metadata(item, entry.component, entry.values)

        if ViewerWireField.DATA.value not in item.payload:
            if len(entry.values) != 1:
                raise ValueError(
                    "Fiji cannot project a multi-plane component declaration "
                    "without an image payload."
                )
            return (
                self._project_metadata_item(
                    item,
                    component=entry.component,
                    value=entry.values[0],
                ),
            )

        data = item.data
        if data.ndim < 3:
            raise ValueError(
                "Fiji payload-local plane projection requires an image with a "
                f"leading plane axis, got shape {data.shape!r}."
            )
        if data.shape[0] != len(entry.values):
            raise ValueError(
                "Fiji payload-local plane coordinate count does not match the "
                f"leading image axis: {len(entry.values)} != {data.shape[0]}."
            )
        return tuple(
            self._project_plane_item(
                item,
                component=entry.component,
                value=value,
                data=data[index],
            )
            for index, value in enumerate(entry.values)
        )

    def _plane_component_domain(
        self, item: FijiWireItem
    ) -> ViewerComponentValueDomainPayload:
        raw_domain = item.payload.get(ViewerWireField.PLANE_COMPONENT_VALUES.value)
        if raw_domain is None:
            return ViewerComponentValueDomainPayload.empty()
        if not isinstance(raw_domain, Mapping):
            raise TypeError("Fiji item plane_component_values field must be a mapping.")
        return ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
            raw_domain,
            declared_axes=self.declared_axes,
            context="Fiji image plane component values",
        )

    @staticmethod
    def _require_plane_axis(item: FijiWireItem) -> type[RuntimePlaneAxis]:
        raw_axis = item.payload.get(ViewerWireField.PLANE_AXIS.value)
        if raw_axis is None:
            raise ValueError(
                "Fiji payload-local plane component declaration requires plane_axis."
            )
        try:
            return RuntimePlaneAxis.named(raw_axis)
        except (TypeError, ValueError) as error:
            raise ValueError(
                f"Unsupported Fiji payload-local plane axis {raw_axis!r}."
            ) from error

    def _require_consistent_scalar_metadata(
        self,
        item: FijiWireItem,
        component: str,
        values: Sequence[ComponentValue],
    ) -> None:
        if component not in item.metadata:
            return
        normalized = ViewerComponentMetadataNormalizer(self.declared_axes).normalize_value(
            component,
            item.metadata[component],
        )
        if len(values) != 1 or normalized != values[0]:
            raise ValueError(
                "Fiji item scalar metadata conflicts with its payload-local "
                f"plane component {component!r}."
            )

    @staticmethod
    def _projected_payload(
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> dict[str, FijiWireValue]:
        payload = item.payload.copy()
        metadata = dict(item.metadata)
        metadata[component] = value
        payload[ViewerWireField.METADATA.value] = metadata
        payload.pop(ViewerWireField.PLANE_AXIS.value, None)
        payload.pop(ViewerWireField.PLANE_COMPONENT_VALUES.value, None)
        return payload

    @classmethod
    def _project_metadata_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
    ) -> FijiWireItem:
        return FijiWireItem(
            cls._projected_payload(item, component=component, value=value)
        )

    @classmethod
    def _project_plane_item(
        cls,
        item: FijiWireItem,
        *,
        component: str,
        value: ComponentValue,
        data: np.ndarray,
    ) -> FijiWireItem:
        payload = cls._projected_payload(item, component=component, value=value)
        payload[ViewerWireField.DATA.value] = data
        return FijiWireItem(payload)


@dataclass(frozen=True)
class FijiSharedMemoryItemCopier:
    """Copy shared-memory Fiji image payloads into local process memory."""

    send_error_ack: Callable[[ImageTransferIdentity | None, str], None]

    def copy(self, items: Sequence[FijiWireItem]) -> list[FijiWireItem]:
        copied_items = []
        for item in items:
            shared_memory_spec = item.shared_memory
            if shared_memory_spec is None:
                copied_items.append(item)
                continue

            try:
                data = StreamingSharedMemoryAuthority.copy_sender_owned_array(
                    name=shared_memory_spec.name,
                    shape=shared_memory_spec.shape,
                    dtype=shared_memory_spec.dtype,
                )
                copied_items.append(item.with_local_data(data))
                logger.debug(
                    "📋 FIJI SERVER: Copied image data from shared memory %s",
                    shared_memory_spec.name,
                )
            except Exception as error:
                logger.error(
                    "📋 FIJI SERVER: Failed to copy from shared memory %s: %s",
                    shared_memory_spec.name,
                    error,
                )
                self.send_error_ack(item.transfer, str(error))
        return copied_items


@dataclass(frozen=True)
class FijiRoiManagerProvider:
    """Create or retrieve the ImageJ ROI manager on the correct thread."""

    def manager(self):
        import scyjava as sj

        RoiManager = sj.jimport("ij.plugin.frame.RoiManager")
        roi_manager = RoiManager.getInstance()
        if roi_manager is not None:
            return roi_manager

        roi_manager_holder = [None]
        self.invoke_on_event_dispatch_thread(
            lambda: roi_manager_holder.__setitem__(0, RoiManager())
        )
        return roi_manager_holder[0]

    def add_rois(self, roi_manager, java_rois: Sequence[object]) -> None:
        """Apply one bounded ROI-manager mutation on Swing's event thread."""

        def add_work_unit() -> None:
            for java_roi in java_rois:
                roi_manager.addRoi(java_roi)

        self.invoke_on_event_dispatch_thread(add_work_unit)

    def show(self, roi_manager) -> None:
        """Show the ROI manager on Swing's event thread."""

        self.invoke_on_event_dispatch_thread(lambda: roi_manager.setVisible(True))

    @staticmethod
    def invoke_on_event_dispatch_thread(action: Callable[[], None]) -> None:
        """Run one bounded ImageJ UI mutation on Swing's event thread."""

        import scyjava as sj

        try:
            from jpype import JImplements, JOverride
        except ImportError:
            logger.warning(
                "JPype not available; running Fiji UI work without EDT dispatch."
            )
            action()
            return

        SwingUtilities = sj.jimport("javax.swing.SwingUtilities")
        if SwingUtilities.isEventDispatchThread():
            action()
            return

        @JImplements("java.lang.Runnable")
        class FijiUiWorkUnit:
            @JOverride
            def run(self):
                action()

        SwingUtilities.invokeAndWait(FijiUiWorkUnit())
