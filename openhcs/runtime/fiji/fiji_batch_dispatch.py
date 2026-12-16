from __future__ import annotations

import logging
import threading
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import ClassVar

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.axes.viewer_component_system import (
    ViewerStreamingDataTypeHandler,
    ViewerStreamingDataTypeHandlerMeta,
)
from polystore.streaming.receivers.core import DebouncedBatchEngine
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_batch_settlement import FijiBatchSettlementState
from openhcs.runtime.fiji.fiji_payload_plane_expander import (
    copy_fiji_shared_memory_items,
)
from openhcs.runtime.fiji.fiji_window_state import (
    FijiWindowItemProjection,
    FijiWindowProcessingRequest,
    FijiWindowRegistry,
)
from openhcs.runtime.fiji.fiji_wire_models import FijiHyperstackCoordinates
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiBatchProcessingContext,
    parse_fiji_batch_wire_message,
    FijiDisplayItemContext,
    FijiImagePayload,
    FijiWireItem,
)
from openhcs.runtime.viewer.fiji_display_settings import FijiDisplaySettings
import json

logger = logging.getLogger(__name__)


_ACK_ERROR = ViewerProtocolStatus.ERROR.value


class FijiViewerServerHost(ABC):
    """Nominal Fiji viewer server contract consumed by batch dispatch and payload handlers."""

    DEBOUNCE_DELAY_MS: ClassVar[int]
    MAX_DEBOUNCE_WAIT_MS: ClassVar[int]
    windows: FijiWindowRegistry

    @abstractmethod
    def send_ack(
        self,
        transfer: ImageTransferIdentity | None,
        status: str = "success",
        error: str | None = None,
    ) -> bool:
        """Return a bounded per-image ACK to its original producer incarnation."""

    @abstractmethod
    def _build_single_hyperstack(
        self,
        window_key: str,
        images: list[FijiImagePayload],
        display_config: FijiDisplaySettings,
        coordinates: FijiHyperstackCoordinates,
        component_names_metadata: ViewerComponentNameMetadata | None = None,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> object:
        """Build or update one ImageJ hyperstack from streamed image payloads."""


@dataclass(frozen=True)
class FijiPayloadHandlerRequest(FijiDisplayItemContext):
    """Typed execution request for one Fiji payload handler."""

    server: FijiViewerServerHost
    window_key: str
    items: list[FijiWireItem]
    coordinates: FijiHyperstackCoordinates
    work_unit_completed: Callable[[], None] | None

    def notify_work_unit_completed(self) -> None:
        """Invoke the optional completion callback for one streamed work unit."""
        if self.work_unit_completed is not None:
            self.work_unit_completed()


class FijiPayloadHandler(
    ViewerStreamingDataTypeHandler[FijiPayloadHandlerRequest],
    metaclass=ViewerStreamingDataTypeHandlerMeta,
):
    """Executable handler for one Fiji streaming payload kind."""


@dataclass(slots=True)
class FijiBatchDispatcher:
    """Own Fiji batch ingestion, debouncing, and window dispatch."""

    server: FijiViewerServerHost
    engine: DebouncedBatchEngine = field(init=False)
    settlement: FijiBatchSettlementState = field(
        default_factory=FijiBatchSettlementState
    )
    processing_lock: threading.Lock = field(default_factory=threading.Lock)
    hyperstack_lock: threading.Lock = field(default_factory=threading.Lock)

    def __post_init__(self) -> None:
        self.engine = DebouncedBatchEngine(
            process_fn=self.process_items_with_context,
            debounce_delay_ms=self.server.DEBOUNCE_DELAY_MS,
            max_debounce_wait_ms=self.server.MAX_DEBOUNCE_WAIT_MS,
        )

    def _send_error_ack(
        self,
        transfer: ImageTransferIdentity | None,
        error: str,
    ) -> None:
        self.server.send_ack(transfer, status=_ACK_ERROR, error=error)

    def flush(self) -> None:
        """Force immediate processing of the pending batch."""
        self.engine.flush()

    def process_items_with_context(
        self,
        items: list[FijiWireItem],
        context: Mapping[str, FijiBatchProcessingContext],
    ) -> None:
        """Batch-engine callback that unpacks context into arguments."""
        if not items:
            return
        logger.info(f"🔄 FIJI SERVER: Processing debounced batch of {len(items)} items")
        with self.processing_lock:
            active_route = self.settlement.begin_pending_update(len(items))
            try:
                batch_context = context.get("batch_context")
                if not isinstance(batch_context, FijiBatchProcessingContext):
                    raise TypeError(
                        "Fiji debounced batch context missing "
                        "FijiBatchProcessingContext."
                    )
                self._process_item_batch(items, batch_context, active_route)
            except Exception as error:
                self.settlement.fail_route(active_route, error)
                raise
            self.settlement.complete_route(active_route)

    def _process_item_batch(
        self,
        items: list[FijiWireItem],
        batch_context: FijiBatchProcessingContext,
        settlement_route: str | None = None,
    ) -> None:
        """Project a copied batch into Fiji window groups and dispatch handlers."""
        if not items:
            return
        projection = FijiWindowItemProjection.from_items(items, batch_context)
        projection.log_summary()
        work_unit_completed = (
            None
            if settlement_route is None
            else lambda: self.settlement.complete_work_unit(settlement_route)
        )
        for window_key in projection.windows:
            self.process_window_group(
                FijiWindowProcessingRequest(
                    window_key=window_key,
                    viewer_display_config=batch_context.viewer_display_config,
                    projection=projection,
                    store=batch_context.store,
                    declared_axes=batch_context.declared_axes,
                    entries=batch_context.entries,
                    layout=batch_context.layout,
                ),
                work_unit_completed=work_unit_completed,
            )

    def process_image_message(self, message: bytes) -> dict:
        """Parse, copy, and queue one incoming Fiji batch message."""

        try:
            data = json.loads(message.decode("utf-8"))
            batch_message = parse_fiji_batch_wire_message(data)

            logger.info(
                "📨 FIJI SERVER: Received batch message with %d items",
                len(batch_message.items),
            )

            if not batch_message.items:
                return {
                    "status": ViewerProtocolStatus.SUCCESS.value,
                    "message": "Empty batch",
                }

            copied_items = copy_fiji_shared_memory_items(
                batch_message.items,
                self._send_error_ack,
            )
            self.settlement.queue_items(len(copied_items))
            self.engine.enqueue(
                items=copied_items,
                context={"batch_context": batch_message.processing_context()},
            )

            return {
                "status": ViewerProtocolStatus.SUCCESS.value,
                "message": "Data copied, queued for processing",
            }

        except (json.JSONDecodeError, UnicodeDecodeError, LookupError, OSError, RuntimeError, TypeError, ValueError) as e:
            logger.error(
                f"📨 FIJI SERVER: Error processing message: {e}", exc_info=True
            )
            return {"status": "error", "message": str(e)}

    def process_window_group(
        self,
        request: FijiWindowProcessingRequest,
        *,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Process all items for one Fiji window group."""
        with self.hyperstack_lock:
            self.process_window_group_locked(
                request,
                work_unit_completed=work_unit_completed,
            )

    def process_window_group_locked(
        self,
        request: FijiWindowProcessingRequest,
        *,
        work_unit_completed: Callable[[], None] | None = None,
    ) -> None:
        """Process a Fiji window group while the hyperstack lock is held."""
        window = self.server.windows.state(request.window_key)
        coordinates = window.resolve_coordinates(
            request.coordinate_components.collect(request.items),
            logger,
        )

        window.store_fixed_labels(request.fixed_labels)
        window.store_dimensions(coordinates)

        groups: dict[object, list[FijiWireItem]] = {
            data_type: []
            for data_type in FijiPayloadHandler.registered_data_types()
        }
        for item in request.items:
            payload_kind = item.payload_kind
            if payload_kind is None:
                logger.warning(
                    "🔬 FIJI SERVER: Unknown data type string: %s",
                    item.payload_kind_text,
                )
                continue
            bucket = groups.get(payload_kind.streaming_data_type)
            if bucket is None:
                raise ValueError(
                    f"No Fiji handler bucket for payload kind {payload_kind!r}."
                )
            bucket.append(item)
        for data_type in FijiPayloadHandler.registered_data_types():
            group_items = groups[data_type]
            if not group_items:
                continue
            FijiPayloadHandler.for_data_type(data_type).handle(
                FijiPayloadHandlerRequest(
                    server=self.server,
                    window_key=request.window_key,
                    items=group_items,
                    viewer_display_config=request.viewer_display_config,
                    coordinates=coordinates,
                    store=request.store,
                    declared_axes=request.declared_axes,
                    entries=request.entries,
                    layout=request.layout,
                    work_unit_completed=work_unit_completed,
                )
            )
