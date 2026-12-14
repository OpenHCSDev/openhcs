from __future__ import annotations

import logging
import threading
from abc import ABC, abstractmethod
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import ClassVar

from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.axes.viewer_component_system import (
    ViewerStreamingDataTypeHandler,
    ViewerStreamingDataTypeHandlerMeta,
)
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerBatchContextWireField,
    ViewerBatchMessageType,
    ViewerBatchWireField,
)
from polystore.streaming.receivers.core import DebouncedBatchEngine
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerProtocolStatus

from openhcs.runtime.fiji.fiji_batch_settlement import (
    FijiActiveSettlementRoute,
    FijiBatchSettlementState,
)
from openhcs.runtime.fiji.fiji_payload_kind import FijiPayloadKind
from openhcs.runtime.fiji.fiji_payload_plane_expander import FijiSharedMemoryItemCopier
from openhcs.runtime.fiji.fiji_window_state import (
    FijiWindowItemProjection,
    FijiWindowProcessingRequest,
    FijiWindowRegistry,
)
from openhcs.runtime.fiji.fiji_wire_models import FijiHyperstackCoordinates
from openhcs.runtime.fiji.fiji_wire_payloads import (
    FijiBatchProcessingContext,
    FijiBatchWireParser,
    FijiDisplayItemContext,
    FijiImagePayload,
    FijiPayloadKindItemGroup,
    FijiWireItem,
    FijiWireValue,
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


@dataclass(frozen=True)
class FijiPayloadKindItemBuckets:
    """Mutable buckets for Fiji items keyed by registered handler type."""

    groups: tuple[FijiPayloadKindItemGroup, ...]

    @classmethod
    def for_registered_handlers(cls) -> FijiPayloadKindItemBuckets:
        return cls(
            tuple(
                FijiPayloadKindItemGroup(data_type)
                for data_type in FijiPayloadHandler.registered_data_types()
            )
        )

    def add(self, payload_kind: FijiPayloadKind, item: FijiWireItem) -> None:
        for group in self.groups:
            if group.accepts(payload_kind):
                group.add(item)
                return
        raise ValueError(f"No Fiji handler bucket for payload kind {payload_kind!r}.")

    def nonempty(self) -> tuple[FijiPayloadKindItemGroup, ...]:
        return tuple(group for group in self.groups if group.items)


@dataclass(frozen=True)
class FijiPayloadKindGroups:
    """Fiji items grouped by registered streaming payload kind."""

    buckets: FijiPayloadKindItemBuckets

    @classmethod
    def from_items(cls, items: Sequence[FijiWireItem]) -> FijiPayloadKindGroups:
        buckets = FijiPayloadKindItemBuckets.for_registered_handlers()
        for item in items:
            payload_kind = item.payload_kind
            if payload_kind is None:
                logger.warning(
                    "🔬 FIJI SERVER: Unknown data type string: %s",
                    item.payload_kind_text,
                )
                continue
            buckets.add(payload_kind, item)
        return cls(buckets)

    def dispatch(
        self,
        server: FijiViewerServerHost,
        request: FijiWindowProcessingRequest,
        coordinates: FijiHyperstackCoordinates,
        *,
        work_unit_completed: Callable[[], None] | None,
    ) -> None:
        for group in self.buckets.nonempty():
            FijiPayloadHandler.for_data_type(group.payload_stream_data_type).handle(
                FijiPayloadHandlerRequest(
                    server=server,
                    window_key=request.window_key,
                    items=group.items,
                    viewer_display_config=request.viewer_display_config,
                    coordinates=coordinates,
                    store=request.store,
                    declared_axes=request.declared_axes,
                    entries=request.entries,
                    layout=request.layout,
                    work_unit_completed=work_unit_completed,
                )
            )


@dataclass(frozen=True, slots=True)
class _FijiItemBatch:
    """Bind one Fiji wire-item batch to its dispatcher for copy, queue, and dispatch."""

    dispatcher: FijiBatchDispatcher
    items: list[FijiWireItem]

    def copy_from_shared_memory(self) -> _FijiItemBatch:
        """Copy shared-memory item payloads before acknowledging the sender."""
        return _FijiItemBatch(
            self.dispatcher,
            FijiSharedMemoryItemCopier(self.dispatcher._send_error_ack).copy(
                self.items
            ),
        )

    def queue(self, batch_context: FijiBatchProcessingContext) -> None:
        """Queue copied items for debounced batch processing."""
        self.dispatcher.settlement.queue_items(len(self.items))
        self.dispatcher.engine.enqueue(
            items=self.items,
            context={"batch_context": batch_context},
        )

    def process(
        self,
        batch_context: FijiBatchProcessingContext,
        settlement_route: FijiActiveSettlementRoute | None = None,
    ) -> None:
        """Project a copied batch into Fiji window groups and dispatch handlers."""
        if not self.items:
            return

        projection = FijiWindowItemProjection.from_items(
            self.items,
            batch_context,
        )
        projection.log_summary()

        work_unit_completed = (
            None
            if settlement_route is None
            else settlement_route.complete_work_unit
        )
        for window_key in projection.windows:
            self.dispatcher.process_window_group(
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
                _FijiItemBatch(self, items).process(batch_context, active_route)
            except Exception as error:
                active_route.fail(error)
                raise
            active_route.complete()

    def process_image_message(self, message: bytes) -> dict:
        """Parse, copy, and queue one incoming Fiji batch message."""

        try:
            data = json.loads(message.decode("utf-8"))
            batch_message = FijiBatchWireParser(data).batch_message()

            logger.info(
                "📨 FIJI SERVER: Received batch message with %d items",
                len(batch_message.items),
            )

            if not batch_message.items:
                return {
                    "status": ViewerProtocolStatus.SUCCESS.value,
                    "message": "Empty batch",
                }

            _FijiItemBatch(self, batch_message.items).copy_from_shared_memory().queue(
                batch_message.processing_context(),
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

    def process_wire_items(
        self,
        *,
        items: Sequence[FijiWireValue],
        display_config: Mapping[str, FijiWireValue],
        images_dir: str | None,
        component_names_metadata: Mapping[str, FijiWireValue],
        component_value_domain: Mapping[str, Sequence[FijiWireValue]],
    ) -> None:
        """Convert raw receiver batch fields into nominal Fiji processing context."""
        batch_message = FijiBatchWireParser(
            {
                ViewerBatchWireField.TYPE.value: ViewerBatchMessageType.BATCH.value,
                ViewerBatchWireField.IMAGES.value: tuple(items),
                ViewerBatchWireField.DISPLAY_CONFIG.value: dict(display_config),
                ViewerBatchContextWireField.IMAGES_DIR.value: images_dir,
                ViewerBatchWireField.COMPONENT_NAMES_METADATA.value: dict(
                    component_names_metadata
                ),
                ViewerBatchWireField.COMPONENT_VALUE_DOMAIN.value: {
                    key: tuple(values)
                    for key, values in component_value_domain.items()
                },
            }
        ).batch_message()
        _FijiItemBatch(self, batch_message.items).process(
            batch_message.processing_context(),
        )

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
        window = self.server.windows[request.window_key].state()
        coordinate_resolution = window.resolve_coordinates(
            request.coordinate_components.collect(request.items),
        )
        coordinates = coordinate_resolution.coordinates

        coordinate_resolution.when_has_stored_dimensions(request, coordinates, logger)

        window.store_fixed_labels(request.fixed_labels)
        window.store_dimensions(coordinates)

        FijiPayloadKindGroups.from_items(request.items).dispatch(
            self.server,
            request,
            coordinates,
            work_unit_completed=work_unit_completed,
        )
