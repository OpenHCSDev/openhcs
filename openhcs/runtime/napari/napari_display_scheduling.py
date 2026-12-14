"""Native frame synchronization, debounced updates, and settlement scheduling for Napari."""

from __future__ import annotations

import logging
from collections.abc import Callable
from concurrent.futures import Future
from contextlib import contextmanager
from functools import partial
from typing import cast

from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from polystore.streaming_constants import StreamingDataType
from qtpy.QtCore import QTimer

from openhcs.runtime.napari.napari_layer_route_state import (
    NapariLayerSettlementState,
    NapariPendingLayerUpdate,
)
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_streaming_handlers import (
    NapariStreamLayerItem,
    NapariTimerHandle,
)
from openhcs.runtime.napari.napari_viewer_models import (
    NAPARI_SETTLEMENT_UPDATE_YIELD_MS,
    NapariImmediateLayerDisplayWork,
    NapariLayerDisplayWork,
)
from openhcs.runtime.viewer.napari_display_settings import NapariDisplaySettings
from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics


logger = logging.getLogger(__name__)


class NapariDisplaySchedulingMixin:
    """Native frame completion, debounced Qt updates, and settlement work orchestration."""

    server: NapariViewerServerHost
    _display_work_by_route: dict[
        str,
        tuple[NapariPendingLayerUpdate, NapariLayerDisplayWork],
    ]
    _native_frame_waiters: dict[Future[None], Callable[[], None]]
    _native_frame_mutation_depth: int

    def native_frame_applied(self, *, include_hidden: bool = False) -> bool:
        """Derive completion from native layers, not requested Dims alone."""
        viewer = self.server.require_viewer()
        return self._native_frame_mutation_depth == 0 and all(
            layer.loaded
            and (
                not layer.visible
                or layer._slice_input
                == layer._slicing_state.make_slice_input(viewer.dims)
            )
            for layer in viewer.layers
            if layer.visible or include_hidden
        )

    @staticmethod
    def native_data_objects(layer) -> tuple[object, ...]:
        # Shapes.data returns a fresh list on every access; its native member
        # arrays, not that temporary list, carry source identity. Image/Points
        # return their actual array. No pixel values are copied here.
        data = layer.data
        return tuple(data) if isinstance(data, list) else (data,)

    @classmethod
    def same_native_data_objects(cls, layer, originals) -> bool:
        current = cls.native_data_objects(layer)
        return len(current) == len(originals) and all(
            now is original for now, original in zip(current, originals)
        )

    def native_frame_completion(self, *, include_hidden: bool = False) -> Future[None]:
        """Observe QtViewer's original response consumer without polling.

        set_data follows response application and loaded-request-ID acceptance.
        No geometry, coordinates or loaded state are copied into this owner.
        """
        frame: Future[None] = Future()
        if self.native_frame_applied(include_hidden=include_hidden):
            frame.set_result(None)
            return frame
        viewer = self.server.require_viewer()
        subscriptions = []

        def applied(event=None) -> None:
            if not frame.done() and self.native_frame_applied(
                include_hidden=include_hidden
            ):
                frame.set_result(None)

        self._native_frame_waiters[frame] = applied

        def subscribe(emitter, callback) -> None:
            emitter.connect(callback)
            subscriptions.append((emitter, callback))

        def inserted(event) -> None:
            subscribe(event.value.events.set_data, applied)
            subscribe(event.value.events.visible, applied)
            applied()

        def release(completed) -> None:
            for emitter, callback in subscriptions:
                emitter.disconnect(callback)
            self._native_frame_waiters.pop(completed, None)

        frame.add_done_callback(release)
        for layer in viewer.layers:
            subscribe(layer.events.set_data, applied)
            subscribe(layer.events.visible, applied)
        subscribe(viewer.layers.events.inserted, inserted)
        subscribe(viewer.layers.events.removed, applied)
        applied()
        return frame

    @contextmanager
    def native_frame_mutation(self):
        """Commit resident streaming-array frame changes in one Qt turn.

        This local native context does not alter napari settings or ordinary
        asynchronous viewer navigation. Acceptance first awaits existing native
        work, so an older async response cannot overwrite the committed frame.
        """
        if not self.native_frame_applied(include_hidden=True):
            raise RuntimeError(
                "Native frame mutation requires applied slice acceptance."
            )
        with self.server.require_viewer()._layer_slicer.force_sync():
            self._native_frame_mutation_depth += 1
            try:
                yield
            finally:
                self._native_frame_mutation_depth -= 1
                # Native set_data events can fire inside an atomic mutation.
                # Resume accepted peers only after its selection/restores finish.
                if self._native_frame_mutation_depth == 0:
                    for applied in tuple(self._native_frame_waiters.values()):
                        applied()

    def clear_display_work(self) -> None:
        """Discard every deferred display continuation for a reset or shutdown."""

        self._display_work_by_route.clear()
        for frame in tuple(self._native_frame_waiters):
            frame.set_exception(
                RuntimeError("Viewer reset before native frame application.")
            )

    def purge_display_work(self, route_key: str) -> None:
        self._display_work_by_route.pop(route_key, None)

    def require_retirement_boundary(self) -> None:
        if self._display_work_by_route:
            raise RuntimeError("Cannot retire layers with unfinished display work.")

    def schedule_layer_update(
        self,
        layer_key: str,
        data_type: StreamingDataType,
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
        items: list[NapariStreamLayerItem],
    ) -> None:
        route_handle = self.server.layer_route_state.route(layer_key)
        if route_handle.cancel_pending_update():
            logger.debug(f"🔬 NAPARI PROCESS: Cancelled pending update for {layer_key}")
        self._display_work_by_route.pop(layer_key, None)

        timer = QTimer()
        timer.setSingleShot(True)
        timer_handle = cast(NapariTimerHandle, timer)
        update = NapariPendingLayerUpdate.from_semantics(
            timer=timer_handle,
            data_type=data_type,
            semantics=layer_axis_projection_semantics,
            display_config=display_config,
            items=items,
        )
        timer.timeout.connect(
            update.retained_callback(
                partial(self._execute_scheduled_layer_update, layer_key),
            )
        )
        self.server.layer_batch_processor_debounce_policy.start_timer(timer_handle)
        route_handle.set_pending_update(update)
        logger.debug(
            "🔬 NAPARI PROCESS: Scheduled update for %s in %sms",
            layer_key,
            self.server.layer_batch_processor_debounce_policy.delay_ms,
        )

    def _execute_scheduled_layer_update(
        self,
        layer_key: str,
        update: NapariPendingLayerUpdate,
    ) -> None:
        """Advance one debounced route in bounded Qt callbacks."""

        self.native_frame_completion(include_hidden=True).add_done_callback(
            partial(self._execute_scheduled_applied_update, layer_key, update),
        )

    def _execute_scheduled_applied_update(
        self,
        layer_key: str,
        update: NapariPendingLayerUpdate,
        frame: Future[None],
    ) -> None:
        route_handle = self.server.layer_route_state.route(layer_key)
        if route_handle.pending_update() is not update:
            return
        try:
            frame.result()
            settlement = self.server.layer_route_state.request_settlement(
                requested=False
            )
            with (
                self.native_frame_mutation(),
                settlement.for_route(layer_key).debounced_work_unit(),
            ):
                work = self._work_for_update(
                    layer_key=layer_key,
                    update=update,
                )
                if work.advance():
                    self._complete_scheduled_work(layer_key, update)
                    return
                QTimer.singleShot(
                    NAPARI_SETTLEMENT_UPDATE_YIELD_MS,
                    update.retained_callback(
                        partial(self._execute_scheduled_layer_update, layer_key)
                    ),
                )
        except Exception as error:
            route_handle.record_update_error(error)
            self._display_work_by_route.pop(layer_key, None)
            if route_handle.pending_update() is update:
                route_handle.pop_pending_update()
            logger.exception(
                "🔬 NAPARI PROCESS: Failed scheduled layer work for %s",
                layer_key,
            )
            return

    def _complete_scheduled_work(
        self,
        layer_key: str,
        update: NapariPendingLayerUpdate,
    ) -> None:
        """Release one exact debounced update after all display work completes."""

        self._display_work_by_route.pop(layer_key, None)
        route_handle = self.server.layer_route_state.route(layer_key)
        if route_handle.pending_update() is update:
            route_handle.pop_pending_update()
        route_handle.clear_update_error()

    def _work_for_update(
        self,
        *,
        layer_key: str,
        update: NapariPendingLayerUpdate,
    ) -> NapariLayerDisplayWork:
        """Return or prepare the exact handler-owned work for one update."""

        existing = self._display_work_by_route.get(layer_key)
        if existing is not None and existing[0] is update:
            return existing[1]
        work = self._execute_layer_update(
            layer_key,
            update.data_type,
            update,
        )
        self._display_work_by_route[layer_key] = (update, work)
        return work

    def _execute_layer_update(
        self,
        layer_key: str,
        data_type: StreamingDataType,
        layer_axis_projection_semantics: NapariPendingLayerUpdate,
    ) -> NapariLayerDisplayWork:
        try:
            layer_items = layer_axis_projection_semantics.items
            if not layer_items:
                logger.warning(
                    f"🔬 NAPARI PROCESS: Empty item group for {layer_key}, skipping update"
                )
                return NapariImmediateLayerDisplayWork(lambda: None)

            batch_processor = self.server.batch_processors.get_or_create(
                layer_key=layer_key,
                napari_server=self.server,
            )
            work = batch_processor.add_items(
                layer_key=layer_key,
                items=layer_items,
                display_payload=layer_axis_projection_semantics,
                component_names_metadata=self.server.component_name_metadata,
            )
            if not isinstance(work, NapariLayerDisplayWork):
                raise TypeError(
                    "Napari batch display adapter must return NapariLayerDisplayWork."
                )
            self.server.layer_route_state.route(layer_key).clear_update_error()
            return work
        except Exception as error:
            self.server.layer_route_state.route(layer_key).record_update_error(error)
            logger.exception(
                "🔬 NAPARI PROCESS: Failed to update layer %s",
                layer_key,
            )
            raise

    def settlement_progress(self) -> ViewerSettleProgress:
        """Begin or observe an incremental Qt-driven settlement cycle."""

        with self.server.layer_route_state.mutation_boundary():
            settlement = self.server.layer_route_state.request_settlement()
            # Stream acceptance uses the same boundary. No cycle can report an
            # empty completion while an accepted batch remains to be projected.
            if self.server.has_pending_stream_batches() or (
                settlement.awaiting_updates and settlement.progress().work_unit_active
            ):
                return settlement.progress()
            settlement = self.server.layer_route_state.begin_settlement()
            settlement.for_settlement_settlement_progress(self)
            return settlement.progress()

    def _schedule_next_settlement_update(
        self,
        settlement: NapariLayerSettlementState,
    ) -> None:
        if not settlement.can_schedule_next_update():
            return
        if settlement.completed_update_count == len(settlement.updates or ()):
            try:
                self.server.layer_route_state.require_updates_succeeded()
            except Exception:
                settlement.fail()
            return

        claimed_update = settlement.begin_next()
        if claimed_update is None:
            return
        route_key, update = claimed_update
        try:
            QTimer.singleShot(
                NAPARI_SETTLEMENT_UPDATE_YIELD_MS,
                update.retained_callback(
                    partial(self._execute_settlement_update, settlement, route_key)
                ),
            )
        except Exception as error:
            self.server.layer_route_state.route(route_key).record_update_error(error)
            self._display_work_by_route.pop(route_key, None)
            settlement.for_route(route_key).fail_active()
            logger.exception(
                "Failed to schedule claimed settlement route %s", route_key
            )

    def _execute_settlement_update(
        self,
        settlement: NapariLayerSettlementState,
        route_key: str,
        update: NapariPendingLayerUpdate,
    ) -> None:
        """Advance one bounded route work unit and publish genuine progress."""

        self.native_frame_completion(include_hidden=True).add_done_callback(
            partial(
                self._execute_settlement_applied_update,
                settlement,
                route_key,
                update,
            ),
        )

    def _execute_settlement_applied_update(
        self,
        settlement: NapariLayerSettlementState,
        route_key: str,
        update: NapariPendingLayerUpdate,
        frame: Future[None],
    ) -> None:
        route_settlement = settlement.for_route(route_key)
        route_handle = self.server.layer_route_state.route(route_key)
        try:
            frame.result()
            with self.native_frame_mutation():
                route_settlement.begin_active_work_unit()
                work = self._work_for_update(
                    layer_key=route_key,
                    update=update,
                )
                complete = work.advance()
            if not complete:
                route_settlement.complete_active_work_unit()
                QTimer.singleShot(
                    NAPARI_SETTLEMENT_UPDATE_YIELD_MS,
                    update.retained_callback(
                        partial(
                            self._execute_settlement_update, settlement, route_key
                        )
                    ),
                )
                return
            # Publish terminal progress only after the existing route-failure
            # check, without holding the boundary across native display work.
            with self.server.layer_route_state.mutation_boundary():
                self._display_work_by_route.pop(route_key, None)
                route_handle.clear_update_error()
                route_settlement.complete_active()
                self._schedule_next_settlement_update(settlement)
        except Exception as error:
            route_handle.record_update_error(error)
            self._display_work_by_route.pop(route_key, None)
            logger.exception(
                "🔬 NAPARI PROCESS: Failed settlement layer work for %s",
                route_key,
            )
            route_settlement.fail_active()
            return
