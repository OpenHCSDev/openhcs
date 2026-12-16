from __future__ import annotations

import logging
from collections.abc import Callable, Mapping
from concurrent.futures import Future
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, replace
from typing import ClassVar, Sequence

from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_metadata import ViewerComponentNameMetadata
from arraypipe.axes.viewer_component_system import (
    ComponentValues,
    ViewerComponentLayout,
    ViewerStreamingDataTypeHandler,
    ViewerStreamingDataTypeHandlerMeta,
)
from arraypipe.runtime.viewer.viewer_layer_projection import (
    ViewerLayerAxisProjection,
    ViewerLayerAxisProjector,
)
from arraypipe.runtime.viewer.viewer_measurement_controls import ViewerResultElementCoordinates
from arraypipe.runtime.viewer.viewer_route_component_tracker import ViewerLayerAxisProjectionRequestBuilder

from openhcs.runtime.napari.napari_aggregate_axis_bindings import (
    build_napari_aggregate_axis_bindings,
    NapariAggregateAxisBindingSet,
)
from openhcs.runtime.napari.napari_axis_presentation import NapariAxisPresentation
from openhcs.runtime.napari.napari_layer_kinds import (
    NapariLayerKind,
    create_or_update_napari_layer,
    mount_napari_layer,
)
from openhcs.runtime.napari.napari_layer_route_state import (
    NapariPendingLayerUpdate,
)
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    LayerKwargValue,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_models import (
    NapariImmediateLayerDisplayWork,
    NapariLayerDisplayWork,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)
from openhcs.runtime.napari.napari_viewer_models import NAPARI_SETTLEMENT_UPDATE_YIELD_MS
from openhcs.runtime.napari.napari_layer_route_state import NapariLayerSettlementState
from qtpy.QtCore import QTimer
from polystore.streaming_constants import StreamingDataType
from arraypipe.execution.viewer_contract_types import ViewerSettleProgress
from functools import partial

from openhcs.runtime.napari.napari_axis_presentation import (
    DimensionLabelMap,
    NapariDimensionLayerState,
)
from openhcs.runtime.napari.napari_viewer_models import (
    NapariDimensionLabelRouteResolution,
    NapariDimensionLabelRouteSource,
)

logger = logging.getLogger(__name__)

class NapariDimensionLabelOverlayController:
    """Store, resolve, and apply Napari dimension labels and overlay text."""

    def __init__(self, server: object) -> None:
        self.server = server
        self._dimension_label_handler_connected = False
        self._layer_selection_handler_connected = False

    def store_labels(
        self,
        presentation: NapariAxisPresentation,
        *,
        display_config: NapariDisplaySettings | None = None,
    ) -> tuple[str, ...] | None:
        """Validate and store semantic axis labels for one streamed layer route."""
        invalid_labels = [
            label for label in presentation.payload_axis_labels if not isinstance(label, str)
        ]
        if invalid_labels:
            raise TypeError(
                "payload_axis_labels must contain semantic axis-name strings; "
                f"got {invalid_labels!r}."
            )
        axis_projection = presentation.projection
        invalid_offsets = [
            offset for offset in axis_projection.axis_offsets if not isinstance(offset, int)
        ]
        if invalid_offsets:
            raise TypeError(
                "axis_offsets must contain integer coordinate offsets; "
                f"got {invalid_offsets!r}."
            )
        axis_labels = presentation.axis_labels
        component_names_metadata = self.server.component_name_metadata
        scalar_labels = component_names_metadata.scalar_labels(
            axis_projection.scalar_component_values
        )
        route = self.server.layer_route_state.route(presentation.route_key)
        if display_config is None:
            display_config = route.dimension_state().display_config
        if axis_projection.projected_axis_components:
            logger.info(
                "🔬 NAPARI PROCESS: Built axis_labels=%s for projected_axis_components=%s",
                axis_labels,
                axis_projection.projected_axis_components,
            )
            labels: DimensionLabelMap = {
                component: component_names_metadata.axis_labels(
                    component,
                    axis_projection.component_values[component],
                )
                for component in axis_projection.projected_axis_components
            }
        else:
            labels = {}
        route.set_dimension_state(
            NapariDimensionLayerState(
                labels=labels,
                scalar_labels=scalar_labels,
                presentation=presentation,
                display_config=display_config,
            ),
        )
        return axis_labels

    def _viewer_ndim(self) -> int:
        ndim = self.server.viewer.dims.ndim
        try:
            return int(ndim)
        except (TypeError, ValueError):
            raise TypeError(f"Napari viewer dims.ndim must be int-like, got {ndim!r}.")

    def resolve_route(
        self,
        updated_route_key: str | None = None,
    ) -> NapariDimensionLabelRouteResolution:
        """Resolve which route currently owns Napari dimension labels."""
        viewer_ndim = self._viewer_ndim()
        current_step = tuple(int(step) for step in self.server.viewer.dims.current_step)
        selected_route_key = None
        active_layer = self.server.viewer.layers.selection.active
        if active_layer is not None:
            selected_route_key = next(
                (
                    layer_key
                    for layer_key, layer in self.server.layer_route_state.layers.items()
                    if layer is active_layer
                ),
                None,
            )
            if selected_route_key is None:
                return NapariDimensionLabelRouteSource.ACTIVE_NON_OPENHCS_LAYER.resolution()

        if updated_route_key is not None and self._route_matches_viewer_context(
            updated_route_key,
            viewer_ndim,
            current_step,
        ):
            return NapariDimensionLabelRouteSource.UPDATED_OPENHCS_LAYER.resolution(
                updated_route_key
            )

        if selected_route_key is not None and self._route_matches_viewer_context(
            selected_route_key,
            viewer_ndim,
            current_step,
        ):
            return NapariDimensionLabelRouteSource.SELECTED_OPENHCS_LAYER.resolution(
                selected_route_key
            )

        route_key = self.server.layer_route_state.active_dimension_label_route
        if route_key is not None and self._route_matches_viewer_context(
            route_key, viewer_ndim, current_step
        ):
            return NapariDimensionLabelRouteSource.ACTIVE_STREAM.resolution(route_key)

        for route_key in reversed(
            tuple(self.server.layer_route_state.layer_dimension_states)
        ):
            if self._route_matches_viewer_context(
                route_key,
                viewer_ndim,
                current_step,
            ):
                return NapariDimensionLabelRouteSource.COMPATIBLE_STREAM.resolution(
                    route_key
                )

        return NapariDimensionLabelRouteSource.MISSING.resolution()

    def _route_matches_viewer_context(
        self,
        route_key: str,
        viewer_ndim: int,
        current_step: tuple[int, ...],
    ) -> bool:
        route_state = self.server.layer_route_state
        route = route_state.route(route_key)
        if not route.has_layer() or not route.layer().visible:
            return False
        state = route.dimension_state()
        axis_labels = state.axis_labels
        viewer_axis_origins = route_state.axis_origins_for(axis_labels)
        return (
            bool(axis_labels)
            and len(axis_labels) == viewer_ndim
            and state.describes_current_step(current_step, viewer_axis_origins)
        )

    def setup_for_layer(self, layer_key: str) -> None:
        if not self.server.viewer:
            return

        route = self.server.layer_route_state.route(layer_key)
        state = route.dimension_state()
        if not state.axis_labels:
            return

        self._connect_handlers()
        resolution = self.resolve_route(layer_key)
        if resolution.source.unresolved:
            if self._apply_axis_labels(layer_key, state):
                route.activate_dimension_labels()
                self.server.viewer.text_overlay.text = self._dimension_label_text(state)
                logger.info(
                    "🔬 NAPARI PROCESS: Applied route-local axis labels for %s "
                    "without a current value-label overlay.",
                    layer_key,
                )
            return
        self._apply_resolution(resolution)
        logger.info(
            "🔬 NAPARI PROCESS: Active dimension label route resolved to %s (%s)",
            resolution.route_key,
            resolution.source.description,
        )

    def _connect_handlers(self) -> None:
        self._connect_dimension_label_handler()
        self._connect_layer_selection_handler()

    def _connect_dimension_label_handler(self) -> None:
        if self._dimension_label_handler_connected:
            return

        try:
            current_step_event = self.server.viewer.dims.events.current_step
            current_step_event.connect(self._update_overlay)
            self._dimension_label_handler_connected = True
        except Exception as e:
            logger.warning(
                f"🔬 NAPARI PROCESS: Failed to setup dimension label handler: {e}"
            )

    def _connect_layer_selection_handler(self) -> None:
        if self._layer_selection_handler_connected:
            return

        try:
            active_layer_event = self.server.viewer.layers.selection.events.active
            active_layer_event.connect(self._update_overlay)
            self._layer_selection_handler_connected = True
        except Exception as e:
            logger.debug(
                f"🔬 NAPARI PROCESS: Failed to setup active-layer label handler: {e}"
            )

    def _update_overlay(self, event=None) -> None:
        del event
        try:
            self.refresh()
        except Exception as e:
            logger.debug(f"🔬 NAPARI PROCESS: Error updating dimension label: {e}")

    def refresh(self) -> None:
        """Resolve labels from the viewer's current selection and dimensions."""
        if not self.server.viewer:
            return
        self._connect_handlers()
        self._apply_resolution(self.resolve_route())

    def _apply_resolution(
        self,
        resolution: NapariDimensionLabelRouteResolution,
    ) -> None:
        route_key = resolution.route_key
        overlay_text = ""
        if route_key is None:
            self.server.layer_route_state.clear_active_dimension_label_route()
        else:
            route = self.server.layer_route_state.route(route_key)
            route.activate_dimension_labels()
            state = route.dimension_state()
            self._apply_axis_labels(route_key, state)
            overlay_text = self._dimension_label_text(state)
        self.server.viewer.text_overlay.text = overlay_text

    def _apply_axis_labels(
        self,
        layer_key: str,
        state: NapariDimensionLayerState,
    ) -> bool:
        axis_labels = state.axis_labels
        if not axis_labels:
            return False
        ndim = self._viewer_ndim()
        if len(axis_labels) != ndim:
            logger.warning(
                "🔬 NAPARI PROCESS: Refusing axis_labels=%s for route %s because "
                "active viewer ndim is %s.",
                axis_labels,
                layer_key,
                ndim,
            )
            return False
        self.server.viewer.dims.axis_labels = axis_labels
        return True

    def _dimension_label_text(self, state: NapariDimensionLayerState) -> str:
        current_step = tuple(int(step) for step in self.server.viewer.dims.current_step)
        label_parts = state.label_parts_for_current_step(
            current_step,
            self.server.layer_route_state.axis_origins_for(state.axis_labels),
        )
        if label_parts is None:
            return ""
        return " | ".join(label_parts)



try:
    import napari
except ImportError:
    napari = None


logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class NapariLayerDisplayRequest:
    """Typed request for displaying one Napari route with one stream data type."""

    pipeline: NapariLayerDisplayPipeline
    items: list[NapariStreamLayerItem]
    presentation: NapariAxisPresentation
    display_config: NapariDisplaySettings

    def create_or_update_layer(
        self,
        *,
        layer_kind: type[NapariLayerKind],
        data: LayerData,
        layer_kwargs: Mapping[str, LayerKwargValue],
    ) -> object:
        """Create or replace the concrete Napari layer for this display request."""
        route_key = self.presentation.route_key
        layer_route_state = self.pipeline.server.layer_route_state
        self.reconcile_peers()
        layer = create_or_update_napari_layer(
            layer_kind=layer_kind,
            viewer=self.pipeline.server.viewer,
            layers=layer_route_state.layers,
            route_key=route_key,
            layer_name=layer_route_state.route(route_key).title(),
            data=data,
            layer_kwargs=layer_kwargs,
        )
        self.publish()
        return layer

    def mount_layer(self, layer: object) -> None:
        """Publish only a complete native candidate through the route owner."""
        server = self.pipeline.server
        self.reconcile_peers()
        mount_napari_layer(
            viewer=server.viewer,
            layers=server.layer_route_state.layers,
            route_key=self.presentation.route_key,
            layer=layer,
        )
        self.publish()

    def publish(self) -> None:
        """Move accepted items and their declared domain to mounted ownership."""
        route_key = self.presentation.route_key
        self.pipeline.server.component_groups.groups[route_key] = self.items
        self.pipeline.display_axis_projection(
            route_key,
            self.presentation.axis_projection_semantics(),
            self.items,
            self.presentation.aggregate_axis_bindings,
        )
        self.pipeline.dimension_label_overlay.store_labels(
            self.presentation,
            display_config=self.display_config,
        )

    def reconcile_peers(self) -> None:
        self.pipeline.reconcile_mounted_axis_projections(
            updated_route_key=self.presentation.route_key,
            display_layout=self.presentation.layout,
            viewer_component_values=self.pipeline.server.layer_route_state.shared_component_values(
                self.pipeline.server.component_values,
                self.presentation.layout,
                replacement_route=self.presentation.route_key,
                additional_component_values=self.presentation.component_values(),
            ),
        )


@dataclass(frozen=True)
class NapariRematerializationRequest(NapariLayerDisplayRequest):
    """The original reconciliation traversal already owns every survivor."""

    original_presentation: NapariAxisPresentation
    native_frame: napari.components.Dims

    @property
    def slots_changed(self) -> bool:
        return (
            self.presentation.display_axis_components
            != self.original_presentation.display_axis_components
        )

    @property
    def requires_rematerialization(self) -> bool:
        return (
            self.slots_changed
            or self.presentation.aligned_component_shape()
            != self.original_presentation.aligned_component_shape()
        )

    @property
    def requires_explicit_rematerialization(self) -> bool:
        return self.requires_rematerialization and not self.slots_changed

    @contextmanager
    def preserve_native_presentation(self):
        """Only changed geometry/coordinates need remount selection acceptance.

        Untouched routes may legitimately hold hidden, off-slice native rows.
        Their unchanged membership is not a new rematerialized selection.
        """
        if (
            self.requires_rematerialization
            or self.presentation.projection != self.original_presentation.projection
        ):
            handler = NapariLayerDisplayHandler.for_data_type(
                self.items[0].address.stream_layer_data_type,
            )
            with handler.preserve_native_presentation(self):
                yield
        else:
            yield

    def restore_native_frame(self) -> None:
        """Apply the one batch snapshot before native selection eligibility."""
        dims = self.pipeline.server.viewer.dims
        offset = dims.ndim - self.native_frame.ndim
        if offset < 0:
            raise ValueError("Reconciled native frame exceeds the mounted viewer rank.")
        dims.point = (*dims.point[:offset], *self.native_frame.point)
        dims.order = (*range(offset), *(axis + offset for axis in self.native_frame.order))

    def reconcile_peers(self) -> None:
        pass


class NapariLayerDisplayHandler(
    ViewerStreamingDataTypeHandler[NapariLayerDisplayRequest],
    metaclass=ViewerStreamingDataTypeHandlerMeta,
):
    """Executable display handler for one Napari stream data type."""

    title_suffix: ClassVar[str] = ""
    result_coordinate_authority: ClassVar[type[ViewerResultElementCoordinates]] = (
        ViewerResultElementCoordinates
    )

    @contextmanager
    def preserve_native_presentation(self, request: NapariLayerDisplayRequest):
        """Shared native properties survive domain pruning and remounting."""
        route_handle = request.pipeline.server.layer_route_state.route(
            request.presentation.route_key
        )
        layer = route_handle.layer()
        visible, opacity, blending = layer.visible, layer.opacity, layer.blending
        yield
        layer = route_handle.layer()
        layer.visible, layer.opacity, layer.blending = visible, opacity, blending

    def rematerialize(self, request: NapariRematerializationRequest) -> None:
        self.handle(request)
        request.restore_native_frame()

    @classmethod
    @contextmanager
    def preserve_native_presentations(cls, requests: Sequence[NapariRematerializationRequest]):
        """Capture every survivor before a peer can change its native slice.

        Retention remains on the declared handler's cooperative capabilities;
        all restores run after the shared frame and every layer are reconciled.
        """
        with ExitStack() as retention:
            for request in requests:
                retention.enter_context(request.preserve_native_presentation())
            yield

    def geometric_component_values(
        self,
        items: Sequence[NapariStreamLayerItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> ComponentValues:
        """Return component values occupied by geometry beyond item anchors."""
        return {}

    def display_work(
        self,
        request: NapariLayerDisplayRequest,
    ) -> NapariLayerDisplayWork:
        """Return the handler-owned work needed to display one route."""

        return NapariImmediateLayerDisplayWork(lambda: self.handle(request))


class NapariLayerDisplayPipeline:
    """Owns debounced Napari layer display and update routing."""

    server: object
    _display_work_by_route: dict[
        str,
        tuple[NapariPendingLayerUpdate, NapariLayerDisplayWork],
    ]
    _native_frame_waiters: dict[Future[None], Callable[[], None]]
    _native_frame_mutation_depth: int
    def __init__(self, server: object) -> None:
        self.server = server
        self.axis_projector = ViewerLayerAxisProjector()
        self.dimension_label_overlay = NapariDimensionLabelOverlayController(server)
        self._display_work_by_route: dict[
            str,
            tuple[NapariPendingLayerUpdate, NapariLayerDisplayWork],
        ] = {}
        self._native_frame_waiters: dict[Future[None], Callable[[], None]] = {}
        self._native_frame_mutation_depth = 0

    def display_axis_projection(
        self,
        layer_key: str,
        component_axis_semantics: ViewerComponentAxisSemantics,
        layer_items: list[NapariStreamLayerItem],
        aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
        *,
        publish: bool = True,
        viewer_component_values: ComponentValues | None = None,
    ) -> ViewerLayerAxisProjection:
        """Return route-local coordinates projected into the viewer axis domain."""
        if aggregate_axis_bindings is None:
            aggregate_axis_bindings = NapariAggregateAxisBindingSet()

        data_type = layer_items[0].address.stream_layer_data_type
        geometric_component_values = NapariLayerDisplayHandler.for_data_type(
            data_type
        ).geometric_component_values(layer_items, component_axis_semantics)

        projection_request = (
            ViewerLayerAxisProjectionRequestBuilder.from_component_axis_semantics(
                route_key=layer_key,
                component_axis_semantics=component_axis_semantics,
                stack_slot=NapariSlots.Stack,
                layer_items=layer_items,
                route_value_tracker=self.server.component_values,
                aggregate_component_values=aggregate_axis_bindings.component_values,
                geometric_component_values=geometric_component_values,
                publish=publish,
                viewer_component_values=viewer_component_values,
            )
        )
        return self.axis_projector.project(projection_request)

    def reconcile_mounted_axis_projections(
        self,
        *,
        updated_route_key: str | None = None,
        viewer_component_values: ComponentValues | None = None,
        display_layout: ViewerComponentLayout | None = None,
        apply: bool = True,
        rematerialize: bool = False,
    ) -> None:
        """Align mounted routes with the viewer-wide semantic coordinate domain.

        Independently streamed routes can declare different subsets of the same
        component axis.  A newly observed value may therefore change the shared
        coordinate assigned to an already mounted singleton route. Every route
        also shares the declaration-owned native axis slots. Adding stack slots
        rematerializes through the original display handler without changing
        grouping or source coordinates. Shape-neutral domain changes update the
        transform directly; other extent changes still require explicit
        rematerialization instead of leaving silently misaligned layers.
        """

        requests: list[NapariRematerializationRequest] = []
        for (
            route_key,
            state,
        ) in self.server.layer_route_state.mounted_dimension_states():
            if route_key == updated_route_key:
                continue
            items = self.server.component_groups.existing_items(route_key)
            if not items:
                continue

            current_presentation = state.presentation
            if current_presentation is not None:
                layout = self.server.layer_route_state.shared_display_layout(
                    current_presentation.layout
                )
                if display_layout is not None:
                    layout = layout.with_shared_stack_axes(
                        (display_layout,),
                        stack_slot=NapariSlots.Stack,
                    )
                axis_projection_semantics = current_presentation.for_display_layout(layout)
                aggregate_axis_bindings = build_napari_aggregate_axis_bindings(
                    items,
                    axis_projection_semantics,
                )
                projection = self.display_axis_projection(
                    route_key,
                    axis_projection_semantics,
                    items,
                    aggregate_axis_bindings,
                    publish=False,
                    viewer_component_values=viewer_component_values,
                )
                presentation = current_presentation.with_layout_projection(
                    layout=layout,
                    projection=projection,
                )
                request = NapariRematerializationRequest(
                    pipeline=self,
                    items=items,
                    presentation=presentation,
                    display_config=state.display_config,
                    original_presentation=current_presentation,
                    native_frame=self.server.viewer.dims,
                )
                if request.requires_explicit_rematerialization and not rematerialize:
                    raise ValueError(
                        "Napari shared semantic axis expansion requires route "
                        f"{route_key!r} to be rematerialized; old component shape="
                        f"{current_presentation.aligned_component_shape()!r}, new="
                        f"{presentation.aligned_component_shape()!r}."
                    )
                requests.append(request)

        if not apply or not requests:
            return
        # Capture once, before any peer changes native rank or component domain.
        # The original label/selection resolver owns the current source frame.
        current_route = self.dimension_label_overlay.resolve_route().route_key
        basis = next(
            (request for request in requests if request.presentation.route_key == current_route),
            requests[0],
        )
        native_frame = self.server.viewer.dims.copy()
        with basis.original_presentation.preserve_native_axes(
            native_frame, basis.presentation, basis.items,
        ):
            native_frame.ndim = max(native_frame.ndim, len(basis.presentation.axis_labels))
            offset = native_frame.ndim - len(basis.presentation.axis_labels)
            native_frame.axis_labels = (
                *native_frame.axis_labels[:offset], *basis.presentation.axis_labels,
            )
        requests = [replace(request, native_frame=native_frame) for request in requests]

        with NapariLayerDisplayHandler.preserve_native_presentations(requests):
            for request in requests:
                if request.requires_rematerialization:
                    NapariLayerDisplayHandler.for_data_type(
                        request.items[0].address.stream_layer_data_type
                    ).rematerialize(request)
                else:
                    layer = self.server.layer_route_state.route(
                        request.presentation.route_key
                    ).layer()
                    layer.translate = request.presentation.spatial_translate(
                        request.items, request.presentation.payload_axis_labels,
                    )
                    request.publish()
                    request.restore_native_frame()

    def display_layer_batch(
        self,
        *,
        layer_key: str,
        items: list[NapariStreamLayerItem],
        display_payload: NapariPendingLayerUpdate,
        component_names_metadata: ViewerComponentNameMetadata,
    ) -> NapariLayerDisplayWork:
        if component_names_metadata:
            self.server.component_name_metadata.merge(component_names_metadata)
        self.server.component_name_metadata.declare(display_payload.layout.declared_axes)

        if not items:
            raise ValueError(f"Napari display batch for {layer_key!r} has no items.")

        data_type = items[0].address.stream_layer_data_type
        for item in items:
            if item.address.stream_layer_data_type is not data_type:
                raise ValueError(
                    "Napari display route "
                    f"{layer_key!r} mixed data types: {data_type!r} and "
                    f"{item.address.stream_layer_data_type!r}."
                )

        aggregate_axis_bindings = build_napari_aggregate_axis_bindings(
            items,
            display_payload,
        )
        display_layout = display_payload.layout.declared_layout()
        display_layout = self.server.layer_route_state.shared_display_layout(display_layout)
        projection_semantics = display_payload.for_display_layout(display_layout)
        preview_values = self.server.layer_route_state.shared_component_values(
            self.server.component_values,
            display_layout,
            replacement_route=layer_key,
            additional_component_values=display_payload.component_values(),
        )
        self.reconcile_mounted_axis_projections(
            updated_route_key=layer_key,
            viewer_component_values=preview_values,
            display_layout=display_layout,
            apply=False,
        )
        axis_projection = self.display_axis_projection(
            layer_key,
            projection_semantics,
            items,
            aggregate_axis_bindings,
            publish=False,
            viewer_component_values=preview_values,
        )
        work = NapariLayerDisplayHandler.for_data_type(data_type).display_work(
            NapariLayerDisplayRequest(
                pipeline=self,
                items=items,
                presentation=NapariAxisPresentation(
                    entries=display_payload.entries,
                    layout=display_layout,
                    route_key=layer_key,
                    projection=axis_projection,
                    aggregate_axis_bindings=aggregate_axis_bindings,
                ),
                display_config=display_payload.display_config,
            )
        )
        logger.info(
            "🔬 NAPARI PROCESS: Prepared %d %s item(s) for layer %s",
            len(items),
            data_type.value,
            layer_key,
        )
        return work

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
        timer_handle = timer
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
        timer_handle.start(self.server.layer_batch_debounce_delay_ms)
        route_handle.set_pending_update(update)
        logger.debug(
            "🔬 NAPARI PROCESS: Scheduled update for %s in %sms",
            layer_key,
            self.server.layer_batch_debounce_delay_ms,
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

    def _schedule_work_continuation(
        self,
        update: NapariPendingLayerUpdate,
        callback: Callable[[NapariPendingLayerUpdate], None],
    ) -> None:
        QTimer.singleShot(
            NAPARI_SETTLEMENT_UPDATE_YIELD_MS,
            update.retained_callback(callback),
        )

    def _fail_applied_update(
        self,
        layer_key: str,
        error: Exception,
        *,
        kind: str,
    ) -> None:
        route_handle = self.server.layer_route_state.route(layer_key)
        route_handle.record_update_error(error)
        self._display_work_by_route.pop(layer_key, None)
        logger.exception("🔬 NAPARI PROCESS: Failed %s layer work for %s", kind, layer_key)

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
                settlement.debounced_work_unit(layer_key),
            ):
                if self._work_for_update(layer_key=layer_key, update=update).advance():
                    self._complete_scheduled_work(layer_key, update)
                    return
                self._schedule_work_continuation(
                    update, partial(self._execute_scheduled_layer_update, layer_key)
                )
        except Exception as error:
            self._fail_applied_update(layer_key, error, kind="scheduled")
            if route_handle.pending_update() is update:
                route_handle.pop_pending_update()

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

            batch_processor = self.server.get_or_create_batch_processor(layer_key)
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
            settlement.fail_active(route_key)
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
        route_handle = self.server.layer_route_state.route(route_key)
        try:
            frame.result()
            with self.native_frame_mutation():
                settlement.begin_active_work_unit(route_key)
                complete = self._work_for_update(
                    layer_key=route_key,
                    update=update,
                ).advance()
            if not complete:
                settlement.complete_active_work_unit(route_key)
                self._schedule_work_continuation(
                    update,
                    partial(self._execute_settlement_update, settlement, route_key),
                )
                return
            # Publish terminal progress only after the existing route-failure
            # check, without holding the boundary across native display work.
            with self.server.layer_route_state.mutation_boundary():
                self._display_work_by_route.pop(route_key, None)
                route_handle.clear_update_error()
                settlement.complete_active(route_key)
                self._schedule_next_settlement_update(settlement)
        except Exception as error:
            self._fail_applied_update(route_key, error, kind="settlement")
            settlement.fail_active(route_key)
