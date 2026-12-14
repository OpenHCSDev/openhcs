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
    NapariAggregateAxisBindingBuilder,
    NapariAggregateAxisBindingSet,
    NapariImagePayloadAxisLabelPolicy,
)
from openhcs.runtime.napari.napari_axis_presentation import NapariAxisPresentation
from openhcs.runtime.napari.napari_dimension_labels import (
    NapariDimensionLabelOverlayController,
    NapariDimensionLabelRouteResolver,
    NapariDimensionLabelStore,
)
from openhcs.runtime.napari.napari_display_scheduling import (
    NapariDisplaySchedulingMixin,
)
from openhcs.runtime.napari.napari_layer_kinds import NapariLayerKind
from openhcs.runtime.napari.napari_layer_route_state import (
    NapariPendingLayerUpdate,
)
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    LayerKwargValue,
    NapariLayerHandle,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_models import (
    _NAPARI_LAYER_UPDATES,
    NapariImmediateLayerDisplayWork,
    NapariLayerDisplayWork,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)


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
    ) -> NapariLayerHandle:
        """Create or replace the concrete Napari layer for this display request."""
        route_key = self.presentation.route_key
        layer_route_state = self.pipeline.server.layer_route_state
        self.reconcile_peers()
        layer = _NAPARI_LAYER_UPDATES.create_or_update(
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

    def mount_layer(self, layer: NapariLayerHandle) -> None:
        """Publish only a complete native candidate through the route owner."""
        server = self.pipeline.server
        self.reconcile_peers()
        _NAPARI_LAYER_UPDATES.mount(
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
        self.pipeline.dimension_label_store.apply(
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


class NapariLayerDisplayPipeline(NapariDisplaySchedulingMixin):
    """Owns debounced Napari layer display and update routing."""

    def __init__(self, server: NapariViewerServerHost) -> None:
        self.server = server
        self.axis_projector = ViewerLayerAxisProjector()
        self.payload_axis_policy = NapariImagePayloadAxisLabelPolicy()
        route_resolver = NapariDimensionLabelRouteResolver(server)
        self.dimension_label_store = NapariDimensionLabelStore(server)
        self.dimension_label_overlay = NapariDimensionLabelOverlayController(
            server,
            route_resolver,
        )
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
            items = self.server.component_groups.group(route_key).existing_items()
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
                aggregate_axis_bindings = NapariAggregateAxisBindingBuilder.bindings(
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
        current_route = self.dimension_label_overlay.route_resolver.resolve().route_key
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

        aggregate_axis_bindings = NapariAggregateAxisBindingBuilder.bindings(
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


class NapariDisplayPipelineServerHost(NapariViewerServerHost):
    """Nominal Napari viewer server host carrying an active display pipeline."""

    display_pipeline: NapariLayerDisplayPipeline
