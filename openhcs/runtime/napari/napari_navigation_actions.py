from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from functools import partial
from typing import ClassVar, Sequence, cast

import numpy as np
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.runtime.viewer.viewer_controls import (
    ViewerFeatureMeasurementControlOptions,
    ViewerRoutedImageControlOptions,
)
from arraypipe.runtime.viewer.viewer_measurement_controls import ViewerMeasurementCoordinates
from arraypipe.runtime.viewer.viewer_measurements import NativeImageMeasurement
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlMessageType,
    ViewerControlReplyHeader,
    ViewerControlReplyPayload,
    ViewerControlResponseField,
    ViewerNavigationControlOptions,
)
from polystore.streaming.receivers.napari.layer_inspection import NapariNativeLayerTransformInspection
from polystore.streaming_constants import StreamingDataType
from python_introspect import to_jsonable
from zmqruntime.viewer_protocol import (
    ViewerProtocolStatus,
    ViewerSourceSpatialDomainPayload,
)

from openhcs.runtime.napari.napari_axis_presentation import NapariDimensionLayerState
from openhcs.runtime.napari.napari_control_action_base import (
    NapariAcceptedControlRequest,
    NapariControlAction,
)
from openhcs.runtime.napari.napari_display_pipeline import (
    NapariDisplayPipelineServerHost,
    NapariLayerDisplayHandler,
)
from openhcs.runtime.napari.napari_result_selection import NapariResultElementSelections
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariLayerHandle,
    NapariShapesLayerHandle,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_projections import (
    NapariViewerPayloadProjection,
    NapariViewerStateProjection,
)


try:
    import napari
except ImportError:
    napari = None


class NapariAppliedFrameControlAction(NapariControlAction):
    """Native-frame consumers await the original Qt response application."""

    def dispatch(self, server, request: NapariAcceptedControlRequest) -> None:
        request.dispatch_on_native_frame(
            server, partial(self.dispatch_applied_frame, server, request),
        )

    def dispatch_applied_frame(self, server, request: NapariAcceptedControlRequest) -> None:
        request.complete_from(server, self.handle, server, request.message)


class NapariResidentFrameMutationControlAction(NapariAppliedFrameControlAction):
    """Commit preloaded streaming arrays atomically, not ordinary async UI navigation."""

    def dispatch(self, server, request: NapariAcceptedControlRequest) -> None:
        request.dispatch_on_native_frame(
            server, partial(self.dispatch_applied_frame, server, request), include_hidden=True,
        )

    def dispatch_applied_frame(self, server, request: NapariAcceptedControlRequest) -> None:
        def mutate():
            with server.display_pipeline.native_frame_mutation():
                return self.handle(server, request.message)

        request.complete_from(server, mutate)


class NapariMountedRouteControlAction(NapariAppliedFrameControlAction):
    """Shared exact mounted-route boundary for routed native commands."""

    def _mounted_layer(
        self,
        server: NapariViewerServerHost,
        route_key: str,
    ) -> NapariLayerHandle:
        route_handle = server.layer_route_state.route(route_key)
        if not route_handle.has_layer():
            raise ValueError(
                f"No Napari layer is registered for route_key {route_key!r}."
            )
        layer = route_handle.layer()
        if layer not in server.viewer.layers:
            raise ValueError(
                f"Napari layer for route_key {route_key!r} is not mounted."
            )
        return layer

    @staticmethod
    def matched_image_records(
        items: list[NapariStreamLayerItem],
        dimension_state: NapariDimensionLayerState,
        request: ViewerRoutedImageControlOptions,
    ) -> tuple[
        tuple[
            NapariStreamLayerItem,
            LayerData,
            dict[str, ComponentValue],
            tuple[int, ...],
            tuple[int, ...],
        ],
        ...,
    ]:
        """Select original image planes through the existing semantic axis owner."""
        presentation = dimension_state.presentation
        if presentation is None:
            if request.axis_indices:
                raise ValueError(
                    "Image axis_indices require a route with semantic axis projection."
                )
            return tuple(
                (item, item.data, dict(item.address.components), (), ())
                for item in items
            )
        aggregate_bindings = presentation.aggregate_axis_bindings
        records = []
        for item in items:
            item_bindings = aggregate_bindings.for_item(item)
            for (
                aggregate_indices
            ) in NapariViewerPayloadProjection.aggregate_index_tuples(
                aggregate_bindings
            ):
                components = item_bindings.component_values(aggregate_indices)
                axis_indices = presentation.projection.coordinate_index(
                    components, context="Napari image payload selection"
                )
                if not presentation.route_local_component_indices_match(
                    axis_indices,
                    request.axis_indices,
                    context="Viewer image axis_indices",
                ):
                    continue
                records.append(
                    (
                        item,
                        NapariViewerPayloadProjection.aggregate_data_slice(
                            item.data, aggregate_indices
                        ),
                        dict(components),
                        axis_indices,
                        aggregate_indices,
                    )
                )
        return tuple(records)


class NapariFeatureMeasurementControlAction(
    NapariMountedRouteControlAction
):
    """Read-only bounded measurement; executes on the owning Qt thread."""

    request_type: ClassVar[type[ViewerFeatureMeasurementControlOptions]]

    def handle(
        self, server: NapariViewerServerHost, message: Mapping[str, object]
    ) -> dict[str, object]:
        try:
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, self.request_type):
                raise TypeError(
                    f"Measurement payload must be {self.request_type.__name__}."
                )
            measurement, coordinates = self._admitted_plane(server, request)
            result = self.measure(measurement, request)
            response = ViewerControlReplyHeader(
                ViewerProtocolStatus.SUCCESS, response_type=f"{self.message_type}_ack"
            ).to_wire_mapping()
            response.update(
                to_jsonable({"measurement": result, "coordinates": coordinates})
            )
            return response
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as error:
            return ViewerControlReplyHeader(
                ViewerProtocolStatus.ERROR,
                response_type=f"{self.message_type}_ack",
                message=str(error),
            ).to_wire_mapping()

    @abstractmethod
    def measure(
        self,
        plane: NativeImageMeasurement,
        request: ViewerFeatureMeasurementControlOptions,
    ) -> object:
        """Measure the concrete declaration's geometry."""

    def _admitted_plane(
        self,
        server: NapariViewerServerHost,
        request: ViewerFeatureMeasurementControlOptions,
    ) -> tuple[NativeImageMeasurement, ViewerMeasurementCoordinates]:
        server.require_2d_native_yx_viewer()
        layer = self._mounted_layer(server, request.route_key)
        if not isinstance(layer, napari.layers.Image):
            raise TypeError(
                "Measurement route must mount one scalar, non-multiscale Image."
            )
        if layer.rgb or layer.multiscale:
            raise TypeError(
                "Measurement route must mount one scalar, non-multiscale Image."
            )
        route_handle = server.layer_route_state.route(request.route_key)
        if route_handle.pending_update() is not None:
            raise ValueError(
                "Measurement route has pending data; settle before measuring."
            )
        items = server.component_groups.group(request.route_key).existing_items()
        if not items or len(items) > 128:
            raise ValueError(
                "Measurement requires a bounded route with 1..128 original items."
            )
        if any(
            item.address.stream_layer_data_type is not StreamingDataType.IMAGE
            for item in items
        ):
            raise TypeError("Measurement requires original image payloads.")
        state = route_handle.dimension_state()
        presentation = state.presentation
        if presentation is not None:
            if set(request.axis_indices) != set(presentation.route_local_component_axes):
                raise ValueError(
                    f"Measurement requires exact route-local axes {presentation.route_local_component_axes!r}."
                )
            combinations = 1
            for binding in presentation.aggregate_axis_bindings.bindings:
                combinations *= binding.extent
            if combinations * len(items) > 128:
                raise ValueError(
                    "Measurement routed plane selection exceeds128 records before slicing."
                )
        records = self.matched_image_records(items, state, request)
        if len(records) != 1:
            raise ValueError(
                "Measurement coordinates must select exactly one original plane, not sparse padding or ambiguous records."
            )
        item, data, components, indices, aggregate_indices = records[0]
        domain = item.image_metadata.source_spatial_domain
        if not isinstance(data, np.ndarray) or data.ndim != 2:
            raise ValueError(
                "Measurement requires a native scalar 2D plane; unbound stack/color dimensions are unsupported."
            )
        domain.require_image_window(data.shape)
        origin = domain.for_domain_admitted_plane()
        labels = presentation.axis_labels if presentation is not None else ("y", "x")
        local_indices = (
            presentation.route_local_component_indices(
                indices, context="Measurement coordinates"
            )
            if presentation is not None
            else {}
        )
        prefix = tuple(float(local_indices.get(axis, 0)) for axis in labels[:-2])
        if layer.ndim != len(prefix) + 2:
            raise ValueError(
                "Measurement image rank disagrees with declared native axes."
            )

        def world(point: tuple[float, float]) -> tuple[float, ...]:
            return tuple(layer.data_to_world((*prefix, *point)))

        coordinates = ViewerMeasurementCoordinates(
            route_key=request.route_key,
            source_path=item.address.path,
            producer=item.producer,
            components=components,
            axis_indices=dict(request.axis_indices),
            aggregate_axis_indices=aggregate_indices,
            layer_axis_labels=labels,
            source_domain=ViewerSourceSpatialDomainPayload(
                origin_yx=domain.origin_yx,
                source_shape_yx=domain.source_shape_yx,
            ),
            source_spacing=item.image_metadata.source_voxel_spacing,
            native_transform=NapariNativeLayerTransformInspection(layer).snapshot(),
            world_units=tuple(str(unit) for unit in layer.units),
        )
        return (NativeImageMeasurement(data, origin, world), coordinates)


@dataclass(frozen=True)
class NapariPreparedNavigation:
    """Validated Napari navigation ready for mutation in one Qt turn."""

    layer: NapariLayerHandle
    request: ViewerNavigationControlOptions
    viewer_step: tuple[int, ...] | None
    viewer_order: tuple[int, ...] | None = None

    def changes_viewer_state(self, server: NapariViewerServerHost) -> bool:
        viewer = server.require_viewer()
        return (
            (
                self.request.visible is not None
                and bool(self.layer.visible) != self.request.visible
            )
            or (
                self.request.selected is not None
                and (viewer.layers.selection.active is self.layer)
                != self.request.selected
            )
            or (
                self.viewer_step is not None
                and tuple(int(step) for step in viewer.dims.current_step)
                != self.viewer_step
            )
            or (
                self.viewer_order is not None
                and (
                    tuple(viewer.dims.order) != self.viewer_order
                    or viewer.dims.ndisplay != 2
                )
            )
            or self.request.data_index is not None
        )

    def for_prepared_apply_prepared(self, server, request, layer) -> None:
        """Handle prepared presence for NapariNavigationControlAction.apply_prepared."""
        if self.viewer_order is not None:
            server.viewer.dims.ndisplay = 2
            server.viewer.dims.order = self.viewer_order
        request.apply_visibility(layer)
        if self.viewer_step is not None:
            server.viewer.dims.current_step = self.viewer_step


class NapariNavigationControlAction(
    NapariResidentFrameMutationControlAction, NapariMountedRouteControlAction,
):
    """Registered action that selects viewer layers and semantic axis indices."""

    message_type = ViewerControlMessageType.NAVIGATE.value

    def dispatch(self, server, request: NapariAcceptedControlRequest) -> None:
        options = request.message.get(ViewerControlResponseField.PAYLOAD.value)
        if not isinstance(options, ViewerNavigationControlOptions):
            raise TypeError("Napari navigation control payload must be ViewerNavigationControlOptions.")
        prepared = self.prepare(server, options)
        source_data = server.display_pipeline.native_data_objects(prepared.layer)
        request.dispatch_on_native_frame(
            server, partial(self._dispatch_prepared, server, request, prepared, source_data),
            include_hidden=True,
        )

    def _dispatch_prepared(self, server, request, prepared, source_data) -> None:
        def apply():
            if (
                self._mounted_layer(server, prepared.request.route_key) is not prepared.layer
                or not server.display_pipeline.same_native_data_objects(prepared.layer, source_data)
            ):
                raise RuntimeError("Navigation source changed before native frame application.")
            with server.display_pipeline.native_frame_mutation():
                self.apply_prepared(server, prepared)
                return self._navigation_reply(server, prepared.request)

        request.complete_from(server, apply)

    def handle(
        self,
        server: NapariDisplayPipelineServerHost,
        message: Mapping[str, object],
    ) -> dict[str, object]:
        try:
            server.require_viewer()
            request = message.get(ViewerControlResponseField.PAYLOAD.value)
            if not isinstance(request, ViewerNavigationControlOptions):
                raise TypeError(
                    "Napari navigation control payload must be "
                    "ViewerNavigationControlOptions."
                )
            self.apply(server, request)
        except (LookupError, OSError, RuntimeError, TypeError, ValueError) as exc:
            return ViewerControlReplyPayload(
                ViewerControlReplyHeader(
                    ViewerProtocolStatus.ERROR,
                    response_type="navigation_ack",
                    message=str(exc),
                )
            ).to_wire_mapping()

        return self._navigation_reply(server, request)

    @staticmethod
    def _navigation_reply(server, request):
        response = NapariViewerStateProjection.compact_for_server(
            server,
            route_key=request.route_key,
        ).to_wire_mapping()
        response[ViewerControlResponseField.TYPE.value] = "navigation_ack"
        response[ViewerControlResponseField.MESSAGE.value] = (
            "Viewer navigation applied."
        )
        return response

    def prepare(
        self,
        server: NapariDisplayPipelineServerHost,
        request: ViewerNavigationControlOptions,
    ) -> NapariPreparedNavigation:
        layer = self._mounted_layer(server, request.route_key)
        dimension_state = server.layer_route_state.route(
            request.route_key
        ).dimension_state()
        viewer_order = request.requested_display_order(
            dimension_state, tuple(server.viewer.dims.order)
        )
        if viewer_order is not None:
            self._require_display_compatibility(
                server, layer, request, viewer_order[-2:]
            )

        data_index = request.data_index
        if data_index is not None:
            NapariResultElementSelections(layer).require_data_index(data_index)
            result_axis_indices = self.result_element_axis_indices(
                server,
                layer,
                request.route_key,
                data_index,
                displayed_axis_indices=(
                    tuple(server.viewer.dims.displayed)
                    if viewer_order is None
                    else viewer_order[-2:]
                ),
            )
            request = request.with_validated_data_index_axis_indices(
                current_visible=bool(layer.visible),
                current_selected=server.viewer.layers.selection.active is layer,
                result_axis_indices=result_axis_indices,
            )
        viewer_step = (
            self.axis_step(server, layer, request) if request.axis_indices else None
        )
        return NapariPreparedNavigation(
            layer=layer,
            request=request,
            viewer_step=viewer_step,
            viewer_order=viewer_order,
        )

    @staticmethod
    def _require_display_compatibility(
        server: NapariDisplayPipelineServerHost,
        target: NapariLayerHandle,
        request: ViewerNavigationControlOptions,
        displayed: tuple[int, ...],
    ) -> None:
        """Validate the resulting visible graph before mutating any member."""
        for layer in server.viewer.layers:
            visible = (
                request.effective_target_visible(bool(layer.visible))
                if layer is target
                else layer.visible
            )
            if not visible:
                continue
            if isinstance(layer, napari.layers.Shapes) and set(displayed) != {
                server.viewer.dims.ndim - 2,
                server.viewer.dims.ndim - 1,
            }:
                raise ValueError(
                    "Visible planar Shapes do not provide volumetric cross-sections; "
                    "hide planar ROI layers before orthogonal review or use XY."
                )
            route_key = server.layer_route_state.route_for_layer(layer)
            if route_key is None:
                raise ValueError(
                    "Orthogonal review requires semantic presentations for every visible layer."
                )
            presentation = server.layer_route_state.route(
                route_key
            ).dimension_state().presentation
            if presentation is None:
                raise ValueError(
                    f"Visible route {route_key!r} has no semantic axis presentation."
                )
            dimensions = presentation.viewer_dimension_indices(server.viewer.dims.ndim)
            spatial_dimensions = {
                dimensions[presentation.axis_labels.index(axis)]
                for axis in presentation.spatial_axis_labels
            }
            if not set(displayed).issubset(spatial_dimensions):
                raise ValueError(
                    f"Visible route {route_key!r} does not share the requested spatial dimensions."
                )
            if (
                tuple(
                    presentation.axis_labels[dimensions.index(axis)]
                    for axis in displayed
                )
                != request.display_axes
            ):
                raise ValueError(
                    f"Visible route {route_key!r} has incompatible spatial axis semantics."
                )

    def apply(
        self,
        server: NapariDisplayPipelineServerHost,
        request: ViewerNavigationControlOptions,
        *,
        refresh_overlay: bool = True,
    ) -> None:
        self.apply_prepared(
            server,
            self.prepare(server, request),
            refresh_overlay=refresh_overlay,
        )

    def apply_prepared(
        self,
        server: NapariDisplayPipelineServerHost,
        prepared: NapariPreparedNavigation,
        *,
        refresh_overlay: bool = True,
    ) -> None:
        layer = prepared.layer
        request = prepared.request
        prepared.for_prepared_apply_prepared(server, request, layer)
        if request.selected is True:
            server.viewer.layers.selection.active = layer
        elif (
            request.selected is False and server.viewer.layers.selection.active is layer
        ):
            server.viewer.layers.selection.active = None
        request.for_request_apply_prepared(layer, server, refresh_overlay)

    def result_element_axis_indices(
        self,
        server: NapariDisplayPipelineServerHost,
        layer: NapariLayerHandle,
        route_key: str,
        data_index: int,
        *,
        displayed_axis_indices: tuple[int, ...] | None = None,
    ) -> dict[str, int]:
        """Derive one result element's route-local slice from native geometry."""

        NapariResultElementSelections(layer).require_data_index(data_index)
        dimension_state = server.layer_route_state.route(route_key).dimension_state()
        if not dimension_state.axis_labels:
            return {}
        result_layer = cast(NapariShapesLayerHandle, layer)
        try:
            coordinates = result_layer.data[data_index]
        except IndexError as exc:
            raise ValueError(
                f"Viewer data_index {data_index} has no native layer geometry."
            ) from exc
        presentation = dimension_state.presentation
        if presentation is None:
            raise ValueError("Result selection requires a semantic route presentation.")
        dimensions = presentation.viewer_dimension_indices(server.viewer.dims.ndim)
        displayed = (
            tuple(server.viewer.dims.displayed)
            if displayed_axis_indices is None
            else displayed_axis_indices
        )
        items = server.component_groups.group(route_key).existing_items()
        if not items:
            raise ValueError("Result selection requires its original routed source items.")
        coordinate_authority = NapariLayerDisplayHandler.for_data_type(
            items[0].address.stream_layer_data_type,
        ).result_coordinate_authority
        return coordinate_authority.axis_indices(
            coordinates=cast(Sequence[object], coordinates),
            axis_labels=dimension_state.axis_labels,
            spatial_axis_labels=presentation.spatial_axis_labels,
            displayed_axis_indices=tuple(
                local_axis
                for local_axis, viewer_axis in enumerate(dimensions)
                if viewer_axis in displayed
            ),
        )

    def axis_step(
        self,
        server: NapariDisplayPipelineServerHost,
        layer: NapariLayerHandle,
        request: ViewerNavigationControlOptions,
    ) -> tuple[int, ...]:
        dimension_state = server.layer_route_state.route(
            request.route_key
        ).dimension_state()
        axis_labels = dimension_state.axis_labels
        if not axis_labels:
            raise ValueError(
                f"Route {request.route_key!r} has no semantic axis labels to navigate."
            )
        current_step = [int(step) for step in server.viewer.dims.current_step]
        local_shape = NapariViewerStateProjection.layer_data_shape(layer)
        presentation = dimension_state.presentation
        if presentation is None:
            raise ValueError(
                f"Route {request.route_key!r} has no axis presentation for semantic navigation."
            )
        dimensions = presentation.viewer_dimension_indices(len(current_step))
        for axis_name, local_axis_index in request.axis_indices.items():
            axis_position = self._axis_position(
                axis_labels,
                axis_name,
                request.route_key,
            )
            if axis_position >= len(current_step):
                raise ValueError(
                    f"Axis {axis_name!r} is outside viewer current_step "
                    f"for route {request.route_key!r}."
                )
            self._validate_local_axis_index(
                dimension_state,
                local_shape,
                axis_name,
                axis_position,
                local_axis_index,
            )
            viewer_axis_origins = server.layer_route_state.axis_origins_for(axis_labels)
            current_step[dimensions[axis_position]] = presentation.viewer_step(
                local_axis_index,
                axis_position,
                viewer_axis_origin=viewer_axis_origins[axis_position],
            )
        return tuple(current_step)

    @staticmethod
    def _axis_position(
        axis_labels: tuple[str, ...],
        axis_name: str,
        route_key: str,
    ) -> int:
        if axis_name not in axis_labels:
            raise ValueError(
                f"Route {route_key!r} has no axis {axis_name!r}; "
                f"available axes are {axis_labels!r}."
            )
        return axis_labels.index(axis_name)

    @staticmethod
    def _validate_local_axis_index(
        dimension_state: NapariDimensionLayerState,
        local_shape: tuple[int, ...],
        axis_name: str,
        axis_position: int,
        local_axis_index: int,
    ) -> None:
        if axis_name in dimension_state.labels:
            local_extent = len(dimension_state.labels[axis_name])
        elif axis_position < len(local_shape):
            local_extent = local_shape[axis_position]
        else:
            return
        if local_axis_index >= local_extent:
            raise ValueError(
                f"Axis {axis_name!r} index {local_axis_index} is outside "
                f"the route-local extent {local_extent}."
            )
