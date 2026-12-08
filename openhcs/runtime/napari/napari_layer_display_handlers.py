"""Concrete Napari layer display handlers for image, points, and shapes payloads."""

from __future__ import annotations

import logging
from contextlib import contextmanager
from dataclasses import dataclass, replace
from math import ceil
from typing import ClassVar, Sequence, cast

from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming_constants import StreamingDataType

from openhcs.core.axes.axis_declarations import StackAxis
from openhcs.core.io.roi_point_metadata import ROIFractionalZ
from openhcs.runtime.napari.napari_layer_display_arrays import (
    _build_nd_image_array,
    _build_nd_points,
)
from openhcs.runtime.napari.napari_layer_kinds import (
    NapariImageLayer,
    NapariImageLayerPresentationPolicy,
    NapariPointsLayer,
)
from openhcs.runtime.napari.napari_shape_layer_payload import (
    NapariShapeColorProjection,
    NapariShapeLayerPayload,
    VisualMetadataField,
)
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerKwargValue,
    NapariShapesLayerHandle,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_models import (
    NapariLayerDisplayWork,
    ShapePayload,
)
from openhcs.runtime.napari.napari_viewer_server import (
    NapariLayerDisplayHandler,
    NapariLayerDisplayRequest,
)
from openhcs.runtime.viewer.napari_display_settings import NapariSlots
from openhcs.runtime.viewer.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentCoordinates,
)
from openhcs.runtime.viewer.viewer_component_domain import ViewerComponentAxisSemantics
from openhcs.runtime.viewer.viewer_component_system import ComponentValues
from openhcs.runtime.viewer.viewer_measurement_controls import (
    ViewerPointCoordinates,
    ViewerResultElementCoordinates,
)


logger = logging.getLogger(__name__)


class NapariImagePresentationRetention:
    """Independent image presentation capability, cooperating through the MRO."""

    @contextmanager
    def preserve_native_presentation(self, request: NapariLayerDisplayRequest):
        state = request.pipeline.server.layer_route_state
        route = request.presentation.route_key
        layer = state.layer(route)
        control = NapariNativeImageIntensityPresentation.for_layer(layer)
        intensity = control.snapshot()
        colormap, interpolation = layer.colormap, layer.interpolation2d
        with super().preserve_native_presentation(request):
            yield
        layer = state.layer(route)
        NapariNativeImageIntensityPresentation.for_layer(layer).apply(intensity)
        layer.colormap, layer.interpolation2d = colormap, interpolation


class NapariSelectablePresentationRetention:
    """Independent feature-row selection capability, composing through the MRO."""

    @contextmanager
    def preserve_native_presentation(self, request: NapariLayerDisplayRequest):
        with request.pipeline.server.result_selection_controller.preserve_selection(
            request.presentation.route_key,
        ):
            with super().preserve_native_presentation(request):
                yield


@dataclass(frozen=True)
class NapariImageLayerDisplayHandler(
    NapariImagePresentationRetention, NapariLayerDisplayHandler,
):
    """Build or update a Napari image layer from routed image payloads."""

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.IMAGE

    def handle(self, request: NapariLayerDisplayRequest) -> None:
        layer_items = self._materialize_source_domains(request.items)
        presentation = request.presentation
        shapes = [item.data.shape for item in layer_items]
        shape_ranks = {len(shape) for shape in shapes}
        if len(shape_ranks) > 1:
            raise ValueError(
                f"Layer {presentation.route_key} contains mixed-rank image payloads: "
                f"{sorted(set(shapes))}"
            )
        layer_items = request.display_config.variable_size_handling.materialize_layer_items(
            layer_items,
            route_key=presentation.route_key,
        )
        logger.info(
            "🔬 NAPARI PROCESS: Building nD data for %s from %d items",
            presentation.route_key,
            len(layer_items),
        )
        stacked_data = _build_nd_image_array(
            layer_items,
            presentation.projection,
            presentation.aggregate_axis_bindings,
        )
        stacked_data = presentation.align_array(stacked_data)
        pipeline = request.pipeline
        image_presentation = NapariImageLayerPresentationPolicy.for_payload(
            layer_items[0].data,
            layer_items[0].image_metadata,
        )
        payload_axis_labels = (
            *pipeline.payload_axis_policy.axis_labels(
                layer_items[0].data,
                layer_items[0].image_metadata,
                presentation.aggregate_axis_bindings.payload_axes,
            ),
            *image_presentation.payload_axis_labels,
        )
        stacked_data = image_presentation.present_data(stacked_data)
        presentation = replace(
            presentation,
            payload_axis_labels=payload_axis_labels,
        )
        request = replace(request, presentation=presentation)
        axis_labels = presentation.axis_labels

        layer_kwargs = image_presentation.layer_kwargs(request.display_config.colormap)
        if axis_labels is not None:
            layer_kwargs["axis_labels"] = axis_labels
        layer_kwargs.update(
            presentation.spatial_layer_kwargs(layer_items, payload_axis_labels)
        )

        request.create_or_update_layer(
            layer_kind=NapariImageLayer,
            data=stacked_data,
            layer_kwargs=layer_kwargs,
        )
        if axis_labels is not None:
            logger.info(
                "🔬 NAPARI PROCESS: Route %s carries layer-local axis_labels=%s",
                presentation.route_key,
                axis_labels,
            )

        pipeline.dimension_label_overlay.setup_for_layer(presentation.route_key)

    @staticmethod
    def _materialize_source_domains(
        layer_items: list[NapariStreamLayerItem],
    ) -> list[NapariStreamLayerItem]:
        """Place images in their declared source-image coordinate domains."""

        materialized_items: list[NapariStreamLayerItem] = []
        for item in layer_items:
            spatial_axes = item.image_metadata.spatial_axes_yx(item.data)
            if spatial_axes is None:
                materialized_items.append(item)
                continue
            source_domain = item.image_metadata.source_spatial_domain
            materialized_data = source_domain.materialize_if_declared(
                item.data,
                spatial_axes_yx=spatial_axes,
            )
            materialized_items.append(
                replace(item, data=materialized_data)
                if materialized_data is not item.data
                else item
            )
        return materialized_items


@dataclass(slots=True)
class NapariShapesLayerDisplayWork(NapariLayerDisplayWork):
    """Incrementally materialize one native Shapes layer without starving Qt."""

    request: NapariLayerDisplayRequest
    payload: NapariShapeLayerPayload
    chunks: tuple[NapariShapeLayerPayload, ...]
    color_projection: NapariShapeColorProjection
    common_layer_kwargs: dict[str, LayerKwargValue]
    next_chunk_index: int = 0
    next_member_index: int = 0
    layer: NapariShapesLayerHandle | None = None

    def advance(self) -> bool:
        if self.next_chunk_index >= len(self.chunks):
            return True

        chunk = self.chunks[self.next_chunk_index]
        next_member_index = self.next_member_index + len(chunk.data)
        member_colors = self.color_projection.member_colors[
            self.next_member_index : next_member_index
        ]
        if self.layer is None:
            from napari.layers import Shapes

            layer_kwargs = dict(self.common_layer_kwargs)
            layer_kwargs.update(
                {
                    "shape_type": chunk.shape_types,
                    "features": chunk.features,
                    "edge_color": VisualMetadataField.LABEL.value,
                    "face_color": VisualMetadataField.LABEL.value,
                }
            )
            self.layer = cast(
                NapariShapesLayerHandle,
                Shapes(
                    chunk.data,
                    name=self.request.pipeline.server.layer_route_state.title_for(
                        self.request.presentation.route_key
                    ),
                    **layer_kwargs,
                ),
            )
        else:
            self.layer.add(
                chunk.data,
                shape_type=chunk.shape_types,
                edge_color=member_colors,
                face_color=member_colors,
            )

        self.next_member_index = next_member_index
        self.next_chunk_index += 1
        if self.next_chunk_index < len(self.chunks):
            logger.debug(
                "🔬 NAPARI PROCESS: Materialized ROI chunk %d/%d for %s",
                self.next_chunk_index,
                len(self.chunks),
                self.request.presentation.route_key,
            )
            return False

        if self.layer is None:
            raise RuntimeError("Napari Shapes display completed without a layer.")
        self.layer.features = self.payload.features
        self.layer.edge_color_cycle = self.color_projection.cycle
        self.layer.face_color_cycle = self.color_projection.cycle
        if self.layer.edge_color_mode != "cycle":
            self.layer.edge_color_mode = "cycle"
        if self.layer.face_color_mode != "cycle":
            self.layer.face_color_mode = "cycle"
        route_key = self.request.presentation.route_key
        self.request.mount_layer(self.layer)
        self.request.pipeline.server.bind_result_selection_layer(self.layer)
        self.request.pipeline.dimension_label_overlay.setup_for_layer(route_key)
        self.layer.visible = True
        logger.info(
            "🔬 NAPARI PROCESS: Created ROI layer %s with %d shape members in "
            "%d bounded work unit(s)",
            route_key,
            len(self.payload.data),
            len(self.chunks),
        )
        return True


@dataclass(frozen=True)
class NapariShapesLayerDisplayHandler(
    NapariSelectablePresentationRetention, NapariLayerDisplayHandler,
):
    """Build or update a native N-D Napari Shapes layer from routed ROIs."""

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.SHAPES
    title_suffix: ClassVar[str] = "ROIs"
    # Native Shapes.add() emits model and canvas events for every work unit.
    # These profiled bounds keep Qt responsive while avoiding dozens of
    # increasingly expensive redraws for ordinary high-content ROI layers.
    MAX_SHAPES_PER_WORK_UNIT: ClassVar[int] = 2_048
    MAX_VERTICES_PER_WORK_UNIT: ClassVar[int] = 65_536

    def display_work(
        self,
        request: NapariLayerDisplayRequest,
    ) -> NapariLayerDisplayWork:
        pipeline = request.pipeline
        presentation = request.presentation
        logger.info(
            "🔬 NAPARI PROCESS: Building native ROIs for %s from %d items",
            presentation.route_key,
            len(request.items),
        )

        shape_payload = NapariShapeLayerPayload.build(
            layer_items=request.items,
            axis_projection=presentation.projection,
            aggregate_axis_bindings=presentation.aggregate_axis_bindings,
        ).align_display_axes(presentation)
        color_projection = shape_payload.color_projection
        chunks = shape_payload.chunks(
            max_shape_count=self.MAX_SHAPES_PER_WORK_UNIT,
            max_vertex_count=self.MAX_VERTICES_PER_WORK_UNIT,
        )

        axis_labels = presentation.axis_labels
        if axis_labels is not None:
            logger.info(
                "🔬 NAPARI PROCESS: ROI route %s carries layer-local axis_labels=%s",
                presentation.route_key,
                axis_labels,
            )

        layer_kwargs: dict[str, LayerKwargValue] = {
            "edge_color_cycle": color_projection.cycle,
            "face_color_cycle": color_projection.cycle,
            "opacity": 0.7,
            "ndim": shape_payload.ndim,
            "visible": False,
        }
        if shape_payload.result_metadata:
            layer_kwargs["metadata"] = dict(shape_payload.result_metadata)
        layer_kwargs.update(presentation.spatial_layer_kwargs(request.items))
        if axis_labels is not None:
            layer_kwargs["axis_labels"] = axis_labels
        return NapariShapesLayerDisplayWork(
            request=request,
            payload=shape_payload,
            chunks=chunks,
            color_projection=color_projection,
            common_layer_kwargs=layer_kwargs,
        )

    def handle(self, request: NapariLayerDisplayRequest) -> None:
        """Synchronously exhaust work for direct handler callers and tests."""

        work = self.display_work(request)
        while not work.advance():
            pass


@dataclass(frozen=True)
class NapariPointsLayerDisplayHandler(
    NapariSelectablePresentationRetention, NapariLayerDisplayHandler,
):
    """Build or update a Napari points layer from routed point payloads."""

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.POINTS
    title_suffix: ClassVar[str] = "points"
    result_coordinate_authority: ClassVar[type[ViewerResultElementCoordinates]] = (
        ViewerPointCoordinates
    )

    def geometric_component_values(
        self,
        items: Sequence[NapariStreamLayerItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> ComponentValues:
        """Keep the represented source span, not just occupied point Z, navigable."""
        coordinates = tuple(
            (item, fractional_z)
            for item in items
            for shape in item.data
            if (payload := ShapePayload(shape)).shape_type == "points"
            if (fractional_z := ROIFractionalZ.decode(payload.metadata.metadata))
            is not None
        )
        if not coordinates:
            return {}
        stack_axes = component_axis_semantics.layout.names_with_role(StackAxis)
        z_component = stack_axes[0] if stack_axes else None
        if z_component not in component_axis_semantics.layout.components_in(
            NapariSlots.Stack
        ):
            raise ValueError(
                "Fractional-Z point ROI requires a projected stack axis."
            )

        domain = component_axis_semantics.required_component_values((z_component,))[
            z_component
        ]
        represented: set[ComponentValue] = set()
        for item, fractional_z in coordinates:
            anchor = ViewerComponentCoordinates.required_value(
                item.address.components,
                z_component,
                context="Napari fractional-Z point",
            )
            try:
                start = domain.index(anchor)
            except ValueError as exc:
                raise ValueError(
                    f"Fractional-Z point anchor {anchor!r} is absent from the "
                    f"declared Z domain {domain!r}."
                ) from exc
            stop = start + ceil(fractional_z.value)
            if stop >= len(domain):
                raise ValueError(
                    f"Fractional-Z point {fractional_z.value!r} exceeds the "
                    f"declared Z domain from anchor {anchor!r}."
                )
            represented.update(domain[start:])
        return {z_component: [value for value in domain if value in represented]}

    def handle(self, request: NapariLayerDisplayRequest) -> None:
        pipeline = request.pipeline
        presentation = request.presentation
        logger.info(
            "🔬 NAPARI PROCESS: Building points layer for %s from %d items",
            presentation.route_key,
            len(request.items),
        )

        points_data, properties = _build_nd_points(
            request.items,
            presentation.projection,
            presentation.layout.names_with_role(StackAxis),
        )
        points_data = presentation.align_coordinates(points_data)
        axis_labels = presentation.axis_labels

        layer_kwargs = {
            "properties": properties,
            "face_color": "green",
            "size": 3,
        }
        layer_kwargs.update(presentation.spatial_layer_kwargs(request.items))
        if axis_labels is not None:
            layer_kwargs["axis_labels"] = axis_labels
        request.create_or_update_layer(
            layer_kind=NapariPointsLayer,
            data=points_data,
            layer_kwargs=layer_kwargs,
        )
        pipeline.dimension_label_overlay.setup_for_layer(presentation.route_key)

        logger.info(
            "🔬 NAPARI PROCESS: Created points layer %s with %d points",
            presentation.route_key,
            len(points_data),
        )
