from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from functools import singledispatch
from openhcs.core.boundary_coercion import coerce_int, coerce_mapping, coerce_opt_int, coerce_sequence

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import (
    ComponentMap,
    ViewerComponentCoordinates,
    ViewerComponentMetadataPayload,
)
from arraypipe.axes.viewer_component_domain import ViewerComponentValueDomainPayload
from arraypipe.axes.viewer_component_system import ViewerComponentLayout
from arraypipe.payload.payload_axes import PayloadAxes
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.payload.runtime_plane_projection import NoPlaneAxis, RuntimePlaneAxis
from arraypipe.dataset_sources.source_spatial_domain import SourceSpatialDomain
from polystore.streaming import StreamingSharedMemoryAuthority
from polystore.streaming.identity import (
    StreamProducerDisplayNameAuthority,
    StreamProducerIdentity,
    StreamRouteKeyAuthority,
)
from polystore.streaming.receivers.napari import build_route_key
from polystore.streaming_constants import StreamingDataType
from python_introspect import project_dataclass
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.runtime.napari.napari_display_pipeline import NapariLayerDisplayHandler
from openhcs.runtime.napari.napari_layer_route_state import NapariLayerRouteStateStore
from openhcs.runtime.napari.napari_shape_payloads import PayloadMap
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    coerce_layer_data,
    NapariStreamLayerAddress,
    NapariStreamLayerMetadataFields,
)
from openhcs.runtime.napari.napari_viewer_models import (
    DEFAULT_IMAGE_DATA_TYPE,
    NapariWireValue,
)
from openhcs.runtime.viewer.viewer_families import ImageIdMixin
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)



@singledispatch
def _coerce_component_wire_value(value: object) -> str | int | float:
    return str(value)

@_coerce_component_wire_value.register(bool)
def _(value: bool) -> str | int | float:
    return str(value)

@_coerce_component_wire_value.register(int | float | str)
def _(value: int | float | str) -> str | int | float:
    return value


@singledispatch
def _coerce_napari_dtype(value: object) -> str | np.dtype:
    raise TypeError(f"Expected Napari dtype str or np.dtype, got {type(value).__name__}")

@_coerce_napari_dtype.register(str | np.dtype)
def _(value: str | np.dtype) -> str | np.dtype:
    return value

@dataclass(frozen=True, kw_only=True)
class NapariStreamLayerContext(
    NapariStreamLayerMetadataFields,
    ViewerComponentAxisSemantics,
):
    """Wire-derived routing facts for one streamed Napari payload."""

    display_config: NapariDisplaySettings

    @classmethod
    def from_payload_map(
        cls,
        payload: PayloadMap,
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> NapariStreamLayerContext:
        data_type_value = payload.optional(ViewerWireField.DATA_TYPE)
        if data_type_value is None:
            data_type_value = DEFAULT_IMAGE_DATA_TYPE
        source_channel_axis = coerce_opt_int(payload.optional(ViewerWireField.SOURCE_CHANNEL_AXIS))
        plane_axis_name = payload.optional(ViewerWireField.PLANE_AXIS)
        plane_axis = (
            NoPlaneAxis
            if plane_axis_name is None
            else RuntimePlaneAxis.named(plane_axis_name)
        )
        return cls(
            entries=layer_axis_projection_semantics.entries,
            layout=layer_axis_projection_semantics.layout,
            producer=StreamProducerIdentity.from_payload(
                payload.required(ViewerWireField.PRODUCER_IDENTITY)
            ),
            address=NapariStreamLayerAddress(
                components=ViewerComponentMetadataPayload.component_map(
                    payload.optional_mapping(ViewerWireField.METADATA),
                    context="Napari image component metadata",
                ),
                path=str(payload.required(ViewerWireField.PATH)),
                stream_layer_data_type=StreamingDataType(str(data_type_value)),
            ),
            image_metadata=(
                ImagePayloadMetadata.from_viewer_image_metadata(
                    coerce_mapping(payload.payload[ViewerWireField.IMAGE_METADATA.value])
                )
                if ViewerWireField.IMAGE_METADATA.value in payload.payload
                else ImagePayloadMetadata(
                    axes=PayloadAxes.colour_samples(source_channel_axis),
                    plane_axis=plane_axis,
                    source_spatial_domain=SourceSpatialDomain.from_viewer_wire_mapping(
                        payload.payload,
                        source_label="Napari image payload",
                        value_name="Napari image payload",
                    ),
                )
            ),
            plane_component_domain=ViewerComponentValueDomainPayload.from_ordered_wire_mapping(
                {
                    str(k): tuple(_coerce_component_wire_value(v) for v in coerce_sequence(vals))
                    for k, vals in (payload.optional_mapping(ViewerWireField.PLANE_COMPONENT_VALUES) or {}).items()
                },
                declared_axes=layer_axis_projection_semantics.layout.declared_axes,
                context="Napari image plane component values",
            ),
            display_config=display_config,
        )

    def layer_route(
        self,
        *,
        layer_route_state: NapariLayerRouteStateStore,
    ) -> NapariLayerRoute:
        payload_layout_role = NapariImagePayloadLayoutRole.for_stream_layer_context(
            self
        )
        component_info = self.layout.normalizer().normalize(self.address.components)
        component_layout = self.layout
        base_layer_key = build_route_key(
            producer_identity=self.producer,
            component_info=component_info,
            layer_components=component_layout.components_in(NapariSlots.Layer),
            data_type=self.address.stream_layer_data_type,
        )
        layer_key = (
            base_layer_key
            if payload_layout_role is None
            else payload_layout_role.route_key(base_layer_key)
        )
        layer_title = _disambiguate_napari_layer_title(
            title=_napari_layer_title(
                producer=self.producer,
                stream_layer_data_type=self.address.stream_layer_data_type,
                component_info=component_info,
                component_layout=component_layout,
                payload_layout_role=payload_layout_role,
            ),
            producer=self.producer,
            route_key=layer_key,
            layer_route_state=layer_route_state,
        )
        return project_dataclass(
            NapariLayerRoute,
            self,
            route_key=layer_key,
            layer_title=layer_title,
            component_info=component_info,
            item_address=self.address.with_components(component_info),
            payload_layout_role=payload_layout_role,
        )


@dataclass(frozen=True)
class NapariImagePayload(ImageIdMixin, NapariStreamLayerContext):
    """Typed view of one image/shapes message."""

    raw: Mapping[str, NapariWireValue]
    transfer: ImageTransferIdentity | None

    def __post_init__(self) -> None:
        if not self.address.components:
            raise ValueError(
                f"No component metadata available for path: {self.address.path}"
            )

    @classmethod
    def from_payload(
        cls,
        image_info: Mapping[str, NapariWireValue],
        layer_axis_projection_semantics: ViewerComponentAxisSemantics,
        display_config: NapariDisplaySettings,
    ) -> NapariImagePayload:
        payload = PayloadMap(image_info, "Napari image message")
        stream_layer_context = NapariStreamLayerContext.from_payload_map(
            payload,
            layer_axis_projection_semantics,
            display_config,
        )
        return cls(
            raw=image_info,
            transfer=ImageTransferIdentity.from_item(image_info),
            entries=stream_layer_context.entries,
            layout=stream_layer_context.layout,
            producer=stream_layer_context.producer,
            address=stream_layer_context.address,
            image_metadata=stream_layer_context.image_metadata,
            plane_component_domain=stream_layer_context.plane_component_domain,
            display_config=stream_layer_context.display_config,
        )

    @property
    def shapes(self) -> LayerData:
        return coerce_layer_data(PayloadMap(self.raw, "Napari shapes/points message").required(ViewerWireField.SHAPES))

    @property
    def image_shape(self) -> tuple[int, ...]:
        shape = PayloadMap(self.raw, "Napari image message").required(
            ViewerWireField.SHAPE
        )
        return tuple(coerce_int(dimension) for dimension in coerce_sequence(shape))

    @property
    def dtype(self) -> str | np.dtype:
        return _coerce_napari_dtype(PayloadMap(self.raw, "Napari image message").required(ViewerWireField.DTYPE))

    @property
    def shm_name(self) -> str | None:
        shm_name = PayloadMap(self.raw, "Napari image message").optional(
            ViewerWireField.SHM_NAME
        )
        if shm_name is None:
            return None
        return str(shm_name)

    @property
    def direct_data(self) -> LayerData | None:
        return coerce_layer_data(PayloadMap(self.raw, "Napari image message").optional(ViewerWireField.DATA))

    def for_payload_image_data(self) -> np.ndarray:
        """Handle payload presence for NapariPayloadDataLoader._image_data."""
        if self.direct_data is not None:
            return np.array(self.direct_data, dtype=self.dtype).reshape(self.image_shape)
        raise ValueError('No image data in message')


class NapariImagePayloadLayoutRole(Enum):
    """Declared image layouts that cannot share one Napari layer."""

    title_suffix: str
    is_default_route: bool

    SCALAR_PLANE = ("scalar_plane", "", True)
    SCALAR_STACK = ("scalar_stack", "image stack", False)
    COLOR_PLANE = ("color_plane", "source channels", False)
    COLOR_STACK = ("color_stack", "source-channel stack", False)

    def __new__(cls, value: str, title_suffix: str, is_default_route: bool):
        member = object.__new__(cls)
        member._value_ = value
        member.title_suffix = title_suffix
        member.is_default_route = is_default_route
        return member

    @classmethod
    def for_stream_layer_context(
        cls,
        stream_layer_context: NapariStreamLayerContext,
    ) -> NapariImagePayloadLayoutRole | None:
        if (
            stream_layer_context.address.stream_layer_data_type
            is not StreamingDataType.IMAGE
        ):
            return None
        metadata = stream_layer_context.image_metadata
        has_channel_axis = metadata.axis_position(ColourAxis) is not None
        return metadata.plane_axis.viewer_layout_role(
            cls, has_channel_axis=has_channel_axis
        )

    @property
    def route_suffix(self) -> str:
        return self.value

    def route_key(self, base_route_key: str) -> str:
        if self.is_default_route:
            return base_route_key
        return StreamRouteKeyAuthority.join([base_route_key, self.route_suffix])

    def title(self, base_title: str) -> str:
        if not self.title_suffix:
            return base_title
        return f"{base_title} {self.title_suffix}"


_SHAPE_LIKE_DATA_TYPES = frozenset(
    {StreamingDataType.SHAPES, StreamingDataType.POINTS}
)


def load_napari_payload_data(payload: NapariImagePayload) -> LayerData:
    """Load payload data by streaming data kind."""
    if payload.address.stream_layer_data_type in _SHAPE_LIKE_DATA_TYPES:
        return payload.shapes
    if payload.shm_name:
        try:
            return StreamingSharedMemoryAuthority.copy_sender_owned_array(
                name=payload.shm_name,
                shape=payload.image_shape,
                dtype=payload.dtype,
            )
        except FileNotFoundError as exc:
            raise FileNotFoundError(
                f"Shared memory {payload.shm_name} not found"
            ) from exc
    return payload.for_payload_image_data()


@dataclass(frozen=True)
class NapariLayerRoute(ViewerComponentAxisSemantics):
    """Resolved route identity for one component-aware display item."""

    producer: StreamProducerIdentity
    route_key: str
    layer_title: str
    component_info: ComponentMap
    item_address: NapariStreamLayerAddress
    display_config: NapariDisplaySettings
    payload_layout_role: NapariImagePayloadLayoutRole | None = None
    image_metadata: ImagePayloadMetadata = field(default_factory=ImagePayloadMetadata)
    plane_component_domain: ViewerComponentValueDomainPayload = field(
        default_factory=lambda: ViewerComponentValueDomainPayload(())
    )


def _napari_layer_title(
    *,
    producer: StreamProducerIdentity,
    stream_layer_data_type: StreamingDataType,
    component_info: ComponentMap,
    component_layout: ViewerComponentLayout,
    payload_layout_role: NapariImagePayloadLayoutRole | None = None,
) -> str:
    """Build visible titles from producer identity and layer-routed components."""
    parts = [StreamProducerDisplayNameAuthority.output_label(producer)]
    for component in component_layout.components_in(NapariSlots.Layer):
        value = ViewerComponentCoordinates.required_value(
            component_info,
            component,
            context="Napari layer title",
        )
        parts.append(f"{component} {value}")
    suffix = NapariLayerDisplayHandler.for_data_type(
        stream_layer_data_type
    ).title_suffix
    if suffix:
        parts.append(suffix)
    title = " ".join(str(part) for part in parts if part)
    if payload_layout_role is None:
        return title
    return payload_layout_role.title(title)


def _disambiguate_napari_layer_title(
    *,
    title: str,
    producer: StreamProducerIdentity,
    route_key: str,
    layer_route_state: NapariLayerRouteStateStore,
) -> str:
    if not layer_route_state.route(route_key).title_collides(title):
        return title
    return f"{title} [{StreamProducerDisplayNameAuthority.disambiguation_label(producer)}]"
