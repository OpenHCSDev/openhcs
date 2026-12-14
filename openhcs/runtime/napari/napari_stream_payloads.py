from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from enum import Enum
from typing import cast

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
from arraypipe.source.source_spatial_domain import SourceSpatialDomain
from polystore.streaming import StreamingSharedMemoryAuthority
from polystore.streaming.identity import (
    StreamProducerDisplayNameAuthority,
    StreamProducerIdentity,
    StreamRouteKeyAuthority,
)
from polystore.streaming.receivers.napari import build_route_key
from polystore.streaming_constants import StreamingDataType
from zmqruntime.messages import ImageTransferIdentity
from zmqruntime.viewer_protocol import ViewerWireField

from openhcs.runtime.napari.napari_display_pipeline import NapariLayerDisplayHandler
from openhcs.runtime.napari.napari_layer_route_state import NapariLayerRouteStateStore
from openhcs.runtime.napari.napari_shape_payloads import PayloadMap
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerAddress,
    NapariStreamLayerMetadataFields,
)
from openhcs.runtime.napari.napari_viewer_models import (
    DEFAULT_IMAGE_DATA_TYPE,
    NapariWireValue,
)
from openhcs.runtime.viewer.napari_display_settings import (
    NapariDisplaySettings,
    NapariSlots,
)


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
        data_type_value = payload[ViewerWireField.DATA_TYPE].optional()
        if data_type_value is None:
            data_type_value = DEFAULT_IMAGE_DATA_TYPE
        source_channel_axis = payload[ViewerWireField.SOURCE_CHANNEL_AXIS].optional()
        plane_axis_name = payload[ViewerWireField.PLANE_AXIS].optional()
        plane_axis = (
            NoPlaneAxis
            if plane_axis_name is None
            else RuntimePlaneAxis.named(plane_axis_name)
        )
        return cls(
            entries=layer_axis_projection_semantics.entries,
            layout=layer_axis_projection_semantics.layout,
            producer=StreamProducerIdentity.from_payload(
                payload[ViewerWireField.PRODUCER_IDENTITY].required()
            ),
            address=NapariStreamLayerAddress(
                components=ViewerComponentMetadataPayload.component_map(
                    payload[ViewerWireField.METADATA].optional_mapping(),
                    context="Napari image component metadata",
                ),
                path=str(payload[ViewerWireField.PATH].required()),
                stream_layer_data_type=StreamingDataType(str(data_type_value)),
            ),
            image_metadata=(
                ImagePayloadMetadata.from_viewer_image_metadata(
                    payload.payload[ViewerWireField.IMAGE_METADATA.value]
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
                payload[ViewerWireField.PLANE_COMPONENT_VALUES].optional_mapping(),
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
        layer_title = NapariLayerTitles.disambiguate(
            title=NapariLayerTitles.title(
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
        return NapariLayerRoute(
            entries=self.entries,
            layout=self.layout,
            producer=self.producer,
            route_key=layer_key,
            layer_title=layer_title,
            component_info=component_info,
            item_address=self.address.with_components(component_info),
            payload_layout_role=payload_layout_role,
            image_metadata=self.image_metadata,
            plane_component_domain=self.plane_component_domain,
            display_config=self.display_config,
        )


@dataclass(frozen=True)
class NapariImagePayload(NapariStreamLayerContext):
    """Typed view of one image/shapes message."""

    raw: Mapping[str, NapariWireValue]
    transfer: ImageTransferIdentity | None

    @property
    def image_id(self) -> str | None:
        return None if self.transfer is None else self.transfer.image_id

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
        return cast(
            LayerData,
            PayloadMap(self.raw, "Napari shapes/points message")[
                ViewerWireField.SHAPES
            ].required(),
        )

    @property
    def image_shape(self) -> tuple[int, ...]:
        shape = PayloadMap(self.raw, "Napari image message")[
            ViewerWireField.SHAPE
        ].required()
        if isinstance(shape, tuple):
            return tuple(int(dimension) for dimension in shape)
        if isinstance(shape, list):
            return tuple(int(dimension) for dimension in shape)
        raise TypeError(
            "Napari image message field 'shape' must be a sequence, "
            f"got {type(shape).__name__}"
        )

    @property
    def dtype(self) -> str | np.dtype:
        return cast(
            str | np.dtype,
            PayloadMap(self.raw, "Napari image message")[
                ViewerWireField.DTYPE
            ].required(),
        )

    @property
    def shm_name(self) -> str | None:
        shm_name = PayloadMap(self.raw, "Napari image message")[
            ViewerWireField.SHM_NAME
        ].optional()
        if shm_name is None:
            return None
        return str(shm_name)

    @property
    def direct_data(self) -> LayerData:
        return cast(
            LayerData,
            PayloadMap(self.raw, "Napari image message")[
                ViewerWireField.DATA
            ].optional(),
        )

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


class NapariPayloadDataLoader:
    """Load payload data by streaming data kind."""

    SHAPE_LIKE_DATA_TYPES = frozenset(
        {StreamingDataType.SHAPES, StreamingDataType.POINTS}
    )

    def load(self, payload: NapariImagePayload) -> LayerData:
        data_type = payload.address.stream_layer_data_type
        if data_type in self.SHAPE_LIKE_DATA_TYPES:
            return payload.shapes
        return self._image_data(payload)

    def _image_data(self, payload: NapariImagePayload) -> np.ndarray:
        if payload.shm_name:
            return self._shared_memory_image(payload)
        return payload.for_payload_image_data()

    def _shared_memory_image(self, payload: NapariImagePayload) -> np.ndarray:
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


_NAPARI_PAYLOAD_DATA_LOADER = NapariPayloadDataLoader()


class NapariLayerTitles:
    """Build visible titles from producer identity and layer-routed components."""

    @classmethod
    def title(
        cls,
        *,
        producer: StreamProducerIdentity,
        stream_layer_data_type: StreamingDataType,
        component_info: ComponentMap,
        component_layout: ViewerComponentLayout,
        payload_layout_role: NapariImagePayloadLayoutRole | None = None,
    ) -> str:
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

    @staticmethod
    def disambiguate(
        *,
        title: str,
        producer: StreamProducerIdentity,
        route_key: str,
        layer_route_state: NapariLayerRouteStateStore,
    ) -> str:
        if not layer_route_state.route(route_key).title_collides(title):
            return title
        return f"{title} [{StreamProducerDisplayNameAuthority.disambiguation_label(producer)}]"
