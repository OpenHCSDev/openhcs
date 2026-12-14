from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass

import numpy as np
from arraypipe.axes.axis_declarations import ColourAxis
from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import ComponentMap, ComponentValue
from arraypipe.axes.viewer_component_ordering import ViewerComponentValueOrdering
from arraypipe.axes.viewer_component_system import ComponentValues
from arraypipe.payload.roi_source_metadata import ROIPlaneMetadata
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from polystore.streaming_constants import StreamingDataType

from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerItem,
    ShapePayloadMap,
)
from openhcs.runtime.viewer.napari_display_settings import NapariSlots


class NapariImagePayloadAxisLabelPolicy:
    """Labels payload-local image stack axes before the spatial y/x axes."""

    SPATIAL_AXIS_COUNT = 2

    @classmethod
    def axis_labels(
        cls,
        data: LayerData,
        image_metadata: ImagePayloadMetadata,
        consumed_payload_axes: tuple[int, ...] = (),
    ) -> tuple[str, ...]:
        local_axis_count = len(cls.local_axis_indices(data, image_metadata))
        consumed = frozenset(consumed_payload_axes)
        unbound_axes = tuple(
            index for index in range(local_axis_count) if index not in consumed
        )
        if unbound_axes:
            raise ValueError(
                "Napari image payload exposes non-spatial, non-color axes without "
                "an exact OpenHCS component-axis binding: "
                f"{unbound_axes!r}."
            )
        return ()

    @classmethod
    def local_axis_indices(
        cls,
        data: LayerData,
        image_metadata: ImagePayloadMetadata,
    ) -> tuple[int, ...]:
        ndim = int(np.asarray(data).ndim)
        spatial_axes = image_metadata.spatial_axes_yx(data)
        if spatial_axes is None:
            raise ValueError("Napari image payload requires two declared spatial axes.")
        channel_axis = image_metadata.axis_index(ColourAxis, data)
        return tuple(
            axis
            for axis in range(ndim)
            if axis not in spatial_axes and axis != channel_axis
        )


@dataclass(frozen=True)
class NapariAggregateAxisBinding:
    """Bind one payload-local plane axis to one viewer component axis."""

    component: str
    payload_axis: int
    values: tuple[ComponentValue, ...]

    @property
    def extent(self) -> int:
        return len(self.values)

    def component_value_for_payload_index(self, index: int) -> ComponentValue:
        if index < 0 or index >= len(self.values):
            raise ValueError(
                f"Payload index {index} is outside aggregate axis "
                f"{self.component!r} extent {len(self.values)}."
            )
        return self.values[index]


@dataclass(frozen=True)
class NapariAggregateAxisBindingSet:
    """Aggregate axis bindings for one Napari display route."""

    bindings: tuple[NapariAggregateAxisBinding, ...] = ()

    @property
    def component_values(self) -> ComponentValues:
        return {binding.component: list(binding.values) for binding in self.bindings}

    @property
    def payload_axes(self) -> tuple[int, ...]:
        return tuple(binding.payload_axis for binding in self.bindings)

    @property
    def scalar_component_values(self) -> ComponentMap:
        """Return payload-axis components whose exact domain is one value."""

        return {
            binding.component: binding.values[0]
            for binding in self.bindings
            if binding.extent == 1
        }

    def for_item(self, item: NapariStreamLayerItem) -> NapariBoundItemAxisBindings:
        """Bind aggregate axis lookups to one streamed Napari payload item."""
        return NapariBoundItemAxisBindings(bindings_set=self, item=item)


@dataclass(frozen=True, slots=True)
class NapariBoundItemAxisBindings:
    """Aggregate axis bindings bound to one streamed Napari payload item."""

    bindings_set: NapariAggregateAxisBindingSet
    item: NapariStreamLayerItem

    def scalar_components(self) -> ComponentMap:
        """Return the exact scalar identity represented by this payload item."""
        return {
            **self.item.address.components,
            **self.bindings_set.scalar_component_values,
        }

    def component_values(self, payload_indices: tuple[int, ...]) -> ComponentMap:
        components = dict(self.item.address.components)
        bindings = self.bindings_set.bindings
        if len(payload_indices) != len(bindings):
            raise ValueError(
                "Aggregate payload index cardinality mismatch: "
                f"{payload_indices!r} for {len(bindings)} binding(s)."
            )
        for binding, payload_index in zip(bindings, payload_indices):
            components[binding.component] = binding.component_value_for_payload_index(
                payload_index
            )
        return components

    def shape_component_values(self, shape_dict: ShapePayloadMap) -> ComponentMap:
        if not self.bindings_set.bindings:
            return dict(self.item.address.components)
        plane_indices = ROIPlaneMetadata.from_shape_payload(shape_dict).indices()
        return self.component_values(plane_indices)


class NapariAggregateAxisBindingBuilder:
    """Bind payload-local axes through their exact declared component domains."""

    @classmethod
    def bindings(
        cls,
        items: Sequence[NapariStreamLayerItem],
        component_axis_semantics: ViewerComponentAxisSemantics,
    ) -> NapariAggregateAxisBindingSet:
        if not items:
            return NapariAggregateAxisBindingSet()
        axis_components = component_axis_semantics.layout.components_in(NapariSlots.Stack)
        declared_component_values = component_axis_semantics.required_component_values(
            axis_components
        )
        extents = cls._aggregate_extents(items)
        if not extents:
            if any(item.plane_component_domain for item in items):
                raise ValueError(
                    "Napari payload declares plane component values without a "
                    "payload-local plane axis."
                )
            return NapariAggregateAxisBindingSet()
        plane_domains = tuple(item.plane_component_domain.entries for item in items)
        present_domains = tuple(domain for domain in plane_domains if domain)
        if not present_domains:
            raise ValueError(
                "Napari aggregate payload axes require an exact "
                "plane_component_values declaration."
            )
        first_domain = present_domains[0]
        if len(present_domains) != len(items) or any(
            domain != first_domain for domain in present_domains[1:]
        ):
            raise ValueError(
                "Napari aggregate payload route has inconsistent plane component "
                f"domains: {plane_domains!r}."
            )
        if len(first_domain) > len(extents):
            raise ValueError(
                "Napari aggregate payload declares more component axes than its "
                f"payload shape exposes: {len(first_domain)} > {len(extents)}."
            )

        route_component_values = cls._route_component_values(items, axis_components)
        bindings: list[NapariAggregateAxisBinding] = []
        used_components: set[str] = set()
        for payload_axis, entry in enumerate(first_domain):
            component = entry.component
            values = tuple(entry.values)
            if component not in axis_components:
                raise ValueError(
                    "Napari aggregate payload component axis is not configured for "
                    f"stack display: {component!r}."
                )
            if component in used_components:
                raise ValueError(
                    "Napari aggregate payload declares component axis more than once: "
                    f"{component!r}."
                )
            if len(values) != extents[payload_axis]:
                raise ValueError(
                    "Napari aggregate payload component axis cardinality mismatch: "
                    f"{component!r} declares {len(values)} value(s) for extent "
                    f"{extents[payload_axis]}."
                )
            unknown_values = tuple(
                value
                for value in values
                if value not in declared_component_values[component]
            )
            if unknown_values:
                raise ValueError(
                    "Napari aggregate payload component axis contains values outside "
                    f"the viewer domain for {component!r}: {unknown_values!r}."
                )
            if len(route_component_values[component]) > 1:
                raise ValueError(
                    "Napari aggregate payload component axis is also varying across "
                    f"routed items: {component!r}."
                )
            bindings.append(
                NapariAggregateAxisBinding(
                    component=component,
                    payload_axis=payload_axis,
                    values=values,
                )
            )
            used_components.add(component)
        return NapariAggregateAxisBindingSet(tuple(bindings))

    @staticmethod
    def _route_component_values(
        items: Sequence[NapariStreamLayerItem],
        axis_components: Sequence[str],
    ) -> ComponentValues:
        return {
            component: sorted(
                {
                    item.address.components[component]
                    for item in items
                    if component in item.address.components
                },
                key=ViewerComponentValueOrdering.key,
            )
            for component in axis_components
        }

    @classmethod
    def _aggregate_extents(
        cls,
        items: Sequence[NapariStreamLayerItem],
    ) -> tuple[int, ...]:
        extents = tuple(cls._item_aggregate_extents(item) for item in items)
        present = tuple(value for value in extents if value)
        if not present:
            return ()
        first = present[0]
        if any(value != first for value in present):
            raise ValueError(
                "Napari aggregate payload route has inconsistent internal "
                f"axis extents: {present!r}."
            )
        return first

    @classmethod
    def _item_aggregate_extents(
        cls,
        item: NapariStreamLayerItem,
    ) -> tuple[int, ...]:
        if item.address.stream_layer_data_type is StreamingDataType.IMAGE:
            return cls._image_aggregate_extents(item)
        if item.address.stream_layer_data_type is StreamingDataType.SHAPES:
            return cls._shape_aggregate_extents(item.data)
        return ()

    @staticmethod
    def _image_aggregate_extents(
        item: NapariStreamLayerItem,
    ) -> tuple[int, ...]:
        shape = tuple(int(dimension) for dimension in np.asarray(item.data).shape)
        return tuple(
            shape[axis]
            for axis in NapariImagePayloadAxisLabelPolicy.local_axis_indices(
                item.data,
                item.image_metadata,
            )
        )

    @staticmethod
    def _shape_aggregate_extents(data: LayerData) -> tuple[int, ...]:
        if not isinstance(data, Sequence) or isinstance(data, (str, bytes)):
            return ()
        return ROIPlaneMetadata.common_shape(tuple(
            ROIPlaneMetadata.from_shape_payload(shape_dict).metadata
            for shape_dict in data if isinstance(shape_dict, Mapping)
        ))
