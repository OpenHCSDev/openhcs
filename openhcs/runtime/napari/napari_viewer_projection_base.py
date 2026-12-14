from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Mapping
from dataclasses import dataclass
from typing import ClassVar, Generic, Sequence, cast

import numpy as np
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.runtime.viewer.viewer_control_options import ViewerStateControlOptions
from arraypipe.runtime.viewer.viewer_control_protocol import ViewerControlField
from arraypipe.runtime.viewer.viewer_payload_summary import (
    ViewerPayloadField,
    ViewerPayloadRecord,
    ViewerPayloadSummary,
)
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlResponseField,
    ViewerDescriptorField,
    ViewerLayerField,
)
from arraypipe.source.source_spatial_domain import SourceSpatialDomain
from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming.receivers.napari.layer_inspection import NapariNativeLayerTransformInspection
from polystore.streaming.receivers.napari.viewport_presentation import NapariNativeViewportPresentation
from python_introspect import to_jsonable
from zmqruntime.viewer_protocol import ViewerNativeLayerTransform, ViewerWireField

from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_axis_presentation import NapariDimensionLayerState
from openhcs.runtime.napari.napari_result_selection import NapariResultElementSelections
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_shape_payloads import ShapeCoordinateBounds
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariLayerHandle,
    NapariStreamLayerItem,
    NapariViewerLayerCreator,
)
from openhcs.runtime.napari.napari_viewer_models import (
    _ACK_SUCCESS,
    NAPARI_MAX_NONZERO_COORDINATE_PROJECTION_COUNT,
    NAPARI_MAX_NONZERO_EXAMPLE_COORDINATE_COUNT,
    NapariViewerProjectionRequestT,
    NapariWireValue,
    napari_array_summary,
    napari_json_scalar,
    napari_nonzero_coordinate_summary,
)
from openhcs.runtime.viewer.viewer_families import NapariViewer


@dataclass(frozen=True, slots=True)
class NapariDimensionLayerProjection(Generic[NapariViewerProjectionRequestT]):
    """One Napari viewer projection bound to one layer's dimension state."""

    projection: NapariViewerProjectionABC[NapariViewerProjectionRequestT]
    dimension_state: NapariDimensionLayerState

    def component_values_for(
        self,
        items: tuple[NapariStreamLayerItem, ...],
    ) -> tuple[dict[str, ComponentValue], ...]:
        controls = self.projection.state_controls()
        if not controls.include_component_values:
            return ()
        aggregate_axis_bindings = (
            self.dimension_state.for_dimension_state_component_values_for()
        )
        return tuple(
            aggregate_axis_bindings.for_item(item).scalar_components()
            for item in self.projection._bounded_items(
                items,
                controls.max_component_values_per_layer,
            )
        )

    def payload_summaries_for(
        self,
        items: tuple[NapariStreamLayerItem, ...],
    ) -> tuple[dict[str, NapariWireValue], ...]:
        controls = self.projection.state_controls()
        if not controls.include_payload_summaries:
            return ()
        aggregate_axis_bindings = (
            self.dimension_state.for_dimension_state_payload_summaries_for()
        )
        return tuple(
            self.projection.payload_summary(
                item,
                aggregate_axis_bindings.for_item(item).scalar_components(),
                item.data,
                aggregate_axis_bindings,
            ).to_wire_mapping()
            for item in self.projection._bounded_items(
                items,
                controls.max_payload_summaries_per_layer,
            )
        )

    def axis_component_values(self) -> dict[str, list[ComponentValue]]:
        if self.dimension_state.presentation is None:
            return {}
        return {
            component: list(values)
            for component, values in (
                self.dimension_state.presentation.projection.component_values.items()
            )
        }

    def routed_component_values(self) -> dict[str, list[ComponentValue]]:
        if self.dimension_state.presentation is None:
            return {}
        return {
            component: list(values)
            for component, values in (
                self.dimension_state.presentation.projection.routed_component_values.items()
            )
        }

    def routed_component_coordinates(self) -> tuple[tuple[ComponentValue, ...], ...]:
        if self.dimension_state.presentation is None:
            return ()
        return self.dimension_state.presentation.projection.routed_component_coordinates


@dataclass(frozen=True)
class NapariViewerProjectionABC(ABC, Generic[NapariViewerProjectionRequestT]):
    """Shared projection of live Napari route and component stores."""

    MAX_NONZERO_COORDINATE_PROJECTION_COUNT: ClassVar[int] = (
        NAPARI_MAX_NONZERO_COORDINATE_PROJECTION_COUNT
    )
    MAX_NONZERO_EXAMPLE_COORDINATE_COUNT: ClassVar[int] = (
        NAPARI_MAX_NONZERO_EXAMPLE_COORDINATE_COUNT
    )
    payload_summary_type: ClassVar[type[ViewerPayloadSummary]] = ViewerPayloadSummary
    payload_record_type: ClassVar[type[ViewerPayloadRecord]] = ViewerPayloadRecord

    server: NapariViewerServerHost
    viewer: NapariViewerLayerCreator
    request: NapariViewerProjectionRequestT

    def wire_envelope(
        self,
        *,
        response_type: str,
        layers: tuple[dict[str, NapariWireValue], ...],
    ) -> dict[str, NapariWireValue]:
        viewport_control = NapariNativeViewportPresentation.for_viewer(self.viewer)
        return {
            ViewerControlResponseField.TYPE.value: response_type,
            ViewerControlResponseField.STATUS.value: _ACK_SUCCESS,
            ViewerControlField.VIEWER.value: {
                ViewerDescriptorField.TYPE.value: NapariViewer.wire_value,
                ViewerDescriptorField.TITLE.value: self.server.napari_window_title,
            },
            ViewerControlField.LAYER_COUNT.value: len(layers),
            ViewerControlField.LAYERS.value: layers,
            ViewerControlField.NATIVE_VIEWPORT.value: (
                viewport_control.snapshot().to_wire_mapping()
                if viewport_control is not None
                else None
            ),
        }

    def route_keys(self) -> tuple[str, ...]:
        route_keys = tuple(
            dict.fromkeys(
                (
                    *self.server.layer_route_state.layer_titles,
                    *self.server.component_groups.groups,
                )
            )
        )
        route_key = self._route_key_filter()
        if route_key is None:
            return route_keys
        return tuple(candidate for candidate in route_keys if candidate == route_key)

    def layer_state_for(self, route_key: str) -> dict[str, NapariWireValue]:
        dimension_state = self.server.layer_route_state.route(route_key).dimension_state()
        group = self.server.component_groups.group(route_key)
        items = group.existing_items()
        layer = self.mounted_layer(route_key)
        intensity_control = NapariNativeImageIntensityPresentation.for_layer(layer)
        native_intensity = (
            intensity_control.snapshot() if intensity_control is not None else None
        )
        if items is None:
            item_tuple: tuple[NapariStreamLayerItem, ...] = ()
        else:
            item_tuple = tuple(items)
        layer_visible = False
        layer_selected = False
        data_shape: tuple[int, ...] = ()
        native_transform = ViewerNativeLayerTransform()
        if layer is not None:
            layer_visible = bool(layer.visible)
            layer_selected = layer is self.viewer.layers.selection.active
            data_shape = self.layer_data_shape(layer)
            native_transform = self.layer_native_transform(layer)
        result_selection = NapariResultElementSelections(layer).state()
        dimension_projection = self.for_dimension_state(dimension_state)
        component_values = dimension_projection.component_values_for(item_tuple)
        payload_summaries = dimension_projection.payload_summaries_for(item_tuple)
        producer_identities = tuple(
            sorted(
                group.producer_identities(),
                key=lambda producer: producer.output_key,
            )
        )
        return {
            ViewerLayerField.ROUTE_KEY.value: route_key,
            ViewerLayerField.PRODUCER_IDENTITIES.value: tuple(
                producer.to_payload() for producer in producer_identities
            ),
            ViewerLayerField.TITLE.value: self.layer_title(route_key),
            ViewerLayerField.MOUNTED.value: layer is not None,
            ViewerLayerField.ITEM_COUNT.value: len(item_tuple),
            ViewerLayerField.DATA_TYPES.value: tuple(
                dict.fromkeys(
                    item.address.stream_layer_data_type.value for item in item_tuple
                )
            ),
            ViewerLayerField.COMPONENT_VALUES.value: component_values,
            ViewerLayerField.COMPONENT_VALUE_COUNT.value: len(item_tuple),
            ViewerLayerField.COMPONENT_VALUES_TRUNCATED.value: (
                len(component_values) < len(item_tuple)
            ),
            ViewerLayerField.PAYLOAD_SUMMARIES.value: payload_summaries,
            ViewerLayerField.PAYLOAD_SUMMARY_COUNT.value: len(item_tuple),
            ViewerLayerField.PAYLOAD_SUMMARIES_TRUNCATED.value: (
                len(payload_summaries) < len(item_tuple)
            ),
            ViewerLayerField.AXIS_LABELS.value: dimension_state.axis_labels,
            ViewerLayerField.STACK_AXES.value: dimension_state.stack_axes,
            ViewerLayerField.AXIS_OFFSETS.value: dimension_state.axis_offsets,
            ViewerLayerField.SCALAR_LABELS.value: dimension_state.scalar_labels,
            ViewerLayerField.LABELS.value: dimension_state.labels,
            ViewerLayerField.AXIS_COMPONENT_VALUES.value: (
                dimension_projection.axis_component_values()
            ),
            ViewerLayerField.ROUTED_COMPONENT_VALUES.value: (
                dimension_projection.routed_component_values()
            ),
            ViewerLayerField.ROUTED_COMPONENT_COORDINATES.value: (
                dimension_projection.routed_component_coordinates()
            ),
            ViewerLayerField.DATA_SHAPE.value: data_shape,
            ViewerLayerField.NATIVE_TRANSFORM.value: native_transform.to_wire_mapping(),
            ViewerLayerField.NATIVE_INTENSITY.value: (
                native_intensity.to_wire_mapping()
                if native_intensity is not None
                else None
            ),
            ViewerLayerField.VISIBLE.value: layer_visible,
            ViewerLayerField.SELECTED.value: layer_selected,
            ViewerLayerField.FEATURE_ROW_COUNT.value: (
                result_selection.feature_row_count
            ),
            ViewerLayerField.SELECTED_DATA_INDICES.value: (
                result_selection.selected_data_indices
            ),
            ViewerLayerField.PENDING_UPDATE.value: (
                route_key in self.server.layer_route_state.layer_pending_updates
            ),
        }

    def for_dimension_state(
        self,
        dimension_state: NapariDimensionLayerState,
    ) -> NapariDimensionLayerProjection[NapariViewerProjectionRequestT]:
        """Bind this viewer projection to one layer's dimension state."""
        return NapariDimensionLayerProjection(
            projection=self,
            dimension_state=dimension_state,
        )

    @staticmethod
    def _bounded_items(
        items: tuple[NapariStreamLayerItem, ...],
        limit: int | None,
    ) -> tuple[NapariStreamLayerItem, ...]:
        return items[:limit]

    @abstractmethod
    def state_controls(self) -> ViewerStateControlOptions:
        """Return the state-detail controls for this projection."""

    @abstractmethod
    def _route_key_filter(self) -> str | None:
        """Return the route selected by this projection, when any."""

    def layer_title(self, route_key: str) -> str | None:
        if route_key not in self.server.layer_route_state.layer_titles:
            return None
        return self.server.layer_route_state.route(route_key).title()

    def layer_is_mounted(self, route_key: str) -> bool:
        return self.mounted_layer(route_key) is not None

    def mounted_layer(self, route_key: str) -> NapariLayerHandle | None:
        route_handle = self.server.layer_route_state.route(route_key)
        if not route_handle.has_layer():
            return None
        layer = route_handle.layer()
        if layer not in self.viewer.layers:
            return None
        return layer

    @classmethod
    def layer_data_shape(cls, layer: NapariLayerHandle) -> tuple[int, ...]:
        data = layer.data
        if isinstance(data, np.ndarray):
            return tuple(int(axis) for axis in data.shape)
        if isinstance(data, list):
            return (len(data),)
        raise TypeError(
            "Napari layer data must be an ndarray or vector-shape list, "
            f"got {type(data).__name__}."
        )

    @classmethod
    def layer_native_transform(
        cls,
        layer: NapariLayerHandle,
    ) -> ViewerNativeLayerTransform:
        return NapariNativeLayerTransformInspection(layer).snapshot()

    @classmethod
    def payload_summary(
        cls,
        item: NapariStreamLayerItem,
        components: Mapping[str, ComponentValue],
        data: LayerData,
        aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
    ) -> ViewerPayloadSummary:
        summary: dict[str, NapariWireValue] = {
            ViewerPayloadField.DATA_TYPE.value: item.address.stream_layer_data_type.value,
            ViewerPayloadField.PATH.value: item.address.path,
            ViewerPayloadField.COMPONENTS.value: dict(components),
            "payload_type": type(data).__name__,
            "source_voxel_spacing": cast(
                NapariWireValue,
                to_jsonable(item.image_metadata.source_voxel_spacing),
            ),
        }
        summary.update(
            item.image_metadata.source_spatial_domain.to_viewer_wire_mapping()
        )
        if aggregate_axis_bindings is not None and aggregate_axis_bindings.bindings:
            summary["aggregate_component_values"] = {
                binding.component: tuple(binding.values)
                for binding in aggregate_axis_bindings.bindings
            }
        if isinstance(data, np.ndarray):
            summary.update(cls.array_summary(data))
        elif isinstance(data, (list, tuple)):
            summary.update(item_count=len(data), nonzero_count=len(data))
            summary.update(cls.shape_payload_summary(data))
        return cls.payload_summary_type.from_wire_mapping(summary)

    @classmethod
    def shape_payload_summary(
        cls,
        payloads: Sequence[NapariWireValue],
    ) -> dict[str, NapariWireValue]:
        shape_payload_count = 0
        missing_source_shape_count = 0
        coordinate_count = 0
        out_of_bounds_count = 0
        aggregate_bounds = ShapeCoordinateBounds.empty()
        for payload in payloads:
            if not isinstance(payload, Mapping):
                continue
            shape_payload_count += 1
            source_shape = cls.shape_source_spatial_shape(payload)
            if source_shape is None:
                missing_source_shape_count += 1
            bounds = ShapeCoordinateBounds.from_shape_payload(payload)
            if bounds is None:
                continue
            coordinate_count += bounds.coordinate_count
            aggregate_bounds = aggregate_bounds.union(bounds)
            if source_shape is not None and bounds.outside_source_shape(source_shape):
                out_of_bounds_count += 1

        summary: dict[str, NapariWireValue] = {
            "shape_payload_count": shape_payload_count,
            "missing_source_spatial_shape_count": missing_source_shape_count,
            "shape_coordinate_count": coordinate_count,
            "shape_out_of_source_bounds_count": out_of_bounds_count,
        }
        if aggregate_bounds.has_coordinates:
            summary["shape_coordinate_bounds_yx"] = aggregate_bounds.to_wire_mapping()
        return summary

    @staticmethod
    def shape_source_spatial_shape(
        payload: Mapping[str, NapariWireValue],
    ) -> tuple[int, int] | None:
        metadata = payload.get(ViewerWireField.METADATA.value)
        if not isinstance(metadata, Mapping):
            return None
        return SourceSpatialDomain.from_viewer_wire_mapping(
            metadata,
            source_label="Napari shape payload state projection",
            value_name="Napari shape payload",
        ).source_shape_yx

    @classmethod
    def array_summary(cls, array: np.ndarray) -> dict[str, NapariWireValue]:
        return napari_array_summary(
            array,
            max_projection_count=cls.MAX_NONZERO_COORDINATE_PROJECTION_COUNT,
            max_example_count=cls.MAX_NONZERO_EXAMPLE_COORDINATE_COUNT,
        )

    @classmethod
    def nonzero_coordinate_summary(
        cls,
        array: np.ndarray,
        *,
        nonzero_count: int,
    ) -> dict[str, NapariWireValue]:
        """Project exact bounds and bounded examples for sparse array payloads."""
        return napari_nonzero_coordinate_summary(
            array,
            nonzero_count=nonzero_count,
            max_projection_count=cls.MAX_NONZERO_COORDINATE_PROJECTION_COUNT,
            max_example_count=cls.MAX_NONZERO_EXAMPLE_COORDINATE_COUNT,
        )

    @staticmethod
    def json_scalar(value: np.generic | bool | int | float | str) -> NapariWireValue:
        return napari_json_scalar(value)
