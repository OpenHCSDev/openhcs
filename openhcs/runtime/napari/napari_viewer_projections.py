from __future__ import annotations

from collections.abc import Mapping
from itertools import product

import numpy as np
from arraypipe.axes.viewer_component_coordinates import ComponentValue
from arraypipe.payload.runtime_image_values import ImagePayloadMetadata
from arraypipe.runtime.viewer.viewer_array_summary import ViewerArrayValueSummary
from arraypipe.runtime.viewer.viewer_control_options import (
    ViewerNativeDimensions,
    ViewerStateControlOptions,
)
from arraypipe.runtime.viewer.viewer_control_protocol import ViewerControlField
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerLayerField,
    ViewerPayloadProjectionOptions,
)

from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_axis_presentation import NapariDimensionLayerState
from openhcs.runtime.napari.napari_shape_payloads import _NapariShapePayloadBudget
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_models import NapariWireValue
from abc import ABC, abstractmethod
from typing import ClassVar, Generic, Sequence, cast
from arraypipe.runtime.viewer.viewer_payload_summary import (
    ViewerPayloadField,
    ViewerPayloadRecord,
    ViewerPayloadSummary,
)
from arraypipe.runtime.viewer.viewer_protocol import (
    ViewerControlResponseField,
    ViewerDescriptorField,
)
from arraypipe.source.source_spatial_domain import SourceSpatialDomain
from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming.receivers.napari.layer_inspection import NapariNativeLayerTransformInspection
from polystore.streaming.receivers.napari.viewport_presentation import NapariNativeViewportPresentation
from python_introspect import to_jsonable
from zmqruntime.viewer_protocol import ViewerNativeLayerTransform, ViewerWireField
from openhcs.runtime.napari.napari_result_selection import NapariResultElementSelections
from openhcs.runtime.napari.napari_shape_payloads import ShapeCoordinateBounds
from openhcs.runtime.napari.napari_viewer_models import (
    _ACK_SUCCESS,
    NAPARI_MAX_NONZERO_COORDINATE_PROJECTION_COUNT,
    NAPARI_MAX_NONZERO_EXAMPLE_COORDINATE_COUNT,
    NapariViewerProjectionRequestT,
    napari_array_summary,
    napari_json_scalar,
)
from openhcs.runtime.viewer.viewer_families import NapariViewer
from dataclasses import dataclass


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

    server: object
    viewer: object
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
        items = self.server.component_groups.existing_items(route_key)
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
        controls = self.state_controls()
        if controls.include_component_values:
            cv_bindings = dimension_state.for_dimension_state_component_values_for()
            component_values = tuple(
                cv_bindings.scalar_components_for_item(item)
                for item in self._bounded_items(
                    item_tuple, controls.max_component_values_per_layer
                )
            )
        else:
            component_values = ()
        if controls.include_payload_summaries:
            ps_bindings = dimension_state.for_dimension_state_payload_summaries_for()
            payload_summaries = tuple(
                self.payload_summary(
                    item,
                    ps_bindings.scalar_components_for_item(item),
                    item.data,
                    ps_bindings,
                ).to_wire_mapping()
                for item in self._bounded_items(
                    item_tuple, controls.max_payload_summaries_per_layer
                )
            )
        else:
            payload_summaries = ()
        axis_projection = (
            None
            if dimension_state.presentation is None
            else dimension_state.presentation.projection
        )
        producer_identities = tuple(
            sorted(
                self.server.component_groups.producer_identities(route_key),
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
                {}
                if axis_projection is None
                else {
                    component: list(values)
                    for component, values in axis_projection.component_values.items()
                }
            ),
            ViewerLayerField.ROUTED_COMPONENT_VALUES.value: (
                {}
                if axis_projection is None
                else {
                    component: list(values)
                    for component, values in axis_projection.routed_component_values.items()
                }
            ),
            ViewerLayerField.ROUTED_COMPONENT_COORDINATES.value: (
                ()
                if axis_projection is None
                else axis_projection.routed_component_coordinates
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

    def mounted_layer(self, route_key: str) -> object | None:
        route_handle = self.server.layer_route_state.route(route_key)
        if not route_handle.has_layer():
            return None
        layer = route_handle.layer()
        if layer not in self.viewer.layers:
            return None
        return layer

    @classmethod
    def layer_data_shape(cls, layer: object) -> tuple[int, ...]:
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
        layer: object,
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

    @staticmethod
    def json_scalar(value: np.generic | bool | int | float | str) -> NapariWireValue:
        return napari_json_scalar(value)



try:
    import napari
except ImportError:
    napari = None


class NapariViewerStateProjection(NapariViewerProjectionABC[ViewerStateControlOptions]):
    """Project live Napari route/component stores into agent-readable state."""

    @classmethod
    def compact_for_server(
        cls,
        server: object,
        *,
        route_key: str | None = None,
    ) -> NapariViewerStateProjection:
        """Build a compact state projection omitting component values and payload summaries."""
        return cls(
            server=server,
            viewer=server.require_viewer(),
            request=ViewerStateControlOptions.from_overrides(
                route_key=route_key,
                include_component_values=False,
                include_payload_summaries=False,
            ),
        )

    def state_controls(self) -> ViewerStateControlOptions:
        return self.request

    def _route_key_filter(self) -> str | None:
        return self.request.route_key

    @staticmethod
    def native_dimensions(viewer) -> ViewerNativeDimensions:
        """Read live Dims/camera/canvas, including changes made by the user."""
        dims = viewer.dims
        return ViewerNativeDimensions(
            order=tuple(int(axis) for axis in dims.order),
            ndisplay=int(dims.ndisplay),
            displayed_axes=tuple(
                str(dims.axis_labels[axis]) for axis in dims.displayed
            ),
            point=tuple(float(value) for value in dims.point),
            camera_angles=tuple(float(angle) for angle in viewer.camera.angles),
            canvas_size=(
                (
                    int(viewer.window.qt_viewer.canvas.native.width()),
                    int(viewer.window.qt_viewer.canvas.native.height()),
                )
                if isinstance(viewer, napari.Viewer)
                else None
            ),
        )

    def to_wire_mapping(self) -> dict[str, NapariWireValue]:
        route_keys = self.route_keys()
        layers = tuple(self.layer_state_for(route_key) for route_key in route_keys)
        wire_mapping = self.wire_envelope(response_type="state_ack", layers=layers)
        wire_mapping.update(
            {
                ViewerControlField.NATIVE_DIMENSIONS.value: self.native_dimensions(
                    self.viewer
                ).to_wire_mapping(),
                ViewerControlField.ACTIVE_DIMENSION_LABEL_ROUTE.value: (
                    self.server.layer_route_state.active_dimension_label_route
                ),
                ViewerControlField.VIEWER_NDIM.value: int(self.viewer.dims.ndim),
                ViewerControlField.CURRENT_STEP.value: tuple(
                    int(step) for step in self.viewer.dims.current_step
                ),
                ViewerControlField.AXIS_LABELS.value: tuple(
                    str(label) for label in self.viewer.dims.axis_labels
                ),
                ViewerControlField.COMPONENT_GROUP_COUNT.value: len(
                    self.server.component_groups
                ),
                ViewerControlField.COMPONENT_ITEM_COUNT.value: sum(
                    self.server.component_groups.item_count(route_key)
                    for route_key in route_keys
                ),
            }
        )
        return wire_mapping


class NapariViewerPayloadProjection(
    NapariViewerProjectionABC[ViewerPayloadProjectionOptions]
):
    """Project live Napari layer payloads with axis-coordinate evidence."""

    def state_controls(self) -> ViewerStateControlOptions:
        return ViewerStateControlOptions.from_overrides(
            route_key=self.request.controls.route_key,
        )

    def to_wire_mapping(self) -> dict[str, NapariWireValue]:
        payload_budget = _NapariShapePayloadBudget(
            self.request.max_total_shape_payloads
        )
        layers = tuple(
            self.layer_payloads_for(route_key, payload_budget)
            for route_key in self.route_keys()
        )
        return self.wire_envelope(response_type="payloads_ack", layers=layers)

    def _route_key_filter(self) -> str | None:
        return self.request.controls.route_key

    def layer_payloads_for(
        self,
        route_key: str,
        payload_budget: _NapariShapePayloadBudget | None = None,
    ) -> dict[str, NapariWireValue]:
        if payload_budget is None:
            payload_budget = _NapariShapePayloadBudget(
                self.request.max_total_shape_payloads
            )
        layer_state = self.layer_state_for(route_key)
        items = self.server.component_groups.existing_items(route_key)
        item_tuple: tuple[NapariStreamLayerItem, ...] = ()
        if items is not None:
            item_tuple = tuple(items)
        dimension_state = self.server.layer_route_state.route(route_key).dimension_state()
        return {
            ViewerLayerField.ROUTE_KEY.value: route_key,
            ViewerLayerField.PRODUCER_IDENTITIES.value: layer_state[
                ViewerLayerField.PRODUCER_IDENTITIES.value
            ],
            ViewerLayerField.TITLE.value: layer_state[ViewerLayerField.TITLE.value],
            ViewerLayerField.MOUNTED.value: layer_state[ViewerLayerField.MOUNTED.value],
            ViewerLayerField.ITEM_COUNT.value: len(item_tuple),
            ViewerLayerField.AXIS_LABELS.value: layer_state[
                ViewerLayerField.AXIS_LABELS.value
            ],
            ViewerLayerField.STACK_AXES.value: layer_state[
                ViewerLayerField.STACK_AXES.value
            ],
            ViewerLayerField.PENDING_UPDATE.value: layer_state[
                ViewerLayerField.PENDING_UPDATE.value
            ],
            ViewerLayerField.PAYLOADS.value: tuple(
                record
                for item in item_tuple
                for record in self.records_for_item(
                    item,
                    route_key,
                    dimension_state,
                    payload_budget,
                )
            ),
        }

    @classmethod
    def projected_item_slices(
        cls,
        item: NapariStreamLayerItem,
        dimension_state: NapariDimensionLayerState,
        *,
        context: str,
        predicate,
    ) -> tuple[tuple[NapariStreamLayerItem, LayerData, dict[str, ComponentValue], tuple[int, ...], tuple[int, ...]], ...]:
        """Yield matched (item, data_slice, components, axis_indices, aggregate_indices) tuples."""
        presentation = dimension_state.presentation
        if presentation is None:
            if not predicate(()):
                return ()
            return ((item, item.data, dict(item.address.components), (), ()),)
        aggregate_bindings = presentation.aggregate_axis_bindings
        records = []
        for aggregate_indices in cls.aggregate_index_tuples(aggregate_bindings):
            components = aggregate_bindings.component_values_for_item(
                item, aggregate_indices
            )
            axis_indices = presentation.projection.coordinate_index(
                components, context=context
            )
            if not predicate(axis_indices):
                continue
            records.append(
                (
                    item,
                    cls.aggregate_data_slice(item.data, aggregate_indices),
                    dict(components),
                    axis_indices,
                    aggregate_indices,
                )
            )
        return tuple(records)

    def records_for_item(
        self,
        item: NapariStreamLayerItem,
        route_key: str,
        dimension_state: NapariDimensionLayerState,
        payload_budget: _NapariShapePayloadBudget,
    ) -> tuple[dict[str, NapariWireValue], ...]:
        return tuple(
            self.record_for_item(
                matched_item,
                route_key,
                aggregate_indices,
                axis_indices,
                components=components,
                data=data,
                payload_budget=payload_budget,
            )
            for matched_item, data, components, axis_indices, aggregate_indices in self.projected_item_slices(
                item,
                dimension_state,
                context="Napari payload inspection",
                predicate=lambda idx: self.axis_indices_match(idx, dimension_state),
            )
        )

    def axis_indices_match(
        self,
        axis_indices: tuple[int, ...],
        dimension_state: NapariDimensionLayerState,
    ) -> bool:
        if self.request.controls.axis_indices is None:
            return True
        if isinstance(self.request.controls.axis_indices, Mapping):
            return self.semantic_axis_indices_match(
                axis_indices,
                dimension_state,
                self.request.controls.axis_indices,
            )
        return tuple(axis_indices) == self.request.controls.axis_indices

    @staticmethod
    def semantic_axis_indices_match(
        axis_indices: tuple[int, ...],
        dimension_state: NapariDimensionLayerState,
        semantic_axis_indices: Mapping[str, int],
    ) -> bool:
        return dimension_state.for_dimension_state_semantic_axis_indices_match(semantic_axis_indices, axis_indices)

    @staticmethod
    def aggregate_index_tuples(
        aggregate_axis_bindings: NapariAggregateAxisBindingSet,
    ) -> tuple[tuple[int, ...], ...]:
        if not aggregate_axis_bindings.bindings:
            return ((),)
        return tuple(
            tuple(indices)
            for indices in product(
                *(range(binding.extent) for binding in aggregate_axis_bindings.bindings)
            )
        )

    def record_for_item(
        self,
        item: NapariStreamLayerItem,
        route_key: str,
        aggregate_indices: tuple[int, ...],
        axis_indices: tuple[int, ...],
        *,
        components: dict[str, ComponentValue],
        data: LayerData,
        payload_budget: _NapariShapePayloadBudget,
    ) -> dict[str, NapariWireValue]:
        array_values, array_value_summary = self.array_value_projection(
            item.data,
            image_metadata=item.image_metadata,
            aggregate_indices=aggregate_indices,
        )
        return self.payload_record_type(
            route_key=route_key,
            data_type=item.address.stream_layer_data_type.value,
            path=item.address.path,
            components=components,
            axis_indices=axis_indices,
            aggregate_axis_indices=aggregate_indices,
            summary=self.payload_summary(item, components, data),
            array_values=array_values,
            array_value_summary=array_value_summary,
            shape_payloads=self.shape_payloads(data, payload_budget),
        ).to_wire_mapping()

    @staticmethod
    def aggregate_data_slice(
        data: LayerData,
        aggregate_indices: tuple[int, ...],
    ) -> LayerData:
        if not aggregate_indices:
            return data
        if isinstance(data, np.ndarray):
            return data[aggregate_indices]
        return data

    def array_value_projection(
        self,
        source_data: LayerData,
        *,
        image_metadata: ImagePayloadMetadata | None = None,
        aggregate_indices: tuple[int, ...] = (),
    ) -> tuple[tuple[NapariWireValue, ...], ViewerArrayValueSummary]:
        if not self.request.controls.include_array_values:
            return (), ViewerArrayValueSummary()
        summary: dict[str, NapariWireValue] = {
            "requested": True,
            "included": False,
        }
        if not isinstance(source_data, np.ndarray):
            summary["omitted_reason"] = "payload_not_ndarray"
            return (), ViewerArrayValueSummary.from_wire_mapping(summary)

        data = source_data[aggregate_indices] if aggregate_indices else source_data
        sample, slice_summary = self.array_value_sample(
            data,
            image_metadata=image_metadata,
            source_data=source_data,
            removed_leading_axes=len(aggregate_indices),
        )
        summary.update(slice_summary)
        summary.update(
            {
                "dtype": str(sample.dtype),
                "shape": tuple(
                    int(axis_size) for axis_size in sample.shape
                ),
                "size": int(sample.size),
                "nonzero_count": int(
                    np.count_nonzero(sample)
                ),
            }
        )
        if sample.size > 0:
            summary["min"] = self.json_scalar(np.min(sample))
            summary["max"] = self.json_scalar(np.max(sample))
        if "omitted_reason" in summary:
            return (), ViewerArrayValueSummary.from_wire_mapping(summary)
        if sample.size > self.request.controls.max_array_elements:
            summary["omitted_reason"] = "max_array_elements_exceeded"
            summary["max_array_elements"] = self.request.controls.max_array_elements
            return (), ViewerArrayValueSummary.from_wire_mapping(summary)

        summary["included"] = True
        value = self.wire_value(sample)
        if isinstance(value, tuple):
            return value, ViewerArrayValueSummary.from_wire_mapping(summary)
        return (value,), ViewerArrayValueSummary.from_wire_mapping(summary)

    def array_value_sample(
        self,
        data: np.ndarray,
        *,
        image_metadata: ImagePayloadMetadata | None = None,
        source_data: np.ndarray | None = None,
        removed_leading_axes: int = 0,
    ) -> tuple[np.ndarray, dict[str, NapariWireValue]]:
        """Original bounded sampler; controls declare axes, metadata owns layout."""
        controls = self.request.controls
        return controls.for_controls_array_value_sample(data, image_metadata, removed_leading_axes, source_data)

    def shape_payloads(
        self,
        data: LayerData,
        payload_budget: _NapariShapePayloadBudget,
    ) -> tuple[dict[str, NapariWireValue], ...]:
        if not self.request.controls.include_shape_payloads:
            return ()
        if not isinstance(data, (list, tuple)):
            return ()
        record_limit = payload_budget.record_limit(
            self.request.controls.max_shape_payloads
        )
        if not record_limit:
            return ()
        records: list[dict[str, NapariWireValue]] = []
        for payload in data:
            if not isinstance(payload, Mapping):
                continue
            records.append(
                {
                    str(key): self.wire_value(value)
                    for key, value in (
                        self.request.shape_payload_projection.selected_items(payload)
                    )
                }
            )
            if len(records) >= record_limit:
                break
        payload_budget.consume(len(records))
        return tuple(records)

    @classmethod
    def wire_value(cls, value: NapariWireValue) -> NapariWireValue:
        if isinstance(value, np.ndarray):
            return cls.wire_value(value.tolist())
        if isinstance(value, np.generic):
            return NapariViewerStateProjection.json_scalar(value)
        if isinstance(value, Mapping):
            return {
                str(key): cls.wire_value(mapping_value)
                for key, mapping_value in value.items()
            }
        if isinstance(value, (list, tuple)):
            return tuple(cls.wire_value(item) for item in value)
        if isinstance(value, (str, int, float, bool)) or value is None:
            return value
        return str(value)
