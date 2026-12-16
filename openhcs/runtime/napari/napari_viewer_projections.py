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
from openhcs.runtime.napari.napari_server_host import NapariViewerServerHost
from openhcs.runtime.napari.napari_shape_payloads import _NapariShapePayloadBudget
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerData,
    NapariStreamLayerItem,
)
from openhcs.runtime.napari.napari_viewer_models import NapariWireValue
from openhcs.runtime.napari.napari_viewer_projection_base import NapariViewerProjectionABC


try:
    import napari
except ImportError:
    napari = None


class NapariViewerStateProjection(NapariViewerProjectionABC[ViewerStateControlOptions]):
    """Project live Napari route/component stores into agent-readable state."""

    @classmethod
    def compact_for_server(
        cls,
        server: NapariViewerServerHost,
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
                    self.server.component_groups.group(route_key).item_count()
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
        items = self.server.component_groups.group(route_key).existing_items()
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
        item_bindings = aggregate_bindings.for_item(item)
        records = []
        for aggregate_indices in cls.aggregate_index_tuples(aggregate_bindings):
            components = item_bindings.component_values(aggregate_indices)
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
