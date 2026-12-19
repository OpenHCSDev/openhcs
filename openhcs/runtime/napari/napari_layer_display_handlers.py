"""Concrete Napari layer display handlers for image, points, and shapes payloads."""

from __future__ import annotations

from collections.abc import Mapping
from functools import singledispatch
from openhcs.core.boundary_coercion import coerce_sequence

try:
    from napari.layers import Shapes
except ImportError:
    pass



import logging
from contextlib import contextmanager
from dataclasses import dataclass, replace
from math import ceil
from typing import ClassVar, Sequence

from arraypipe.source.source_spatial_domain_adapters import dense_array_in_source_spatial_domain
from arraypipe.axes.axis_declarations import StackAxis
from arraypipe.axes.viewer_batch_payloads import ViewerComponentAxisSemantics
from arraypipe.axes.viewer_component_coordinates import (
    ComponentValue,
    ViewerComponentCoordinates,
)
from arraypipe.axes.viewer_component_system import ComponentValues
from arraypipe.runtime.viewer.viewer_measurement_controls import (
    ViewerPointCoordinates,
    ViewerResultElementCoordinates,
)
from polystore.streaming.receivers.napari.image_presentation import NapariNativeImageIntensityPresentation
from polystore.streaming_constants import StreamingDataType

from arraypipe.payload.roi_source_metadata import ROIFractionalZ
from openhcs.runtime.napari.napari_display_pipeline import (
    NapariLayerDisplayHandler,
    NapariLayerDisplayRequest,
)
from collections.abc import Mapping
from itertools import product
import numpy as np
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerLayerAxisProjection
from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_shape_payloads import shape_payload_parts
from openhcs.runtime.napari.napari_streaming_handlers import NapariStreamLayerItem
from openhcs.runtime.napari.napari_viewer_models import NapariWireValue
from openhcs.runtime.napari.napari_layer_kinds import (
    NapariImageLayer,
    NapariImageLayerPresentationPolicy,
    NapariPointsLayer,
)
from openhcs.runtime.napari.napari_streaming_handlers import (
    LayerKwargValue,
)
from openhcs.runtime.napari.napari_aggregate_axis_bindings import (
    napari_payload_axis_labels,
)
from openhcs.runtime.napari.napari_viewer_models import NapariLayerDisplayWork
from openhcs.runtime.viewer.napari_display_settings import NapariSlots

import colorsys
from dataclasses import field
from enum import Enum
from arraypipe.array_artifacts.payload_relations import ObjectArtifactSubjectBinding
from napari.layers.shapes._shapes_constants import ShapeType
from zmqruntime.viewer_protocol import ViewerWireField
from openhcs.runtime.napari.napari_axis_presentation import NapariAxisPresentation
from openhcs.runtime.napari.napari_streaming_handlers import (
    ShapePayloadMap,
)

class VisualMetadataField(str, Enum):
    """Optional visual metadata fields attached to Napari shape payloads."""

    CENTROID = "centroid"
    LABEL = "label"
    AREA = "area"
    COMPONENT = "component"

_MAX_ROI_LABEL = int(np.iinfo(np.uint32).max)

@singledispatch
def _coerce_shape_payload_map(value: object) -> ShapePayloadMap:
    raise TypeError(f'Expected Napari shape mapping, got {type(value).__name__}')

@_coerce_shape_payload_map.register(Mapping)
def _(value: ShapePayloadMap) -> ShapePayloadMap:
    return value


def _declared_shape_label(shape_dict: ShapePayloadMap) -> int | None:
    metadata = shape_dict.get(ViewerWireField.METADATA.value)
    if not isinstance(metadata, Mapping):
        return None
    label = metadata.get(VisualMetadataField.LABEL.value)
    if isinstance(label, np.integer):
        label = int(label)
    if isinstance(label, bool) or not isinstance(label, int):
        return None
    if label <= 0:
        raise ValueError(
            "Napari ROI shape metadata label must be a positive integer, "
            f"got {label!r}."
        )
    if label > _MAX_ROI_LABEL:
        raise ValueError(
            "Napari ROI shape metadata label exceeds the uint32 ROI-label "
            f"domain: {label!r}."
        )
    return label

@dataclass(frozen=True)
class NapariShapeLayerPayload:
    """Native N-D Napari Shapes data assembled from streamed ROI payloads."""

    data: list[np.ndarray]
    shape_types: list[ShapeType]
    features: dict[str, list[object]]
    ndim: int
    result_metadata: dict[str, object] = field(default_factory=dict)

    @property
    def color_projection(
        self,
    ) -> tuple[
        list[tuple[float, float, float, float]],
        list[tuple[float, float, float, float]],
    ]:
        """Project the payload's authoritative labels to (cycle, member_colors)."""
        labels = self.features.get(VisualMetadataField.LABEL.value, ())
        label_order = tuple(dict.fromkeys(labels))
        golden_ratio_conjugate = 0.618033988749895
        cycle = [
            (
                *colorsys.hsv_to_rgb(
                    (int(label) * golden_ratio_conjugate) % 1.0,
                    0.78,
                    1.0,
                ),
                1.0,
            )
            for label in label_order
        ]
        colors_by_label = dict(zip(label_order, cycle))
        return cycle, [colors_by_label[label] for label in labels]

    def chunks(
        self,
        *,
        max_shape_count: int,
        max_vertex_count: int,
    ) -> tuple[NapariShapeLayerPayload, ...]:
        """Partition members in order into bounded native Shapes work units."""

        if max_shape_count <= 0 or max_vertex_count <= 0:
            raise ValueError("Napari Shapes chunk limits must be positive.")
        if not self.data:
            return (self,)

        bounds: list[tuple[int, int]] = []
        start = 0
        vertex_count = 0
        for index, coordinates in enumerate(self.data):
            member_vertex_count = max(1, len(coordinates))
            shape_limit_reached = index - start >= max_shape_count
            vertex_limit_reached = (
                index > start and vertex_count + member_vertex_count > max_vertex_count
            )
            if shape_limit_reached or vertex_limit_reached:
                bounds.append((start, index))
                start = index
                vertex_count = 0
            vertex_count += member_vertex_count
        bounds.append((start, len(self.data)))
        return tuple(self._slice(start, stop) for start, stop in bounds)

    def _slice(self, start: int, stop: int) -> NapariShapeLayerPayload:
        result_metadata = dict(self.result_metadata)
        subject_ids = result_metadata.get(
            ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
        )
        if isinstance(subject_ids, tuple):
            result_metadata[ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE] = (
                subject_ids[start:stop]
            )
        return replace(
            self,
            data=self.data[start:stop],
            shape_types=self.shape_types[start:stop],
            features={
                name: values[start:stop] for name, values in self.features.items()
            },
            result_metadata=result_metadata,
        )

    def align_display_axes(
        self,
        presentation: NapariAxisPresentation,
    ) -> NapariShapeLayerPayload:
        """Project every ROI into the viewer's declaration-owned axis slots."""

        return replace(
            self,
            data=[
                presentation.align_coordinates(coordinates) for coordinates in self.data
            ],
            ndim=len(presentation.display_axis_components) + 2,
        )

    @classmethod
    def build(
        cls,
        *,
        layer_items: Sequence[NapariStreamLayerItem],
        axis_projection: ViewerLayerAxisProjection,
        aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
    ) -> NapariShapeLayerPayload:
        if aggregate_axis_bindings is None:
            aggregate_axis_bindings = NapariAggregateAxisBindingSet()

        shape_data: list[np.ndarray] = []
        shape_types: list[ShapeType] = []
        feature_columns: dict[str, list[object]] = {}
        row_count = 0
        object_subject_tokens: list[object] = []
        object_subject_ids: list[object] = []
        subject_metadata_member_count = 0
        reserved_labels = {
            label_id
            for item in layer_items
            for shape_dict in (_coerce_shape_payload_map(entry) for entry in coerce_sequence(item.data))
            if (label_id := _declared_shape_label(shape_dict)) is not None
        }
        next_fallback_label = 1

        def set_last_feature(name: str, value: object) -> None:
            if name not in feature_columns:
                feature_columns[name] = [None] * row_count + [value]
            else:
                feature_columns[name][-1] = value

        for item in layer_items:
            if not isinstance(item.data, Sequence) or isinstance(
                item.data,
                (str, bytes),
            ):
                raise TypeError(
                    "Napari SHAPES payload data must be a sequence of shape mappings."
                )
            for member_index, shape_dict in enumerate(item.data):
                if not isinstance(shape_dict, Mapping):
                    raise TypeError(
                        "Napari SHAPES payload entries must be shape mappings."
                    )
                shape_type_value = shape_dict.get(ViewerWireField.TYPE.value)
                if not isinstance(shape_type_value, str) or not shape_type_value:
                    raise TypeError(
                        "Napari SHAPES payload type must be a non-empty string."
                    )
                shape_type = ShapeType(shape_type_value)
                coordinates = np.asarray(shape_dict["coordinates"], dtype=float)
                if coordinates.ndim != 2 or coordinates.shape[1] != 2:
                    raise ValueError(
                        "Napari streamed ROI coordinates must be an Nx2 YX array, "
                        f"got shape {coordinates.shape!r}."
                    )
                components = aggregate_axis_bindings.shape_component_values_for_item(
                    item,
                    shape_dict,
                )
                indices = axis_projection.coordinate_index(
                    components,
                    context="Napari shape item",
                )
                if indices:
                    prefix = np.broadcast_to(
                        np.asarray(indices, dtype=float),
                        (len(coordinates), len(indices)),
                    )
                    coordinates = np.concatenate((prefix, coordinates), axis=1)

                metadata = shape_dict.get(ViewerWireField.METADATA.value, {})
                if not isinstance(metadata, Mapping):
                    raise TypeError("Napari SHAPES payload metadata must be a mapping.")
                subject_token = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_FEATURE
                )
                subject_id = metadata.get(
                    ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE
                )
                if subject_token is not None or subject_id is not None:
                    if subject_token is None or subject_id is None:
                        raise ValueError(
                            "OpenHCS ROI subject metadata requires both subject and ID."
                        )
                    subject_metadata_member_count += 1
                    object_subject_tokens.append(cls._feature_value(subject_token))
                    object_subject_ids.append(cls._feature_value(subject_id))
                label = _declared_shape_label(shape_dict)
                if label is None:
                    while next_fallback_label in reserved_labels:
                        next_fallback_label += 1
                    label = next_fallback_label
                    next_fallback_label += 1
                for column_values in feature_columns.values():
                    column_values.append(None)
                for name, value in ROIArchiveSourceMetadata.feature_metadata(metadata).items():
                    if name in (
                        ObjectArtifactSubjectBinding.SUBJECT_FEATURE,
                        ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE,
                    ):
                        continue
                    set_last_feature(str(name), cls._feature_value(value))
                set_last_feature(VisualMetadataField.LABEL.value, label)
                set_last_feature(ViewerWireField.PATH.value, item.address.path)
                set_last_feature(
                    NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE,
                    item.element_identity(member_index),
                )
                row_count += 1

                shape_data.append(coordinates)
                shape_types.append(shape_type)
        result_metadata: dict[str, object] = {}
        if subject_metadata_member_count:
            if subject_metadata_member_count != len(shape_data):
                raise ValueError(
                    "One Napari result layer cannot mix subject-bound and unbound ROIs."
                )
            subject_tokens = tuple(dict.fromkeys(object_subject_tokens))
            if len(subject_tokens) != 1:
                raise ValueError(
                    "One Napari result layer cannot mix multiple object subjects."
                )
            result_metadata = {
                ObjectArtifactSubjectBinding.SUBJECT_FEATURE: subject_tokens[0],
                ObjectArtifactSubjectBinding.SUBJECT_ID_FEATURE: tuple(
                    object_subject_ids
                ),
            }
        return cls(
            data=shape_data,
            shape_types=shape_types,
            features=feature_columns,
            ndim=len(axis_projection.projected_axis_components) + 2,
            result_metadata=result_metadata,
        )

    @staticmethod
    def _feature_value(value: object) -> object:
        """Keep Napari feature columns scalar while retaining metadata detail."""

        if isinstance(value, np.generic):
            return value.item()
        if value is None or isinstance(value, (str, int, float, bool)):
            return value
        return repr(value)



logger = logging.getLogger(__name__)

def _build_nd_points(
    layer_items: list[NapariStreamLayerItem],
    axis_projection: ViewerLayerAxisProjection,
    stack_components: tuple[str, ...],
):
    """
    Build nD points by prepending stack component indices to 2D point coordinates.

    Args:
        layer_items: List of items with 'data' (list of point coordinate arrays) and 'components'
        axis_projection: Projected component axes and their value domains.

    Returns:
        Tuple of (all_points_nd, all_properties)
    """
    all_points_nd = []
    all_properties = {
        "label": [], "component": [], NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE: [],
    }
    point_metadata: list[Mapping[str, NapariWireValue]] = []

    for item in layer_items:
        points_data = item.data
        prepend_dims = list(
            axis_projection.coordinate_index(
                item.address.components,
                context="Napari points item",
            )
        )

        for member_index, raw_shape in enumerate(coerce_sequence(points_data)):
            shape_dict = _coerce_shape_payload_map(raw_shape)
            shape_type, coordinates, metadata = shape_payload_parts(shape_dict)
            if shape_type != "points":
                continue
            fractional_z = ROIFractionalZ.decode(metadata)
            z_axis_index = None
            if fractional_z is not None:
                try:
                    (stack_component,) = stack_components
                    z_axis_index = axis_projection.projected_axis_components.index(
                        stack_component
                    )
                except ValueError as exc:
                    raise ValueError(
                        "Fractional-Z point ROI requires a projected stack axis."
                    ) from exc

            for coordinate_index, coord in enumerate(coordinates):
                point_dims = prepend_dims.copy()
                if z_axis_index is not None and fractional_z is not None:
                    point_dims[z_axis_index] += fractional_z.value
                nd_coord = point_dims + list(coord)
                all_points_nd.append(nd_coord)

                all_properties["label"].append(
                    metadata.get(VisualMetadataField.LABEL.value, "")
                )
                all_properties["component"].append(
                    metadata.get(VisualMetadataField.COMPONENT.value, 0)
                )
                point_metadata.append(
                    _coerce_shape_payload_map(ROIArchiveSourceMetadata.feature_metadata(metadata))
                )
                all_properties[NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE].append(
                    item.element_identity(member_index, coordinate_index)
                )

    excluded = {
        "label",
        "component",
        ROIFractionalZ.field_name(),
        NapariStreamLayerItem.ELEMENT_IDENTITY_FEATURE,
    }
    feature_fields = {
        key
        for values in point_metadata
        for key, value in values.items()
        if key not in excluded and isinstance(value, (str, int, float, bool))
    }
    for field in sorted(feature_fields):
        if all(
            field in values and isinstance(values[field], (str, int, float, bool))
            for values in point_metadata
        ):
            all_properties[field] = [values[field] for values in point_metadata]

    points_array = np.empty((0, 2 + len(axis_projection.projected_axis_components)))
    if all_points_nd:
        points_array = np.array(all_points_nd)
    return points_array, all_properties

def _build_nd_image_array(
    layer_items: list[NapariStreamLayerItem],
    axis_projection: ViewerLayerAxisProjection,
    aggregate_axis_bindings: NapariAggregateAxisBindingSet | None = None,
):
    """
    Build nD image array by stacking images along stack component dimensions.

    Args:
        layer_items: List of items with 'data' (image arrays) and 'components'
        axis_projection: Projected component axes and their value domains.

    Returns:
        np.ndarray: Stacked image array
    """
    projected_axis_components = axis_projection.projected_axis_components
    component_values = axis_projection.component_values
    if aggregate_axis_bindings is None:
        aggregate_axis_bindings = NapariAggregateAxisBindingSet()
    logger.info(
        f"🔬 NAPARI PROCESS: Building nD array with axis_components={projected_axis_components}, component_values={component_values}"
    )

    first_img = layer_items[0].data
    payload_shape = tuple(int(axis) for axis in first_img.shape)
    residual_payload_shape = tuple(
        extent
        for index, extent in enumerate(payload_shape)
        if index not in aggregate_axis_bindings.payload_axes
    )
    stack_shape = axis_projection.axis_shape() + residual_payload_shape
    stacked_array = np.zeros(stack_shape, dtype=first_img.dtype)
    occupied_indices: set[tuple[int, ...]] = set()
    logger.info(
        f"🔬 NAPARI PROCESS: Created nD array with shape {stack_shape} from {len(layer_items)} items"
    )

    for img in layer_items:
        for payload_indices in product(
            *(range(binding.extent) for binding in aggregate_axis_bindings.bindings)
        ):
            components = aggregate_axis_bindings.component_values_for_item(
                img,
                payload_indices,
            )
            indices = axis_projection.coordinate_index(
                components,
                context="Napari image item",
            )
            if indices in occupied_indices:
                raise ValueError(
                    "Duplicate Napari image item for projected coordinate "
                    f"{indices!r} on axes {projected_axis_components!r}."
                )
            occupied_indices.add(indices)
            logger.debug(
                "🔬 NAPARI PROCESS: Placing image at indices %s, components=%s",
                indices,
                components,
            )
            if payload_indices:
                stacked_array[indices] = img.data[payload_indices]
            else:
                stacked_array[indices] = img.data

    missing_indices = axis_projection.expected_indices() - occupied_indices
    if missing_indices:
        raise ValueError(
            "Napari image stack missing routed image(s) for projected coordinate(s) "
            f"{sorted(missing_indices)!r} on axes {projected_axis_components!r}."
        )
    logger.info(
        "🔬 NAPARI PROCESS: Image route coverage complete for axes=%s positions=%d gaps=%d",
        projected_axis_components,
        len(occupied_indices),
        len(missing_indices),
    )
    return stacked_array



logger = logging.getLogger(__name__)


class NapariSelectablePresentationRetention(NapariLayerDisplayHandler):
    """Independent feature-row selection capability, composing through the MRO."""

    @contextmanager
    def preserve_native_presentation(self, request: NapariLayerDisplayRequest):
        with request.pipeline.server.preserve_result_selection(
            request.presentation.route_key,
        ):
            with super().preserve_native_presentation(request):
                yield


@dataclass(frozen=True)
class NapariImageLayerDisplayHandler(NapariLayerDisplayHandler):
    """Build or update a Napari image layer from routed image payloads."""

    streaming_data_type: ClassVar[StreamingDataType] = StreamingDataType.IMAGE

    @contextmanager
    def preserve_native_presentation(self, request: NapariLayerDisplayRequest):
        route_handle = request.pipeline.server.layer_route_state.route(
            request.presentation.route_key
        )
        layer = route_handle.layer()
        control = NapariNativeImageIntensityPresentation.for_layer(layer)
        intensity = control.snapshot()
        colormap, interpolation = layer.colormap, layer.interpolation2d
        with super().preserve_native_presentation(request):
            yield
        layer = route_handle.layer()
        NapariNativeImageIntensityPresentation.for_layer(layer).apply(intensity)
        layer.colormap, layer.interpolation2d = colormap, interpolation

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
            *napari_payload_axis_labels(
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
            materialized_data = (
                dense_array_in_source_spatial_domain(
                    item.data,
                    spatial_axes_yx=spatial_axes,
                    spatial_origin_yx=source_domain.origin_yx,
                    source_spatial_shape_yx=source_domain.source_shape_yx,
                    fill_value=source_domain.fill_value,
                    value_name=source_domain.value_name,
                )
                if source_domain.has_values
                else item.data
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
    color_cycle: list[tuple[float, float, float, float]]
    member_colors: list[tuple[float, float, float, float]]
    common_layer_kwargs: dict[str, LayerKwargValue]
    next_chunk_index: int = 0
    next_member_index: int = 0
    layer: Shapes | None = None

    def advance(self) -> bool:
        if self.next_chunk_index >= len(self.chunks):
            return True

        chunk = self.chunks[self.next_chunk_index]
        next_member_index = self.next_member_index + len(chunk.data)
        member_colors = self.member_colors[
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
            self.layer = (
                Shapes(
                    chunk.data,
                    name=self.request.pipeline.layer_route_state.route(
                        self.request.presentation.route_key
                    ).title(),
                    **layer_kwargs,
                )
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
        self.layer.edge_color_cycle = self.color_cycle
        self.layer.face_color_cycle = self.color_cycle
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
class NapariShapesLayerDisplayHandler(NapariSelectablePresentationRetention):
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
        color_cycle, member_colors = shape_payload.color_projection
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
            "edge_color_cycle": color_cycle,
            "face_color_cycle": color_cycle,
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
            color_cycle=color_cycle,
            member_colors=member_colors,
            common_layer_kwargs=layer_kwargs,
        )

    def handle(self, request: NapariLayerDisplayRequest) -> None:
        """Synchronously exhaust work for direct handler callers and tests."""

        work = self.display_work(request)
        while not work.advance():
            pass


@dataclass(frozen=True)
class NapariPointsLayerDisplayHandler(NapariSelectablePresentationRetention):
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
            for shape in coerce_sequence(item.data)
            if (parts := shape_payload_parts(_coerce_shape_payload_map(shape)))[0] == "points"
            if (fractional_z := ROIFractionalZ.decode(parts[2]))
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
