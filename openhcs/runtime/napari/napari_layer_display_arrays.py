from __future__ import annotations

import logging
from collections.abc import Mapping
from itertools import product

import numpy as np
from arraypipe.runtime.viewer.viewer_layer_projection import ViewerLayerAxisProjection

from arraypipe.payload.roi_point_metadata import ROIFractionalZ
from arraypipe.payload.roi_source_metadata import ROIArchiveSourceMetadata
from openhcs.runtime.napari.napari_aggregate_axis_bindings import NapariAggregateAxisBindingSet
from openhcs.runtime.napari.napari_shape_layer_payload import VisualMetadataField
from openhcs.runtime.napari.napari_shape_payloads import ShapePayload
from openhcs.runtime.napari.napari_streaming_handlers import NapariStreamLayerItem
from openhcs.runtime.napari.napari_viewer_models import NapariWireValue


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

        for member_index, shape_dict in enumerate(points_data):
            shape_payload = ShapePayload(shape_dict)
            if shape_payload.shape_type != "points":
                continue

            coordinates = shape_payload.coordinates
            metadata = shape_payload.metadata
            fractional_z = ROIFractionalZ.decode(metadata.metadata)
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
                    metadata.value(VisualMetadataField.LABEL, "")
                )
                all_properties["component"].append(
                    metadata.value(VisualMetadataField.COMPONENT, 0)
                )
                point_metadata.append(
                    ROIArchiveSourceMetadata.feature_metadata(metadata.metadata)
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
        item_bindings = aggregate_axis_bindings.for_item(img)
        for payload_indices in product(
            *(range(binding.extent) for binding in aggregate_axis_bindings.bindings)
        ):
            components = item_bindings.component_values(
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
