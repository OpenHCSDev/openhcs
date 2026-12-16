from __future__ import annotations

import logging
import time

import numpy as np
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.callable.runtime_batch_contracts import SliceIndexRuntimeParameter
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory import numpy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from openhcs.processing.backends.cellprofiler.shared._preparation import (
    warmup_image_and_labels,
    warmup_label_payload,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.payload.aligned_image_stacks import AlignedImageStack
from arraypipe.payload.runtime_profile import RuntimeProfiler
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)

from openhcs.interop.cellprofiler.object_label_variants import SmallRemovedLabels
from openhcs.processing.backends.cellprofiler.morphology_family.morphology_types import MorphologyBackendStrategy
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy
from openhcs.processing.backends.cellprofiler.segmentation.neighbor_measurements import (
    DistanceMethod,
    NeighborDistancePlanner,
    NeighborMeasurements,
    NeighborRetainedImageRequest,
)
from openhcs.processing.backends.cellprofiler.segmentation.neighbors_backend import (
    neighbor_topology_backend,
    variant_numbers_for_final_labels,
)
from openhcs.processing.backends.cellprofiler.segmentation.outlines_strategies import ObjectOutlineBackendStrategy
from openhcs.processing.backends.cellprofiler.shared._backend import (
    DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    BackendProviderInput,
)

logger = logging.getLogger(__name__)


runtime_profiler = RuntimeProfiler(logger)


def _profile_elapsed(label: str, start: float, **fields: object) -> float:
    now = time.perf_counter()
    runtime_profiler.log(label, now - start, **fields)
    return now


class _NeighborsAreSameObjectsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound topology derived from the object input contract."""

    parameter_name = "neighbors_are_same_objects"
    annotation_type = bool
    parameter_default = True


def require_matching_shape(
    labels: np.ndarray, variant: np.ndarray, variant_name: str
) -> None:
    """Validate that one neighbor label variant shares the final label shape."""
    if labels.shape != variant.shape:
        raise ValueError(
            f"{variant_name} shape {variant.shape!r} does not match final labels shape={labels.shape!r}."
        )


@numpy(contract=Pure2DContract)
@special_inputs("labels", "neighbor_labels")
@runtime_bound_parameters(
    _NeighborsAreSameObjectsRuntimeParameter,
    SliceIndexRuntimeParameter,
)
def measure_object_neighbors(
    image: np.ndarray,
    labels: ObjectLabelValue,
    neighbor_labels: ObjectLabelValue | None = None,
    neighbors_are_same_objects: bool = True,
    *,
    distance_method: DistanceMethod,
    neighbor_distance: int,
    consider_discarded_objects: bool = True,
    retain_neighbor_count_image: bool = False,
    neighbor_count_colormap: str = "Default",
    retain_percent_touching_image: bool = False,
    percent_touching_colormap: str = "Default",
    neighbor_topology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    outline_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    morphology_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    relationship_backend_provider: BackendProviderInput = DEFAULT_CELLPROFILER_BACKEND_SELECTION,
    slice_index: int | None = None,
) -> tuple[
    np.ndarray | AlignedImageStack,
    DirectedObjectRelationshipPayload,
    DataclassMeasurementColumnarRows,
]:
    """Measure neighbor relationships between objects.

    Args:
        labels: Primary object-label plane whose objects receive neighbor
            measurements.
        neighbor_labels: Optional second object-label plane used as the neighbor
            population; leave unset when objects should be compared with their
            own set.
        neighbor_count_colormap: Colormap for the retained neighbor-count image;
            used only when ``retain_neighbor_count_image`` is enabled.
        percent_touching_colormap: Colormap for the retained percent-touching
            image; used only when ``retain_percent_touching_image`` is enabled.
    """

    profile_start = time.perf_counter()
    profile_mark = profile_start
    distance_planner = NeighborDistancePlanner.for_method(distance_method)
    slice_index = 0 if slice_index is None else int(slice_index)
    relationship = DirectedObjectRelationshipPayload(
        source_ids=(),
        target_ids=(),
        slice_count=slice_index + 1,
    )
    image_array = np.asarray(image)
    final_labels = object_label_dense_array(labels, dtype=np.int32)
    if final_labels.ndim != 2 or image_array.ndim != 2:
        raise ValueError(
            "MeasureObjectNeighbors requires image and object labels already "
            f"projected to one 2-D plane, got image {image_array.shape!r} and "
            f"labels {final_labels.shape!r}."
        )
    if final_labels.shape != image_array.shape:
        raise ValueError(
            "MeasureObjectNeighbors image and projected labels must share a "
            f"shape; got image {image_array.shape!r} and labels "
            f"{final_labels.shape!r}."
        )
    retained_image_request = NeighborRetainedImageRequest(
        labels=final_labels,
        retain_neighbor_count_image=retain_neighbor_count_image,
        neighbor_count_colormap=neighbor_count_colormap,
        retain_percent_touching_image=retain_percent_touching_image,
        percent_touching_colormap=percent_touching_colormap,
    )
    neighbor_final_labels = (
        final_labels
        if neighbor_labels is None
        else object_label_dense_array(neighbor_labels, dtype=np.int32)
    )
    measured_variant_labels = object_label_dense_array(
        (
            labels.variant_labels(SmallRemovedLabels)
            if labels.variant_labels(SmallRemovedLabels) is not None
            else labels
        ),
        dtype=np.int32,
    )
    neighbor_payload = labels if neighbor_labels is None else neighbor_labels
    neighbor_variant_labels = object_label_dense_array(
        (
            neighbor_payload.variant_labels(SmallRemovedLabels)
            if neighbor_payload.variant_labels(SmallRemovedLabels) is not None
            else neighbor_payload
        ),
        dtype=np.int32,
    )
    require_matching_shape(
        final_labels, measured_variant_labels, "small_removed_labels"
    )
    require_matching_shape(
        neighbor_final_labels, neighbor_variant_labels, "small_removed_neighbor_labels"
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.normalize_inputs",
        profile_mark,
        shape=final_labels.shape,
    )
    final_object_count = int(final_labels.max()) if final_labels.size else 0
    if final_object_count == 0:
        empty_metric_image = retained_image_request.empty_metric_image()
        return retained_image_request.output(
            image,
            relationship,
            [],
            neighbor_count_image=empty_metric_image,
            percent_touching_image=empty_metric_image,
        )
    measured_topology_labels = measured_variant_labels
    neighbor_topology_labels = neighbor_variant_labels
    if not consider_discarded_objects:
        neighbor_topology_labels = neighbor_variant_labels.copy()
        neighbor_topology_labels[neighbor_final_labels <= 0] = 0
    neighbor_backend = neighbor_topology_backend(
        backend_provider=neighbor_topology_backend_provider
    )
    object_numbers = variant_numbers_for_final_labels(
        final_labels, measured_variant_labels, neighbor_backend=neighbor_backend
    )
    neighbor_numbers = (
        object_numbers
        if neighbors_are_same_objects
        else variant_numbers_for_final_labels(
            neighbor_final_labels,
            neighbor_topology_labels,
            neighbor_backend=neighbor_backend,
        )
    )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.variant_mapping",
        profile_mark,
        final_object_count=final_object_count,
        neighbors_are_same_objects=neighbors_are_same_objects,
    )
    final_has_pixels = (
        np.bincount(final_labels.ravel(), minlength=final_object_count + 1)[1:] > 0
    )
    neighbor_final_count = (
        final_object_count
        if neighbors_are_same_objects
        else int(neighbor_final_labels.max()) if neighbor_final_labels.size else 0
    )
    neighbor_has_pixels = (
        final_has_pixels
        if neighbors_are_same_objects
        else np.bincount(
            neighbor_final_labels.ravel(), minlength=neighbor_final_count + 1
        )[1:]
        > 0
    )
    variant_object_count = (
        int(measured_topology_labels.max()) if measured_topology_labels.size else 0
    )
    variant_neighbor_count = (
        int(neighbor_topology_labels.max()) if neighbor_topology_labels.size else 0
    )
    if variant_object_count == 0 or variant_neighbor_count == 0:
        measurements = [
            NeighborMeasurements.empty(
                slice_index=slice_index,
                object_id=i + 1,
                scale=distance_planner.measurement_scale(neighbor_distance),
            )
            for i in range(final_object_count)
        ]
        empty_metric_image = retained_image_request.empty_metric_image()
        return retained_image_request.output(
            image,
            relationship,
            measurements,
            neighbor_count_image=empty_metric_image,
            percent_touching_image=empty_metric_image,
        )
    neighbor_count = np.zeros(variant_object_count)
    first_x_vector = np.zeros(variant_object_count)
    second_x_vector = np.zeros(variant_object_count)
    first_y_vector = np.zeros(variant_object_count)
    second_y_vector = np.zeros(variant_object_count)
    angle = np.zeros(variant_object_count)
    percent_touching = np.zeros(variant_object_count)
    final_first_object_number = np.zeros(final_object_count, dtype=int)
    final_second_object_number = np.zeros(final_object_count, dtype=int)
    distance_plan = distance_planner.plan(measured_topology_labels, neighbor_distance)
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.distance_plan",
        profile_mark,
        method=distance_method.value,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    working_labels = distance_plan.working_labels
    distance = distance_plan.distance
    measurement_scale = distance_plan.measurement_scale
    neighbor_working_labels = (
        working_labels
        if neighbors_are_same_objects and distance_method is DistanceMethod.EXPAND
        else neighbor_topology_labels
    )
    if variant_neighbor_count > (1 if neighbors_are_same_objects else 0):
        relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type(
            backend_provider=relationship_backend_provider
        )
        ocenters = relationship_backend.label_centers(measured_variant_labels)
        ncenters = (
            ocenters
            if neighbors_are_same_objects
            else relationship_backend.label_centers(neighbor_variant_labels)
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.centers",
            profile_mark,
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        perimeter_outlines = ObjectOutlineBackendStrategy.for_memory_type(
            backend_provider=outline_backend_provider
        ).outline(working_labels)
        perimeters = neighbor_backend.perimeter_counts(
            perimeter_outlines, variant_object_count=variant_object_count
        )
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.outline_perimeters",
            profile_mark,
            shape=working_labels.shape,
        )
        if variant_neighbor_count >= (2 if neighbors_are_same_objects else 1):
            closest = neighbor_backend.closest_neighbors(
                ocenters,
                ncenters,
                object_numbers,
                neighbor_numbers,
                final_has_pixels,
                neighbor_has_pixels,
                neighbors_are_same_objects=neighbors_are_same_objects,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
                final_object_count=final_object_count,
            )
            first_x_vector = closest.first_x_vector
            first_y_vector = closest.first_y_vector
            second_x_vector = closest.second_x_vector
            second_y_vector = closest.second_y_vector
            angle = closest.angle_between_neighbors
            final_first_object_number = closest.final_first_object_number
            final_second_object_number = closest.final_second_object_number
            profile_mark = _profile_elapsed(
                "measure_object_neighbors.closest",
                profile_mark,
                variant_object_count=variant_object_count,
                variant_neighbor_count=variant_neighbor_count,
            )
        morphology_backend = MorphologyBackendStrategy.for_memory_type(
            backend_provider=morphology_backend_provider
        )
        topology = neighbor_backend.measure_topology(
            working_labels,
            neighbor_working_labels,
            perimeter_outlines,
            object_numbers,
            distance=distance,
            neighbors_are_same_objects=neighbors_are_same_objects,
            footprint=morphology_backend.disk_footprint(distance),
            touching_footprint=morphology_backend.disk_footprint(distance + 0.5),
            variant_object_count=variant_object_count,
            variant_neighbor_count=variant_neighbor_count,
        )
        neighbor_count = topology.neighbor_count
        relationship = topology.relationship_payload(
            object_numbers,
            neighbor_numbers,
            slice_index=slice_index,
        )
        percent_touching = topology.touching_pixel_count * 100 / perimeters
        profile_mark = _profile_elapsed(
            "measure_object_neighbors.topology", profile_mark, distance=distance
        )
    neighbor_count_image = np.zeros(final_labels.shape, dtype=float)
    percent_touching_image = np.zeros(final_labels.shape, dtype=float)
    object_mask = final_labels > 0
    if np.any(object_mask):
        final_indexes = final_labels[object_mask] - 1
        variant_numbers = object_numbers[final_indexes]
        valid_variant_mask = variant_numbers > 0
        neighbor_count_values = np.zeros(final_indexes.shape, dtype=float)
        percent_touching_values = np.zeros(final_indexes.shape, dtype=float)
        variant_indexes = variant_numbers[valid_variant_mask] - 1
        neighbor_count_values[valid_variant_mask] = neighbor_count[variant_indexes]
        percent_touching_values[valid_variant_mask] = percent_touching[variant_indexes]
        neighbor_count_image[object_mask] = neighbor_count_values
        percent_touching_image[object_mask] = percent_touching_values
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.metric_images",
        profile_mark,
        final_object_count=final_object_count,
    )
    measurements = []
    for i in range(final_object_count):
        object_number = object_numbers[i]
        object_index = object_number - 1
        if object_number <= 0:
            measurements.append(
                NeighborMeasurements.empty(
                    slice_index=slice_index,
                    object_id=i + 1,
                    scale=measurement_scale,
                )
            )
            continue
        first_dist = np.sqrt(
            first_x_vector[object_index] ** 2 + first_y_vector[object_index] ** 2
        )
        second_dist = np.sqrt(
            second_x_vector[object_index] ** 2 + second_y_vector[object_index] ** 2
        )
        measurements.append(
            NeighborMeasurements(
                slice_index=slice_index,
                object_id=i + 1,
                scale=measurement_scale,
                number_of_neighbors=int(neighbor_count[object_index]),
                percent_touching=float(percent_touching[object_index]),
                first_closest_object_number=int(final_first_object_number[i]),
                first_closest_distance=float(first_dist),
                second_closest_object_number=int(final_second_object_number[i]),
                second_closest_distance=float(second_dist),
                angle_between_neighbors=float(angle[object_index]),
            )
        )
    profile_mark = _profile_elapsed(
        "measure_object_neighbors.rows", profile_mark, row_count=len(measurements)
    )
    del profile_mark
    runtime_profiler.log(
        "measure_object_neighbors.total",
        time.perf_counter() - profile_start,
        final_object_count=final_object_count,
        variant_object_count=variant_object_count,
        variant_neighbor_count=variant_neighbor_count,
    )
    return retained_image_request.output(
        image,
        relationship,
        measurements,
        neighbor_count_image=neighbor_count_image,
        percent_touching_image=percent_touching_image,
    )


def _prepare_measure_object_neighbors() -> None:
    """Compile neighbor topology kernels before benchmark execution."""
    image, labels = warmup_image_and_labels(
        (16, 16),
        ((slice(4, 8), slice(4, 8)), (slice(4, 8), slice(10, 14))),
        zero_image=True,
    )
    measure_object_neighbors.__wrapped__(
        image,
        warmup_label_payload(labels),
        distance_method=DistanceMethod.WITHIN,
        neighbor_distance=3,
    )


measure_object_neighbors.__arraypipe_prepare__ = _prepare_measure_object_neighbors
