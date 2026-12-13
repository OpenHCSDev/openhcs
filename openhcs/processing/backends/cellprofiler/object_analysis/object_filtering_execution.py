from __future__ import annotations

import numpy as np
from arraypipe.callable.callable_declarations import KeywordRuntimeParameter
from openhcs.interop.cellprofiler.runtime.object_input_policies import OptionalArrayRuntimeParameter
from arraypipe.callable.callable_request_decorators import processing_prepare
from arraypipe.callable.processing_contracts import FlexibleContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.measurements.object_label_measurement_values import ObjectLabelMeasurementValues
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_domain_strategies import ObjectLabelIdDomainStrategy
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationship,
)
from arraypipe.pipeline.function_contracts import (
    runtime_bound_parameters,
    special_inputs,
)
from arraypipe.source.source_spatial_domain_adapters import SourceSpatialDomainAdapter

from openhcs.interop.cellprofiler.runtime.object_input_policies import (
    MeasurementTablesRuntimeParameter,
    ObjectLabelsRuntimeParameter,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_payloads import (
    FilterObjectsRelabeledPlane,
    FilterObjectsStats,
    filtered_object_payloads,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_strategies import (
    FilterMethod,
    FilterMode,
    FilterObjectsParentChildRelationships,
    FilterObjectsSelectionRequest,
    FilterSelectionStrategy,
    ParentWithMostOverlapAssignmentStrategy,
    PerObjectAssignment,
    PerObjectAssignmentRequest,
)


class _FilterMeasurementValuesRuntimeParameter(OptionalArrayRuntimeParameter):
    """Runtime-bound selected measurement vector."""

    parameter_name = "measurement_values"


class _FilterEnclosingLabelsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound enclosing-object labels."""

    parameter_name = "enclosing_object_labels"
    annotation_type = ObjectLabelValue | None
    parameter_default = None


class _FilterParentChildRelationshipsRuntimeParameter(KeywordRuntimeParameter):
    """Runtime-bound measurement relationship rows."""

    parameter_name = "parent_child_relationships"
    annotation_type = tuple[
        ObjectRelationship | DirectedObjectRelationshipPayload,
        ...,
    ]
    parameter_default = ()


@numpy(contract=FlexibleContract)
@special_inputs(
    ObjectLabelsRuntimeParameter.require_parameter_name(),
    _FilterEnclosingLabelsRuntimeParameter.require_parameter_name(),
)
@runtime_bound_parameters(
    _FilterMeasurementValuesRuntimeParameter,
    MeasurementTablesRuntimeParameter,
    _FilterParentChildRelationshipsRuntimeParameter,
)
def filter_objects(
    image: np.ndarray,
    mode: FilterMode = FilterMode.MEASUREMENTS,
    filter_method: FilterMethod = FilterMethod.LIMITS,
    object_labels: tuple[ObjectLabelValue, ...] = (),
    measurement_values: np.ndarray | None = None,
    measurement_features: tuple[str, ...] = (),
    measurement_min_values: tuple[float | None, ...] = (),
    measurement_max_values: tuple[float | None, ...] = (),
    measurement_use_minimum: tuple[bool, ...] = (),
    measurement_use_maximum: tuple[bool, ...] = (),
    measurement_tables: tuple[MeasurementTable, ...] = (),
    enclosing_object_labels: ObjectLabelValue | None = None,
    parent_child_relationships: FilterObjectsParentChildRelationships = (),
    per_object_assignment: PerObjectAssignment = PerObjectAssignment.BOTH_PARENTS,
    min_value: float | None = None,
    max_value: float | None = None,
    use_minimum: bool = True,
    use_maximum: bool = True,
    additional_object_count: int = 0,
    emit_removed_objects: bool = False,
    slice_by_slice: bool = True,
) -> (
    tuple[
        np.ndarray,
        DataclassMeasurementColumnarRows,
        ObjectLabelValue,
        DirectedObjectRelationshipPayload,
    ]
    | tuple[
        np.ndarray,
        DataclassMeasurementColumnarRows,
        ObjectLabelValue,
        ObjectLabelValue,
        DirectedObjectRelationshipPayload,
        DirectedObjectRelationshipPayload,
    ]
    | tuple[
        np.ndarray,
        DataclassMeasurementColumnarRows,
        ObjectLabelValue | DirectedObjectRelationshipPayload,
        ...,
    ]
):
    """Filter dense object labels using CellProfiler-compatible selection policy.

    Args:
        object_labels: Ordered object-label values: the first is filtered and any
            additional sets are relabeled from regions overlapping retained
            primary objects.
        measurement_features: Ordered CellProfiler measurement feature names,
            with one limit rule per entry.
        measurement_min_values: Lower bounds aligned by index with
            ``measurement_features``; ``None`` leaves a rule unbounded below.
        measurement_max_values: Upper bounds aligned by index with
            ``measurement_features``; ``None`` leaves a rule unbounded above.
        measurement_use_minimum: Flags aligned with ``measurement_features`` that
            enable each rule's lower bound.
        measurement_use_maximum: Flags aligned with ``measurement_features`` that
            enable each rule's upper bound.
        enclosing_object_labels: Parent-object labels used by per-parent minimum
            or maximum selection modes.
        min_value: Lower limit for the single runtime measurement vector when no
            repeated ``measurement_features`` rules are declared.
        max_value: Upper limit for the single runtime measurement vector when no
            repeated ``measurement_features`` rules are declared.
        use_minimum: Apply ``min_value`` to the single-vector limit rule.
        use_maximum: Apply ``max_value`` to the single-vector limit rule.
    """
    if len(object_labels) == 0:
        raise ValueError("FilterObjects requires at least one object label input.")
    if additional_object_count != len(object_labels) - 1:
        raise ValueError(
            "FilterObjects additional_object_count must match additional object label inputs."
        )
    primary_labels = object_labels[0]
    paired_values = (
        *object_labels[1:],
        *(() if enclosing_object_labels is None else (enclosing_object_labels,)),
    )
    aligned_values, aligned_adapters = SourceSpatialDomainAdapter.aligned_values(
        (primary_labels, *paired_values)
    )
    labels = np.asarray(aligned_values[0], dtype=np.int32)
    if labels.ndim != 2:
        raise ValueError(
            "FilterObjects requires one explicitly projected 2-D object-label plane."
        )
    additional_label_planes = tuple(
        np.asarray(value, dtype=np.int32)
        for value in aligned_values[1 : len(object_labels)]
    )
    output_adapters = aligned_adapters[: len(object_labels)]
    max_label = labels.max()
    if max_label == 0:
        stats = FilterObjectsStats.from_counts(
            objects_pre_filter=0, objects_post_filter=0
        )
        relabeled_planes = tuple(
            (
                FilterObjectsRelabeledPlane.from_ordered_parent_ids(
                    label_plane, parent_ids_by_child=()
                )
                for label_plane in (labels, *additional_label_planes)
            )
        )
        if emit_removed_objects:
            relabeled_planes = (
                *relabeled_planes,
                FilterObjectsRelabeledPlane.from_ordered_parent_ids(
                    labels, parent_ids_by_child=()
                ),
            )
        output_sources = (
            *object_labels,
            *((object_labels[0],) if emit_removed_objects else ()),
        )
        output_adapters = (
            *output_adapters,
            *((output_adapters[0],) if emit_removed_objects else ()),
        )
        relabeled_objects = filtered_object_payloads(
            output_sources,
            tuple(
                adapter.extract_source_array(
                    plane.labels,
                    spatial_axes_yx=adapter.spatial_axes_yx,
                )
                for plane, adapter in zip(
                    relabeled_planes, output_adapters, strict=True
                )
            ),
        )
        return (
            image,
            DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
            *relabeled_objects,
            *(plane.relationship for plane in relabeled_planes),
        )
    object_ids = ObjectLabelIdDomainStrategy.for_value(labels).present_ids(labels)
    selection_measurement_values = (
        None
        if measurement_values is None
        else ObjectLabelMeasurementValues.from_positional_values(
            object_ids, measurement_values
        )
    )
    indexes_to_keep = FilterSelectionStrategy.for_mode_and_method(
        mode, filter_method
    ).indexes_to_keep(
        FilterObjectsSelectionRequest(
            labels=labels,
            object_ids=object_ids,
            filter_method=filter_method,
            measurement_values=selection_measurement_values,
            measurement_features=measurement_features,
            measurement_min_values=measurement_min_values,
            measurement_max_values=measurement_max_values,
            measurement_use_minimum=measurement_use_minimum,
            measurement_use_maximum=measurement_use_maximum,
            measurement_tables=measurement_tables,
            enclosing_labels=(
                None
                if enclosing_object_labels is None
                else np.asarray(aligned_values[-1], dtype=np.int32)
            ),
            parent_child_relationships=parent_child_relationships,
            per_object_assignment=per_object_assignment,
            min_value=min_value,
            max_value=max_value,
            use_minimum=use_minimum,
            use_maximum=use_maximum,
        )
    )
    primary_plane = FilterObjectsRelabeledPlane.from_ordered_parent_ids(
        labels, parent_ids_by_child=tuple(indexes_to_keep)
    )
    filtered_labels = primary_plane.labels
    retained_mask = filtered_labels > 0
    additional_relabeled_planes = tuple(
        (
            FilterObjectsRelabeledPlane.from_retained_mask(additional, retained_mask)
            for additional in additional_label_planes
        )
    )
    relabeled_planes = (primary_plane, *additional_relabeled_planes)
    if emit_removed_objects:
        retained_ids = frozenset(int(value) for value in indexes_to_keep)
        relabeled_planes = (
            *relabeled_planes,
            FilterObjectsRelabeledPlane.from_ordered_parent_ids(
                labels,
                parent_ids_by_child=tuple(
                    object_id
                    for object_id in object_ids
                    if object_id not in retained_ids
                ),
            ),
        )
    output_sources = (
        *object_labels,
        *((object_labels[0],) if emit_removed_objects else ()),
    )
    output_adapters = (
        *output_adapters,
        *((output_adapters[0],) if emit_removed_objects else ()),
    )
    relabeled_objects = filtered_object_payloads(
        output_sources,
        tuple(
            adapter.extract_source_array(
                plane.labels,
                spatial_axes_yx=adapter.spatial_axes_yx,
            )
            for plane, adapter in zip(relabeled_planes, output_adapters, strict=True)
        ),
    )
    stats = FilterObjectsStats.from_counts(
        objects_pre_filter=len(object_ids), objects_post_filter=len(indexes_to_keep)
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
        *relabeled_objects,
        *(plane.relationship for plane in relabeled_planes),
    )


@processing_prepare(filter_objects)
def _prepare_filter_objects() -> None:
    """Compile the most-overlap parent assignment before timed execution."""
    ParentWithMostOverlapAssignmentStrategy().indexes_to_keep(
        PerObjectAssignmentRequest(
            child_labels=np.array([[1, 1, 2], [0, 2, 2]], dtype=np.int32),
            enclosing_labels=np.array([[1, 1, 1], [0, 2, 2]], dtype=np.int32),
            measurement_values=np.array([0.0, 1.0, 2.0]),
            child_count=2,
            keep_max=True,
        )
    )
