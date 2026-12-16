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
from collections.abc import Sequence
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import DenseObjectLabelExtentDomainDeclaration
from arraypipe.object_labels.runtime_object_labels import (
    object_label_value_with_dense_labels,
)
from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_strategies import (
    discard_border_objects,
    FilterObjectsMeasurementLimitWindow,
)
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_strategies import (
    FilterMethod,
    FilterMode,
    FilterObjectsParentChildRelationships,
    FilterObjectsSelectionRequest,
    PerObjectAssignment,
    PerObjectAssignmentRequest,
)
from dataclasses import dataclass
from arraypipe.callable.processing_contracts import Pure2DContract


@dataclass(frozen=True, slots=True)
class FilterObjectsStats:
    """FilterObjects object-count output row."""

    slice_index: int
    objects_pre_filter: int
    objects_post_filter: int
    objects_removed: int

    @classmethod
    def from_counts(
        cls, *, objects_pre_filter: int, objects_post_filter: int, slice_index: int = 0
    ) -> FilterObjectsStats:
        return cls(
            slice_index=slice_index,
            objects_pre_filter=objects_pre_filter,
            objects_post_filter=objects_post_filter,
            objects_removed=objects_pre_filter - objects_post_filter,
        )

@dataclass(frozen=True, slots=True)
class FilterObjectsRelabeledPlane:
    """Relabeled object plane plus the direct input-to-output relationship."""

    labels: np.ndarray
    relationship: DirectedObjectRelationshipPayload

    @classmethod
    def from_ordered_parent_ids(
        cls, labels: np.ndarray, *, parent_ids_by_child: Sequence[int]
    ) -> FilterObjectsRelabeledPlane:
        """Relabel ``labels`` in child order and retain the exact parent mapping."""
        label_array = np.asarray(labels, dtype=np.int32)
        max_label = int(label_array.max()) if label_array.size else 0
        label_mapping = np.zeros(max_label + 1, dtype=np.int32)
        parent_ids: list[int] = []
        child_ids: list[int] = []
        for child_id, parent_id in enumerate(parent_ids_by_child, start=1):
            if 0 < parent_id <= max_label:
                label_mapping[int(parent_id)] = child_id
                parent_ids.append(int(parent_id))
                child_ids.append(child_id)
        return cls(
            labels=label_mapping[label_array],
            relationship=DirectedObjectRelationshipPayload(
                source_ids=tuple(parent_ids), target_ids=tuple(child_ids)
            ),
        )

    @classmethod
    def from_retained_mask(
        cls, labels: np.ndarray, retained_mask: np.ndarray
    ) -> FilterObjectsRelabeledPlane:
        """Relabel source IDs overlapping retained primary objects."""
        label_array = np.asarray(labels, dtype=np.int32)
        source_ids = np.unique(label_array[np.asarray(retained_mask, dtype=bool)])
        source_ids = source_ids[source_ids > 0]
        return cls.from_ordered_parent_ids(
            label_array,
            parent_ids_by_child=tuple((int(source_id) for source_id in source_ids)),
        )

def filtered_object_payloads(
    inputs: Sequence[ObjectLabelValue], outputs: Sequence[np.ndarray]
) -> tuple[ObjectLabelValue, ...]:
    """Return dense object payloads preserving the original object domain."""
    return tuple(
        (
            filtered_object_payload(input_value, output_labels)
            for input_value, output_labels in zip(inputs, outputs, strict=True)
        )
    )

def filtered_object_payload(
    input_value: ObjectLabelValue, output_labels: np.ndarray
) -> ObjectLabelValue:
    """Wrap filtered labels with the input object's dense extent domain."""
    return object_label_value_with_dense_labels(
        input_value,
        output_labels,
        domain_declaration=DenseObjectLabelExtentDomainDeclaration(),
    )

def _filter_dense_labels(
    image: np.ndarray,
    labels: ObjectLabelValue,
    select_ids,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    label_array = object_label_dense_array(labels, dtype=np.int32)
    max_label = label_array.max()
    if max_label == 0:
        stats = FilterObjectsStats.from_counts(
            objects_pre_filter=0, objects_post_filter=0
        )
        return (
            image,
            DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
            filtered_object_payload(labels, label_array),
        )
    pre_count, indexes_to_keep = select_ids(label_array)
    label_mapping = np.zeros(max_label + 1, dtype=np.int32)
    for new_idx, old_idx in enumerate(indexes_to_keep, start=1):
        if old_idx <= max_label:
            label_mapping[old_idx] = new_idx
    stats = FilterObjectsStats.from_counts(
        objects_pre_filter=pre_count, objects_post_filter=len(indexes_to_keep)
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
        filtered_object_payload(labels, label_mapping[label_array]),
    )

@numpy(contract=Pure2DContract)
@special_inputs("labels")
def filter_objects_by_size(
    image: np.ndarray,
    labels: ObjectLabelValue,
    min_area: float = 0.0,
    max_area: float = float("inf"),
    use_minimum: bool = True,
    use_maximum: bool = True,
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Filter objects based on area measurements."""

    def _select(label_array: np.ndarray):
        region_props = LabelRegionPropertiesBackendStrategy.for_memory_type().measure_2d(
            label_array
        )
        indexes_to_keep = FilterObjectsMeasurementLimitWindow.from_label_indexed_values(
            region_props.area,
            min_value=min_area,
            max_value=max_area,
            use_minimum=use_minimum,
            use_maximum=use_maximum,
        ).retained_ids
        return len(region_props.label), indexes_to_keep

    return _filter_dense_labels(image, labels, _select)

@numpy(contract=Pure2DContract)
@special_inputs("labels")
def filter_border_objects(
    image: np.ndarray, labels: ObjectLabelValue
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Remove objects touching the image border."""
    return _filter_dense_labels(
        image,
        labels,
        lambda label_array: (
            len(ObjectLabelIdDomainStrategy.for_value(label_array).present_ids()),
            discard_border_objects(label_array),
        ),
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
    indexes_to_keep = mode.indexes_to_keep(
        filter_method,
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
    PerObjectAssignment.PARENT_WITH_MOST_OVERLAP.indexes_to_keep(
        PerObjectAssignmentRequest(
            child_labels=np.array([[1, 1, 2], [0, 2, 2]], dtype=np.int32),
            enclosing_labels=np.array([[1, 1, 1], [0, 2, 2]], dtype=np.int32),
            measurement_values=np.array([0.0, 1.0, 2.0]),
            child_count=2,
            keep_max=True,
        )
    )
