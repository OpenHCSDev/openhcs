from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np
from arraypipe.callable.processing_contracts import Pure2DContract
from arraypipe.measurements.measurement_row_materialization import DataclassMeasurementColumnarRows
from arraypipe.memory.decorators import numpy
from arraypipe.object_labels.object_label_domain_strategies import ObjectLabelIdDomainStrategy
from arraypipe.object_labels.object_label_storage import object_label_dense_array
from arraypipe.object_labels.runtime_object_label_domains import DenseObjectLabelExtentDomainDeclaration
from arraypipe.object_labels.runtime_object_labels import (
    ObjectLabelValue,
    object_label_value_with_dense_labels,
)
from arraypipe.object_labels.runtime_relationships import DirectedObjectRelationshipPayload
from arraypipe.pipeline.function_contracts import special_inputs

from openhcs.processing.backends.analysis.region_properties import LabelRegionPropertiesBackendStrategy
from openhcs.processing.backends.cellprofiler.object_analysis.object_filtering_strategies import (
    BorderFilterSelectionStrategy,
    FilterObjectsMeasurementLimitWindow,
)
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import ObjectRelationshipBackendStrategy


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


def relabel_overlapping_objects(
    labels: np.ndarray, filtered_primary_labels: np.ndarray
) -> np.ndarray:
    """Relabel additional objects by overlap with retained primary objects."""
    retained_mask = filtered_primary_labels > 0
    labels = labels.astype(np.int32)
    if labels.shape != retained_mask.shape:
        raise ValueError(
            "FilterObjects additional object labels must match primary labels."
        )
    return FilterObjectsRelabeledPlane.from_retained_mask(labels, retained_mask).labels


def object_transform_relationships(
    input_label_planes: tuple[np.ndarray, ...],
    relabeled_objects: tuple[np.ndarray, ...],
) -> tuple[DirectedObjectRelationshipPayload, ...]:
    """Derive parent-child payloads between input and filtered object labels."""
    if len(input_label_planes) != len(relabeled_objects):
        raise ValueError(
            "Object transform relationship derivation requires aligned input and output label planes."
        )
    relationship_backend = ObjectRelationshipBackendStrategy.for_memory_type()
    return tuple(
        (
            relationship_backend.parent_child_payload_from_labels(
                np.asarray(input_labels), np.asarray(output_labels)
            )
            for input_labels, output_labels in zip(
                input_label_planes, relabeled_objects, strict=True
            )
        )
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
    source_labels = labels
    label_array = object_label_dense_array(source_labels, dtype=np.int32)
    max_label = label_array.max()
    if max_label == 0:
        stats = FilterObjectsStats.from_counts(
            objects_pre_filter=0, objects_post_filter=0
        )
        return (
            image,
            DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
            filtered_object_payload(source_labels, label_array),
        )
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
    label_mapping = np.zeros(max_label + 1, dtype=np.int32)
    for new_idx, old_idx in enumerate(indexes_to_keep, start=1):
        if old_idx <= max_label:
            label_mapping[old_idx] = new_idx
    stats = FilterObjectsStats.from_counts(
        objects_pre_filter=len(region_props.label),
        objects_post_filter=len(indexes_to_keep),
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
        filtered_object_payload(source_labels, label_mapping[label_array]),
    )


@numpy(contract=Pure2DContract)
@special_inputs("labels")
def filter_border_objects(
    image: np.ndarray, labels: ObjectLabelValue
) -> tuple[np.ndarray, DataclassMeasurementColumnarRows, ObjectLabelValue]:
    """Remove objects touching the image border."""
    source_labels = labels
    label_array = object_label_dense_array(source_labels, dtype=np.int32)
    max_label = label_array.max()
    if max_label == 0:
        stats = FilterObjectsStats.from_counts(
            objects_pre_filter=0, objects_post_filter=0
        )
        return (
            image,
            DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
            filtered_object_payload(source_labels, label_array),
        )
    object_ids = ObjectLabelIdDomainStrategy.for_value(label_array).present_ids(
        label_array
    )
    indexes_to_keep = BorderFilterSelectionStrategy.discard_border_objects(label_array)
    label_mapping = np.zeros(max_label + 1, dtype=np.int32)
    for new_idx, old_idx in enumerate(indexes_to_keep, start=1):
        if old_idx <= max_label:
            label_mapping[old_idx] = new_idx
    stats = FilterObjectsStats.from_counts(
        objects_pre_filter=len(object_ids), objects_post_filter=len(indexes_to_keep)
    )
    return (
        image,
        DataclassMeasurementColumnarRows((stats,), row_type=FilterObjectsStats),
        filtered_object_payload(source_labels, label_mapping[label_array]),
    )
