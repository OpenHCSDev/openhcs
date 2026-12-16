from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

import numpy as np
from arraypipe.measurements.measurement_feature_queries import measurement_values_for_feature
from arraypipe.measurements.object_label_measurement_values import ObjectLabelMeasurementValues
from arraypipe.measurements.runtime_measurements import MeasurementTable
from arraypipe.object_labels.runtime_relationships import (
    DirectedObjectRelationshipPayload,
    ObjectRelationship,
)
from arraypipe.util.numba_runtime import njit

from openhcs.interop.cellprofiler.measurement_dialect import CELLPROFILER_MEASUREMENT_DIALECT
from openhcs.interop.cellprofiler.measurement_lookup import (
    CellProfilerMeasurementFeature,
    child_count_feature_child_name,
)
import scipy.ndimage
from scipy import ndimage as ndi


@dataclass(frozen=True, kw_only=True)
class MeasurementLimitBoundsFields:
    """Shared minimum/maximum filter threshold flags and bounds."""

    use_minimum: bool
    min_value: float | None
    use_maximum: bool
    max_value: float | None


class FilterMethod(Enum):
    """CellProfiler FilterObjects measurement selection modes."""

    MINIMAL = "minimal"
    MAXIMAL = "maximal"
    MINIMAL_PER_OBJECT = "minimal_per_object"
    MAXIMAL_PER_OBJECT = "maximal_per_object"
    LIMITS = "limits"

    @property
    def requires_enclosing_object(self) -> bool:
        """Return whether this method selects one child per enclosing object."""

        return self in {self.MINIMAL_PER_OBJECT, self.MAXIMAL_PER_OBJECT}

    def indexes_to_keep(self, request: FilterObjectsSelectionRequest) -> list[int]:
        """Return one-indexed primary object labels retained by this measurement method."""
        if self is FilterMethod.LIMITS:
            if request.measurement_features:
                return request.matching_measurement_rule_ids()
            values = request.measurement_values
            if values is None:
                values = request.first_measurement_values()
            return FilterObjectsMeasurementLimitWindow(
                values=values,
                min_value=request.min_value,
                max_value=request.max_value,
                use_minimum=request.use_minimum,
                use_maximum=request.use_maximum,
            ).retained_ids
        if self in (FilterMethod.MINIMAL, FilterMethod.MAXIMAL):
            values = request.measurement_values
            if values is None:
                values = request.first_measurement_values()
            return keep_one_object(values, keep_max=self is FilterMethod.MAXIMAL)
        if self in (FilterMethod.MINIMAL_PER_OBJECT, FilterMethod.MAXIMAL_PER_OBJECT):
            values = request.first_measurement_values().dense_label_indexed(
                max_label=int(request.labels.max()) if request.labels.size else 0
            )
            return request.per_object_assignment.indexes_to_keep(
                PerObjectAssignmentRequest(
                    child_labels=request.labels,
                    enclosing_labels=require_enclosing_labels(request),
                    measurement_values=values,
                    child_count=request.num_objects_pre,
                    keep_max=self is FilterMethod.MAXIMAL_PER_OBJECT,
                )
            )
        raise ValueError(f"Unsupported FilterObjects method {self.value!r}.")


class FilterMode(Enum):
    """CellProfiler FilterObjects top-level filter modes."""

    MEASUREMENTS = "measurements"
    BORDER = "border"

    def indexes_to_keep(
        self,
        method: FilterMethod,
        request: FilterObjectsSelectionRequest,
    ) -> list[int]:
        """Return one-indexed primary object labels to retain."""
        if self is FilterMode.BORDER:
            return discard_border_objects(request.labels)
        if self is FilterMode.MEASUREMENTS:
            return method.indexes_to_keep(request)
        raise ValueError(f"Unsupported FilterObjects mode {self.value!r}.")


class PerObjectAssignment(Enum):
    """How per-object FilterObjects assigns child objects to parents."""

    BOTH_PARENTS = "both_parents"
    PARENT_WITH_MOST_OVERLAP = "parent_with_most_overlap"

    def indexes_to_keep(self, request: PerObjectAssignmentRequest) -> list[int]:
        """Return child IDs selected by this exact assignment policy."""
        if self is PerObjectAssignment.BOTH_PARENTS:
            return best_child_indexes_both_parents(
                request.child_labels,
                request.enclosing_labels,
                request.measurement_values,
                request.keep_max,
            )
        if self is PerObjectAssignment.PARENT_WITH_MOST_OVERLAP:
            return best_child_indexes_parent_with_most_overlap(
                request.child_labels,
                request.enclosing_labels,
                request.measurement_values,
                request.keep_max,
            )
        raise ValueError(f"Unsupported FilterObjects per-object assignment {self.value!r}.")


FilterObjectsParentChildRelationship = (
    ObjectRelationship | DirectedObjectRelationshipPayload
)


FilterObjectsParentChildRelationships = tuple[FilterObjectsParentChildRelationship, ...]


def filter_objects_relationship_endpoint_ids(values: object) -> tuple[int, ...]:
    """Return flattened integer IDs from one relationship endpoint."""
    return tuple(int(value) for value in np.asarray(values).reshape(-1))


@dataclass(frozen=True, slots=True)
class FilterObjectsMeasurementLimitWindow(MeasurementLimitBoundsFields):
    """Object-id retention policy for FilterObjects measurement bounds."""

    values: ObjectLabelMeasurementValues

    @classmethod
    def from_label_indexed_values(
        cls,
        values: np.ndarray,
        *,
        min_value: float | None,
        max_value: float | None,
        use_minimum: bool,
        use_maximum: bool,
    ) -> FilterObjectsMeasurementLimitWindow:
        object_ids = tuple(range(1, len(values) + 1))
        return cls(
            ObjectLabelMeasurementValues.from_label_indexed_values(object_ids, values),
            min_value=min_value,
            max_value=max_value,
            use_minimum=use_minimum,
            use_maximum=use_maximum,
        )

    @property
    def retained_ids(self) -> list[int]:
        lower = (
            self.min_value
            if self.use_minimum and self.min_value is not None
            else -np.inf
        )
        upper = (
            self.max_value
            if self.use_maximum and self.max_value is not None
            else np.inf
        )
        return list(
            self.values.ids_within_limits(
                min_value=lower,
                max_value=upper,
            )
        )


@dataclass(frozen=True, slots=True, kw_only=True)
class FilterObjectsSelectionRequest(MeasurementLimitBoundsFields):
    """Inputs needed to choose retained primary object labels."""

    labels: np.ndarray
    object_ids: tuple[int, ...]
    filter_method: FilterMethod
    measurement_values: ObjectLabelMeasurementValues | None
    measurement_features: tuple[str, ...]
    measurement_min_values: tuple[float | None, ...]
    measurement_max_values: tuple[float | None, ...]
    measurement_use_minimum: tuple[bool, ...]
    measurement_use_maximum: tuple[bool, ...]
    measurement_tables: tuple[MeasurementTable, ...]
    enclosing_labels: np.ndarray | None
    parent_child_relationships: FilterObjectsParentChildRelationships
    per_object_assignment: PerObjectAssignment

    @property
    def num_objects_pre(self) -> int:
        return len(self.object_ids)

    def measurement_values_for_feature(
        self, feature_name: str
    ) -> ObjectLabelMeasurementValues:
        """Resolve one rule from its exact declared runtime source."""
        if self.measurement_values is not None and self.measurement_features == (
            feature_name,
        ):
            return self.measurement_values

        if child_count_feature_child_name(feature_name) is not None:
            return self.child_count_measurement_values(
                CellProfilerMeasurementFeature.parse(feature_name)
            )
        if not self.measurement_tables:
            raise ValueError(
                "FilterObjects measurement feature "
                f"{feature_name!r} has no declared measurement-table input."
            )
        values = measurement_values_for_feature(
            self.measurement_tables,
            feature_name,
            object_count=self.num_objects_pre,
            object_ids=self.object_ids,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )
        return ObjectLabelMeasurementValues(self.object_ids, values)

    def child_count_measurement_values(
        self,
        feature: CellProfilerMeasurementFeature,
    ) -> ObjectLabelMeasurementValues:
        """Resolve a child-count rule from its exact named relationship."""

        child_name = feature.object_name
        if child_name is None:
            raise ValueError(
                f"FilterObjects child-count feature {feature.name!r} has no child identity."
            )
        matches = tuple(
            relationship
            for relationship in self.parent_child_relationships
            if isinstance(relationship, ObjectRelationship)
            and relationship.declaration.target.name == child_name
        )
        if len(matches) != 1:
            raise ValueError(
                f"FilterObjects child-count feature {feature.name!r} requires exactly "
                f"one relationship targeting {child_name!r}, got {len(matches)}."
            )
        counts_by_parent_id: dict[int, float] = {
            object_id: 0.0 for object_id in self.object_ids
        }
        for parent_id in filter_objects_relationship_endpoint_ids(
            matches[0].payload.source_ids
        ):
            if parent_id in counts_by_parent_id:
                counts_by_parent_id[parent_id] += 1.0
        return ObjectLabelMeasurementValues.from_value_mapping(
            self.object_ids,
            counts_by_parent_id,
        )

    def first_measurement_values(self) -> ObjectLabelMeasurementValues:
        if self.measurement_values is not None:
            return self.measurement_values
        if self.measurement_features:
            return self.measurement_values_for_feature(self.measurement_features[0])
        raise ValueError(
            "FilterObjects measurement selection requires a declared measurement "
            "feature or runtime-bound measurement values."
        )

    def matching_measurement_rule_ids(self) -> list[int]:
        self.validate_measurement_rule_lengths()
        retained_ids = set(self.object_ids)
        for index, feature_name in enumerate(self.measurement_features):
            keep_ids = FilterObjectsMeasurementLimitWindow(
                values=self.measurement_values_for_feature(feature_name),
                min_value=self.measurement_min_values[index],
                max_value=self.measurement_max_values[index],
                use_minimum=self.measurement_use_minimum[index],
                use_maximum=self.measurement_use_maximum[index],
            )
            retained_ids.intersection_update(keep_ids.retained_ids)
        return sorted(retained_ids)

    def validate_measurement_rule_lengths(self) -> None:
        expected = len(self.measurement_features)
        lengths = {
            len(self.measurement_min_values),
            len(self.measurement_max_values),
            len(self.measurement_use_minimum),
            len(self.measurement_use_maximum),
        }
        if lengths == {expected}:
            return
        raise ValueError("FilterObjects measurement rule kwargs must align by row.")

    def for_request_require_enclosing_labels(self) -> np.ndarray:
        """Handle request presence for require_enclosing_labels."""
        if self.enclosing_labels is not None:
            return self.enclosing_labels
        raise ValueError('FilterObjects per-object filtering requires enclosing object labels.')


def discard_border_objects(labels: np.ndarray) -> list[int]:
    """Return sorted positive labels not touching the image border."""
    interior_pixels = ndi.binary_erosion(np.ones_like(labels, dtype=bool))
    border_labels = set(labels[~interior_pixels])
    keep_labels = list(set(labels.ravel()).difference(border_labels))
    if 0 in keep_labels:
        keep_labels.remove(0)
    keep_labels.sort()
    return keep_labels


@dataclass(frozen=True, slots=True)
class PerObjectAssignmentRequest:
    """Inputs for assigning candidate child objects to enclosing parents."""

    child_labels: np.ndarray
    enclosing_labels: np.ndarray
    measurement_values: np.ndarray
    child_count: int
    keep_max: bool

    def __post_init__(self) -> None:
        if self.child_labels.shape != self.enclosing_labels.shape:
            raise ValueError(
                f"FilterObjects per-object child and enclosing labels must have matching shape, got {self.child_labels.shape} and {self.enclosing_labels.shape}."
            )


def keep_one_object(
    values: ObjectLabelMeasurementValues, keep_max: bool = True
) -> list[int]:
    """Keep only the object with the maximum or minimum finite measurement."""
    selected_id = values.extremum_id(keep_max=keep_max)
    return [] if selected_id is None else [selected_id]


def require_enclosing_labels(request: FilterObjectsSelectionRequest) -> np.ndarray:
    return request.for_request_require_enclosing_labels()


def best_child_indexes_both_parents(
    child_labels: np.ndarray,
    enclosing_labels: np.ndarray,
    measurement_values: np.ndarray,
    keep_max: bool,
) -> list[int]:

    values = np.asarray(measurement_values, dtype=np.float64)
    if values.size == 0:
        return []
    child_array = np.asarray(child_labels, dtype=np.int32)
    parent_array = np.asarray(enclosing_labels, dtype=np.int32)
    max_parent = int(parent_array.max()) if parent_array.size else 0
    if max_parent <= 0:
        return []
    pixel_values = np.empty(values.size + 1, dtype=np.float64)
    pixel_values[1:] = values
    pixel_values[0] = -np.inf if keep_max else np.inf
    source_values = pixel_values[child_array]
    parent_range = np.arange(1, max_parent + 1)
    position_fn = (
        scipy.ndimage.maximum_position if keep_max else scipy.ndimage.minimum_position
    )
    positions = position_fn(source_values, parent_array, parent_range)
    positions = np.asarray(
        (positions,) if isinstance(positions, tuple) else positions, dtype=np.uint32
    )
    if positions.size == 0:
        return []
    indexes = tuple(map(tuple, positions.transpose()))
    selected = sorted(set((int(label) for label in child_array[indexes])))
    if selected and selected[0] == 0:
        selected = selected[1:]
    return selected


def best_child_indexes_parent_with_most_overlap(
    child_labels: np.ndarray,
    enclosing_labels: np.ndarray,
    measurement_values: np.ndarray,
    keep_max: bool,
) -> list[int]:
    max_child = int(np.max(child_labels))
    if max_child <= 0:
        return []
    child_ids, parent_ids, overlap_counts = unique_overlap_counts(
        child_labels, enclosing_labels
    )
    if child_ids.size == 0:
        return []
    return selected_labels_to_list(
        _best_child_selected_mask_parent_with_most_overlap_numba(
            np.ascontiguousarray(child_ids, dtype=np.int32),
            np.ascontiguousarray(parent_ids, dtype=np.int32),
            np.ascontiguousarray(overlap_counts, dtype=np.int64),
            np.ascontiguousarray(measurement_values, dtype=np.float64),
            max_child,
            bool(keep_max),
        )
    )


def unique_overlap_counts(
    child_labels: np.ndarray, enclosing_labels: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    child_array = np.asarray(child_labels, dtype=np.int64)
    parent_array = np.asarray(enclosing_labels, dtype=np.int64)
    max_parent = int(parent_array.max())
    overlap_mask = (child_array > 0) & (parent_array > 0)
    if not np.any(overlap_mask):
        empty = np.array([], dtype=np.int64)
        return (empty, empty, empty)
    encoded_pairs = (
        child_array[overlap_mask] * (max_parent + 1) + parent_array[overlap_mask]
    )
    unique_pairs, overlap_counts = np.unique(encoded_pairs, return_counts=True)
    return (
        unique_pairs // (max_parent + 1),
        unique_pairs % (max_parent + 1),
        overlap_counts,
    )


@njit(cache=True)
def _best_child_selected_mask_parent_with_most_overlap_numba(
    child_ids: np.ndarray,
    parent_ids: np.ndarray,
    overlap_counts: np.ndarray,
    measurement_values: np.ndarray,
    max_child: int,
    keep_max: bool,
) -> np.ndarray:
    selected = np.zeros(max_child + 1, dtype=np.bool_)
    if child_ids.size == 0:
        return selected
    max_parent = int(np.max(parent_ids))
    best_parent_by_child = np.zeros(max_child + 1, dtype=np.int32)
    best_overlap_by_child = np.zeros(max_child + 1, dtype=np.int64)
    for index in range(child_ids.size):
        child_id = int(child_ids[index])
        parent_id = int(parent_ids[index])
        overlap_count = int(overlap_counts[index])
        best_parent = int(best_parent_by_child[child_id])
        best_overlap = int(best_overlap_by_child[child_id])
        if (
            best_parent == 0
            or overlap_count > best_overlap
            or (overlap_count == best_overlap and parent_id < best_parent)
        ):
            best_parent_by_child[child_id] = parent_id
            best_overlap_by_child[child_id] = overlap_count
    best_child_by_parent = np.zeros(max_parent + 1, dtype=np.int32)
    best_value_by_parent = np.empty(max_parent + 1, dtype=np.float64)
    for child_id in range(1, max_child + 1):
        parent_id = int(best_parent_by_child[child_id])
        if parent_id <= 0:
            continue
        value_index = child_id - 1
        if value_index < 0 or value_index >= measurement_values.size:
            continue
        value = float(measurement_values[value_index])
        if not np.isfinite(value):
            continue
        best_child = int(best_child_by_parent[parent_id])
        if best_child == 0:
            best_child_by_parent[parent_id] = child_id
            best_value_by_parent[parent_id] = value
        else:
            best_value = float(best_value_by_parent[parent_id])
            if keep_max:
                if value > best_value or (
                    value == best_value and child_id < best_child
                ):
                    best_child_by_parent[parent_id] = child_id
                    best_value_by_parent[parent_id] = value
            elif value < best_value or (value == best_value and child_id < best_child):
                best_child_by_parent[parent_id] = child_id
                best_value_by_parent[parent_id] = value
    for parent_id in range(1, max_parent + 1):
        child_id = int(best_child_by_parent[parent_id])
        if child_id > 0:
            selected[child_id] = True
    return selected


def selected_labels_to_list(selected: np.ndarray) -> list[int]:
    return np.flatnonzero(np.asarray(selected, dtype=bool)).astype(int).tolist()
