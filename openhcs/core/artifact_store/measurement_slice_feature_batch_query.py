"""Batched measurement label-slice feature query executor."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any

from openhcs.core.artifact_store.measurement_slice_feature_queries import MeasurementLabelSliceFeatureQuery
from openhcs.core.measurements.measurement_feature_queries import (
    IndexedObjectMeasurementLabelPlaneBinding,
    MeasurementObjectFeatureVectorBatchQuery,
)
from openhcs.core.object_labels.runtime_object_labels import ObjectLabelValue


@dataclass(frozen=True, kw_only=True)
class MeasurementLabelSliceFeatureBatchQuery(MeasurementLabelSliceFeatureQuery):
    """Query one feature for multiple object-label payloads through one table pass."""

    labels_by_object: Mapping[str, ObjectLabelValue]

    @property
    def object_names(self) -> tuple[str, ...]:
        """Return requested object names in caller order."""
        return tuple(dict.fromkeys(str(name) for name in self.labels_by_object))

    def values_by_object(self) -> Mapping[str, tuple[Any, ...]]:
        """Return label-plane-aligned vectors keyed by object name."""
        label_planes_by_object = {
            object_name: self.object_feature_query(object_name).label_planes(labels)
            for object_name, labels in self.labels_by_object.items()
        }
        object_names = self.object_names
        values_by_object: dict[str, tuple[Any, ...]] = {}
        axis_selections_by_object = {
            object_name: self.object_feature_query(object_name).select_axis(
                self.labels_by_object[object_name]
            )
            for object_name in object_names
        }
        batch_values_by_axis_by_row_axis = {
            row_axis: MeasurementObjectFeatureVectorBatchQuery(
                self.feature_name,
                tuple(
                    object_name
                    for object_name, axis_selection in axis_selections_by_object.items()
                    if axis_selection.row_axis is row_axis
                ),
                dialect=self.dialect,
            ).value_indexes_by_axis(
                {
                    object_name: self.measurement_tables
                    for object_name, axis_selection in axis_selections_by_object.items()
                    if axis_selection.row_axis is row_axis
                },
                row_axis,
            )
            for row_axis in tuple(
                dict.fromkeys(
                    axis_selection.row_axis
                    for axis_selection in axis_selections_by_object.values()
                )
            )
        }
        for object_name in object_names:
            label_planes = label_planes_by_object[object_name]
            object_query = self.object_feature_query(object_name)
            axis_selection = axis_selections_by_object[object_name]
            batch_values_by_axis = batch_values_by_axis_by_row_axis[
                axis_selection.row_axis
            ]
            if batch_values_by_axis is None:
                indexed_values_by_plane = object_query.indexed_values_for_label_planes(
                    label_planes,
                    axis_selection=axis_selection,
                )
            else:
                values_by_axis = {
                    axis_value: values_by_object[object_name]
                    for axis_value, values_by_object in batch_values_by_axis.items()
                    if object_name in values_by_object
                }
                indexed_values_by_plane = object_query.axis_values_for_label_planes(
                    values_by_axis,
                    label_planes,
                    axis_selection=axis_selection,
                )
            values_by_object[object_name] = tuple(
                IndexedObjectMeasurementLabelPlaneBinding(
                    measurement_tables=object_query.measurement_tables,
                    object_name=object_name,
                    feature_name=object_query.feature_name,
                    labels=label_plane,
                    dialect=object_query.dialect,
                    indexed_values=indexed_values,
                ).values()
                for label_plane, indexed_values in zip(
                    label_planes,
                    indexed_values_by_plane,
                    strict=True,
                )
            )
        return MappingProxyType(
            {object_name: values_by_object[object_name] for object_name in object_names}
        )

    def object_feature_query(
        self, object_name: str
    ) -> MeasurementLabelSliceFeatureQuery:
        """Return the single-object query that owns one batch member's semantics."""
        return MeasurementLabelSliceFeatureQuery(
            measurement_tables=self.measurement_tables,
            feature_name=self.feature_name,
            object_name=object_name,
            dialect=self.dialect,
            row_axis=self.row_axis,
            plane_projector=self.plane_projector,
        )
