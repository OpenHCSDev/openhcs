"""Distance and per-parent mean row projection mixin for RelateObjects."""

from __future__ import annotations

from abc import abstractmethod
from typing import cast

import numpy as np
from arraypipe.artifacts.specs import ArtifactSpec
from arraypipe.measurements.concatenated_columnar_rows import ConcatenatedColumnarRows
from arraypipe.measurements.measurement_feature_queries import (
    ColumnarMeasurementTableSchema,
    MeasurementAxisValueProjection,
    MeasurementFeatureQuery,
    MeasurementFeatureValueIndex,
)
from arraypipe.measurements.measurement_row_values import measurement_object_label
from arraypipe.measurements.measurement_sparse_columnar_rows import (
    MeasurementSparseColumnarRows,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementRowValueField,
    MeasurementTable,
    measurement_axis_integer_domain,
    measurement_axis_integer_value,
)
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.object_labels.runtime_relationships import ObjectRelationship
from arraypipe.payload.field_spec import FieldSpec
from arraypipe.payload.runtime_tabular_values import (
    ColumnarRows,
    measurement_row_mapping,
)
from arraypipe.source.source_plane_alignment import (
    SourcePlaneIdentitySequenceAlignment,
)
from arraypipe.source.source_spatial_domain_adapters import (
    SourceSpatialDomainAdapter,
)
from arraypipe.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.database_column_mapping import (
    CellProfilerObjectCoreMeasurementFeature,
)
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
    cellprofiler_dialect_for_measurement_owner,
)
from openhcs.interop.cellprofiler.runtime.object_location_measurement_rows import (
    ObjectLocationMeasurementRows,
)
from openhcs.interop.cellprofiler.runtime.relationship_measurement_rows import (
    RelationshipMeasurementRows,
)
from openhcs.processing.backends.cellprofiler.relations.relationship_backend import (
    ObjectRelationshipBackendStrategy,
    RelateObjectsDistanceMethod,
)


class RelateObjectsParentMeanRowsMixin(RelationshipMeasurementRows):
    """Distance and per-parent aggregate row builders for RelateObjects."""

    @abstractmethod
    def distance_method(self) -> RelateObjectsDistanceMethod:
        """Return the configured RelateObjects distance measurement mode."""

    @abstractmethod
    def per_parent_means_enabled(self) -> bool:
        """Return whether per-parent mean child measurements are enabled."""

    @classmethod
    @abstractmethod
    def _centroid_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        """Return the feature name and field spec for parent centroid distance."""

    @classmethod
    @abstractmethod
    def _minimum_distance_feature(cls, parent_object_name: str) -> tuple[str, FieldSpec]:
        """Return the feature name and field spec for parent minimum distance."""

    @classmethod
    @abstractmethod
    def _mean_child_feature(
        cls,
        *,
        child_object_name: str,
        child_feature_name: str,
    ) -> tuple[str, FieldSpec]:
        """Return the feature name and field spec for a per-parent mean feature."""

    @classmethod
    @abstractmethod
    def _mean_child_field_spec(cls, mean_feature_name: str) -> FieldSpec:
        """Return the FieldSpec for an already-formatted per-parent mean feature."""

    @classmethod
    @abstractmethod
    def _aggregates_child_measurement_feature(cls, feature_name: str) -> bool:
        """Return whether CellProfiler derives a per-parent mean for this feature."""

    def _distance_rows_from_label_planes(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        parent_labels: RuntimeCallableArgument,
        child_labels: RuntimeCallableArgument,
        pairs: tuple[tuple[int, int], ...],
        slice_axis_fields: tuple[tuple[str, int], ...],
        parent_mean_spec: ArtifactSpec | None = None,
        parent_mean_pairs: tuple[tuple[int, int], ...] | None = None,
    ) -> ColumnarRows:
        (aligned_parent, aligned_child), _adapters = (
            SourceSpatialDomainAdapter.aligned_values((parent_labels, child_labels))
        )
        parent_array = np.asarray(aligned_parent, dtype=np.int32)
        child_array = np.asarray(aligned_child, dtype=np.int32)
        if parent_array.ndim != 2 or child_array.ndim != 2:
            raise ValueError(
                "RelateObjects distance rows require runtime-projected 2-D label planes."
            )
        parent_count = 0
        if child_array.size:
            parent_count = int(child_array.max())
        parents_of = np.zeros(parent_count, dtype=np.int32)
        for parent_id, child_id in pairs:
            if 0 < child_id <= len(parents_of):
                parents_of[child_id - 1] = parent_id
        backend = ObjectRelationshipBackendStrategy.for_memory_type()
        method = self.distance_method()
        centroid_distances = (
            backend.centroid_distances(parent_array, child_array, parents_of)
            if method.calculates_centroid_distance
            else None
        )
        minimum_distances = (
            backend.minimum_distances(parent_array, child_array, parents_of)
            if method.calculates_minimum_distance
            else None
        )
        centroid_feature, centroid_field_spec = (
            self._centroid_distance_feature(parent_spec.name)
            if centroid_distances is not None
            else (None, None)
        )
        minimum_feature, minimum_field_spec = (
            self._minimum_distance_feature(parent_spec.name)
            if minimum_distances is not None
            else (None, None)
        )
        slice_row_fields = dict(slice_axis_fields)
        slice_field_specs = tuple(
            FieldSpec(field_name, int) for field_name, _value in slice_axis_fields
        )
        child_distance_rows = MeasurementSparseColumnarRows.from_rows(
            tuple(
                {
                    MeasurementRowAxisField.OBJECT_NAME.value: child_spec.name,
                    MeasurementRowAxisField.OBJECT_LABEL.value: child_id,
                    **slice_row_fields,
                    **(
                        {}
                        if centroid_feature is None or centroid_distances is None
                        else {centroid_feature: float(centroid_distances[child_id - 1])}
                    ),
                    **(
                        {}
                        if minimum_feature is None or minimum_distances is None
                        else {minimum_feature: float(minimum_distances[child_id - 1])}
                    ),
                }
                for _parent_id, child_id in pairs
                if 0 < child_id <= len(parents_of)
            ),
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                *slice_field_specs,
                *(
                    ()
                    if centroid_field_spec is None
                    else (centroid_field_spec,)
                ),
                *(
                    ()
                    if minimum_field_spec is None
                    else (minimum_field_spec,)
                ),
            ),
        )
        if not self.per_parent_means_enabled():
            return child_distance_rows
        return ConcatenatedColumnarRows(
            (
                child_distance_rows,
                self._parent_mean_distance_rows(
                    parent_object_name=(parent_mean_spec or parent_spec).name,
                    child_object_name=child_spec.name,
                    centroid_child_feature_name=centroid_feature,
                    minimum_child_feature_name=minimum_feature,
                    pairs=(pairs if parent_mean_pairs is None else parent_mean_pairs),
                    centroid_distances=centroid_distances,
                    minimum_distances=minimum_distances,
                    slice_axis_fields=slice_axis_fields,
                ),
            )
        )

    def _parent_mean_distance_rows(
        self,
        *,
        parent_object_name: str,
        child_object_name: str,
        centroid_child_feature_name: str | None,
        minimum_child_feature_name: str | None,
        pairs: tuple[tuple[int, int], ...],
        centroid_distances: np.ndarray | None,
        minimum_distances: np.ndarray | None,
        slice_axis_fields: tuple[tuple[str, int], ...],
    ) -> MeasurementSparseColumnarRows:
        feature_values = tuple(
            (feature_name, values)
            for feature_name, values in (
                (centroid_child_feature_name, centroid_distances),
                (minimum_child_feature_name, minimum_distances),
            )
            if feature_name is not None and values is not None
        )
        distances_by_parent: dict[int, dict[str, list[float]]] = {}
        for parent_id, child_id in pairs:
            if child_id <= 0:
                continue
            for feature_name, values in feature_values:
                if child_id > len(values):
                    continue
                distances_by_parent.setdefault(parent_id, {}).setdefault(
                    feature_name,
                    [],
                ).append(float(values[child_id - 1]))
        mean_features = tuple(
            (
                feature_name,
                *self._mean_child_feature(
                    child_object_name=child_object_name,
                    child_feature_name=feature_name,
                ),
            )
            for feature_name, _values in feature_values
        )
        slice_index_row = dict(slice_axis_fields)
        slice_index_fields = tuple(
            FieldSpec(field_name, int) for field_name, _value in slice_axis_fields
        )
        rows = tuple(
            {
                MeasurementRowAxisField.OBJECT_NAME.value: parent_object_name,
                MeasurementRowAxisField.OBJECT_LABEL.value: parent_id,
                **slice_index_row,
                **{
                    mean_feature: float(np.mean(distances[child_feature]))
                    for child_feature, mean_feature, _field_spec in mean_features
                    if distances.get(child_feature)
                },
            }
            for parent_id, distances in sorted(distances_by_parent.items())
            if distances
        )
        return MeasurementSparseColumnarRows.from_rows(
            rows,
            fields=(
                FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
                FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
                *slice_index_fields,
                *(field_spec for _child_feature, _mean_feature, field_spec in mean_features),
            ),
        )

    def _parent_mean_upstream_measurement_rows(
        self,
        *,
        parent_spec: ArtifactSpec,
        child_spec: ArtifactSpec,
        payload: ObjectRelationship,
    ) -> MeasurementSparseColumnarRows:
        """Return CellProfiler per-parent means over prior child measurements."""
        indexes_by_slice = self._upstream_child_feature_indexes(child_spec)
        if not indexes_by_slice:
            return MeasurementSparseColumnarRows.from_rows((), fields=())
        sliced_pairs = payload.payload.runtime_slice_pairs()
        relationship_slices = (
            sliced_pairs
            if sliced_pairs is not None
            else (
                (
                    None,
                    tuple(
                        zip(
                            payload.payload.source_ids,
                            payload.payload.target_ids,
                            strict=True,
                        )
                    ),
                ),
            )
        )
        rows: list[dict[str, object]] = []
        fields: list[FieldSpec] = [
            FieldSpec(MeasurementRowAxisField.OBJECT_NAME.value, str),
            FieldSpec(MeasurementRowAxisField.OBJECT_LABEL.value, int),
        ]
        if sliced_pairs is not None:
            fields.append(FieldSpec(MeasurementRowAxisField.SLICE_INDEX.value, int))
        for slice_index, pairs in relationship_slices:
            value_slice_index = 0 if slice_index is None else slice_index
            children_by_parent: dict[int, list[int]] = {}
            for parent_id, child_id in pairs:
                if int(parent_id) > 0:
                    children_by_parent.setdefault(int(parent_id), []).append(
                        int(child_id)
                    )
            means_by_parent: dict[int, dict[str, float]] = {}
            for feature_name, feature_index in sorted(
                indexes_by_slice.get(value_slice_index, {}).items()
            ):
                values_by_label = feature_index.values_by_label
                mean_feature, _field_spec = self._mean_child_feature(
                    child_object_name=child_spec.name,
                    child_feature_name=feature_name,
                )
                for parent_id, child_ids in children_by_parent.items():
                    values = np.fromiter(
                        (
                            values_by_label[child_id]
                            for child_id in child_ids
                            if child_id in values_by_label
                        ),
                        dtype=float,
                    )
                    if values.size:
                        means_by_parent.setdefault(parent_id, {})[mean_feature] = float(
                            np.mean(values)
                        )
            for parent_id, means in sorted(means_by_parent.items()):
                rows.append(
                    {
                        MeasurementRowAxisField.OBJECT_NAME.value: parent_spec.name,
                        MeasurementRowAxisField.OBJECT_LABEL.value: parent_id,
                        **(
                            {}
                            if slice_index is None
                            else {
                                MeasurementRowAxisField.SLICE_INDEX.value: slice_index
                            }
                        ),
                        **means,
                    }
                )
                fields.extend(
                    self._mean_child_field_spec(feature_name)
                    for feature_name in means
                )
        return MeasurementSparseColumnarRows.from_rows(
            rows,
            fields=FieldSpec.merge_exact(
                (fields,),
                context="RelateObjects upstream mean fields",
            ),
        )

    def _upstream_child_feature_indexes(
        self,
        child_spec: ArtifactSpec,
    ) -> dict[int, dict[str, MeasurementFeatureValueIndex]]:
        """Index upstream features once on the relationship's declared plane axis."""
        declared_tables: list[MeasurementTable] = []
        for spec in self.request.callable_contract.artifact_inputs.specs:
            declared_tables.extend(
                cast(
                    tuple[MeasurementTable, ...],
                    spec.artifact_type.declared_measurement_tables(
                        spec, self.request.adapter
                    ),
                )
            )
        tables = ColumnarMeasurementTableSchema.tables_for_object(
            tuple(declared_tables), child_spec.name
        )
        child_labels = cast(
            ObjectLabelValue,
            self.request.declared_artifact_value(child_spec),
        )
        core_rows = ObjectLocationMeasurementRows(
            child_labels,
            child_spec.name,
        )
        indexes_by_slice: dict[int, dict[str, MeasurementFeatureValueIndex]] = {}
        for raw_row in core_rows.rows().iter_row_mappings():
            row = measurement_row_mapping(raw_row)
            slice_index = measurement_axis_integer_value(
                row[MeasurementRowAxisField.SLICE_INDEX.value],
                MeasurementRowAxisField.SLICE_INDEX,
            )
            object_label = measurement_object_label(row)
            if slice_index is None or object_label is None:
                raise ValueError(
                    "CellProfiler core object rows require slice and object-label "
                    "identity."
                )
            feature_name = str(row[MeasurementRowAxisField.FEATURE_NAME.value])
            indexes = indexes_by_slice.setdefault(slice_index, {})
            if feature_name not in indexes:
                indexes[feature_name] = MeasurementFeatureValueIndex()
            indexes[feature_name].add_labeled(
                object_label, row[MeasurementRowValueField.RESULT_VALUE.value]
            )

        plane_domains = core_rows.label_plane_domains()
        child_scope = child_labels.object_label_domain().scope
        for slice_index, _plane_domain in enumerate(plane_domains):
            object_numbers = child_scope.child_object_numbers_by_label_id(
                self,
                child_spec,
                slice_index=slice_index,
                slice_count=len(plane_domains),
            )
            indexes = indexes_by_slice.setdefault(slice_index, {})
            feature_name = CellProfilerObjectCoreMeasurementFeature.OBJECT_NUMBER.value
            if feature_name not in indexes:
                indexes[feature_name] = MeasurementFeatureValueIndex()
            for object_label, object_number in object_numbers.items():
                indexes[feature_name].add_labeled(object_label, object_number)

        if not tables:
            return indexes_by_slice
        identity_policy = (
            self.request.adapter.request.context.source_image_set_identity_policy
        )
        child_axis = child_labels.metadata.source_provenance.image_set_axis(
            identity_policy
        )
        if not child_axis:
            raise ValueError(
                f"RelateObjects child measurements for {child_spec.name!r} require "
                "source-addressable object-label planes."
            )

        row_axis = MeasurementRowAxisField.SLICE_INDEX
        for table in tables:
            semantics = ColumnarMeasurementTableSchema.from_table(table)
            table_axis = table.source_provenance.image_set_axis(identity_policy)
            if not table_axis:
                raise ValueError(
                    "RelateObjects upstream measurement tables require complete "
                    "source image-set identity."
                )
            aligned_axis = SourcePlaneIdentitySequenceAlignment(
                table_axis,
                child_axis,
            ).target_indexes_for_image_planes()
            if aligned_axis is None:
                raise ValueError(
                    f"RelateObjects measurement table {table.name!r} does not align "
                    f"to child object planes for {child_spec.name!r}."
                )
            aggregate_features = tuple(
                sorted(
                    feature_name
                    for feature_name in semantics.feature_names()
                    if self._aggregates_child_measurement_feature(feature_name)
                )
            )
            row_axis_values = (
                table.rows.column_values(row_axis.value)
                if row_axis.value in {field.name for field in table.rows.fields}
                else None
            )
            local_slice_indexes = (
                ()
                if row_axis_values is None
                else measurement_axis_integer_domain(row_axis_values, row_axis)
            )
            slice_projections: tuple[tuple[int, int, np.ndarray | None], ...]
            if row_axis_values is None or not local_slice_indexes:
                if len(aligned_axis) != 1:
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} has "
                        "multi-plane source identity but axisless object rows."
                    )
                slice_projections = ((0, aligned_axis[0], None),)
            else:
                if len(aligned_axis) != 1 and any(
                    measurement_axis_integer_value(value, row_axis) is None
                    for value in row_axis_values
                ):
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} has "
                        "multi-plane source identity but axisless object rows."
                    )
                invalid_slice_indexes = tuple(
                    slice_index
                    for slice_index in local_slice_indexes
                    if slice_index >= len(aligned_axis)
                )
                if invalid_slice_indexes:
                    raise ValueError(
                        f"RelateObjects measurement table {table.name!r} row axes "
                        f"{invalid_slice_indexes!r} exceed its source axis of "
                        f"{len(aligned_axis)} plane(s)."
                    )
                slice_projections = tuple(
                    (
                        local_slice_index,
                        aligned_axis[local_slice_index],
                        MeasurementAxisValueProjection(
                            row_axis,
                            local_slice_index,
                        ).mask(row_axis_values),
                    )
                    for local_slice_index in local_slice_indexes
                )

            measurement_owner = table.measurement_feature_owner
            table_dialect = (
                CELLPROFILER_MEASUREMENT_DIALECT
                if measurement_owner is None
                else cellprofiler_dialect_for_measurement_owner(measurement_owner)
            )
            queries = {
                feature_name: MeasurementFeatureQuery(
                    feature_name,
                    object_name=child_spec.name,
                    dialect=table_dialect,
                )
                for feature_name in aggregate_features
            }
            target_slices: dict[int | None, int] = {
                local_slice_index: target_slice_index
                for local_slice_index, target_slice_index, _row_mask in slice_projections
            }
            for (
                feature_name,
                indexes_by_local_slice,
            ) in semantics.non_absent_feature_value_indexes(
                queries,
                {
                    feature_name: {child_spec.name: query.query_object_name}
                    for feature_name, query in queries.items()
                },
                index_type=MeasurementFeatureValueIndex,
                row_masks={
                    local_slice_index: row_mask
                    for local_slice_index, _target_slice_index, row_mask in slice_projections
                },
            ):
                for (
                    local_slice_index,
                    feature_indexes,
                ) in indexes_by_local_slice.items():
                    feature_index = feature_indexes.get(child_spec.name)
                    if feature_index is None:
                        continue
                    target_slice_index = target_slices[local_slice_index]
                    target_index = indexes_by_slice.setdefault(
                        target_slice_index, {}
                    ).setdefault(feature_name, MeasurementFeatureValueIndex())
                    for (
                        object_label,
                        numeric_value,
                    ) in feature_index.values_by_label.items():
                        previous = target_index.values_by_label.get(object_label)
                        if previous is not None and not (
                            previous == numeric_value
                            or (np.isnan(previous) and np.isnan(numeric_value))
                        ):
                            raise ValueError(
                                f"RelateObjects child measurement {feature_name!r} "
                                f"has conflicting values for slice "
                                f"{target_slice_index}, object {object_label}: "
                                f"{previous!r} != {numeric_value!r}."
                            )
                        target_index.values_by_label[object_label] = numeric_value
        return indexes_by_slice
