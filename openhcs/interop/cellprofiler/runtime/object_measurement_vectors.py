"""Object-measurement vector binding authorities for CellProfiler runtime."""

from __future__ import annotations
from openhcs.core.boundary_coercion import require_instance

from collections.abc import Mapping
from dataclasses import dataclass
import time

import numpy as np
from arraypipe.measurements.measurement_slice_feature_batch_query import MeasurementLabelSliceFeatureBatchQuery
from arraypipe.measurements.measurement_slice_feature_queries import MeasurementLabelSliceFeatureQuery
from arraypipe.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from arraypipe.measurements.measurement_feature_queries import (
    ColumnarMeasurementTableSchema,
    RuntimeObjectLabelMeasurementQueryCache,
)
from arraypipe.measurements.runtime_measurements import (
    MeasurementRowAxisField,
    MeasurementTable,
)
from arraypipe.object_labels.runtime_object_labels import ObjectLabelValue
from arraypipe.payload.runtime_plane_projection import RuntimePlaneAxisValueProjection
from arraypipe.array_steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerSliceAlignedValues
from arraypipe.array_artifacts.payload_kinds import ObjectLabelsArtifactType
from arraypipe.measurements.measurement_feature_queries import (
    MeasurementFeatureQuery,
    RuntimeObjectLabelMeasurementQuery,
    RuntimeObjectSliceMeasurementQuery,
)
from arraypipe.measurements.object_label_measurement_values import ObjectLabelMeasurementValues
from arraypipe.array_artifacts.runtime_relationships import (
    ObjectRelationship,
    ObjectRelationshipDeclaration,
)
from arraypipe.payload.runtime_slice_alignment import RuntimeSliceAlignedValues
from openhcs.interop.cellprofiler.measurement_lookup import (
    child_count_feature_child_name,
)
from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    log_label_batch_profile,
)


@dataclass(frozen=True, slots=True)
class RuntimeRelationshipPlaneRecord:
    """Relationship record projected onto one runtime label plane."""

    relationship: ObjectRelationship
    plane_index: int | None = None

    def for_plane_record_relationship_slice_indices(self, slice_index: int, relationship, owner: RelationshipChildCountLabelMeasurement) -> tuple[int, ...]:
        """Handle plane_record presence for RelationshipChildCountLabelMeasurement.relationship_slice_indices."""
        if self.plane_index is not None:
            if self.plane_index != slice_index:
                return ()
            return tuple((self.plane_index for _source_id in relationship.payload.source_ids))
        return relationship.payload.slice_indices_for_label_planes(owner.label_plane_count)

@dataclass(frozen=True, slots=True)
class RelationshipPlaneProjectionResolution:
    """Typed result for projecting relationship values onto label planes."""

    records: tuple[RuntimeRelationshipPlaneRecord, ...]

    @classmethod
    def from_value(
        cls,
        relationship_name: str,
        value: ObjectRelationship | RuntimeSliceAlignedValues[ObjectRelationship],
        *,
        label_plane_count: int,
    ) -> RelationshipPlaneProjectionResolution:
        """Project an explicitly composed relationship value onto label planes."""
        return value.relationship_plane_records(
            cls, label_plane_count, relationship_name, RuntimeRelationshipPlaneRecord
        )

@dataclass(frozen=True, slots=True, kw_only=True)
class ObjectLabelMeasurementSliceRequest(RuntimeObjectSliceMeasurementQuery):
    """Complete context for one label-aligned object-measurement vector query."""

    adapter: CellProfilerRuntimeAdapter
    labels: ObjectLabelValue

    @property
    def feature_query(self) -> MeasurementFeatureQuery:
        """Return the CellProfiler feature query for this object context."""
        return MeasurementFeatureQuery(
            self.feature_name,
            object_name=self.object_name,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )

    @property
    def table_scope_slice_index(self) -> int | None:
        """Return a runtime slice only when it belongs to the feature scope."""
        if self.feature_query.source_candidates:
            return None
        return self.slice_index

    def measurement_tables(
        self,
        *,
        match_group: bool = True,
    ) -> tuple[MeasurementTable, ...]:
        """Return exact declared input tables for this object-feature context."""
        records = self.adapter.declared_measurement_input_records(
            group_key=self.group_key,
            match_group=match_group,
        )
        if not records:
            return ()
        tables = ColumnarMeasurementTableSchema.tables_for_object_feature(
            tuple(require_instance(record.data, MeasurementTable) for record in records),
            self.object_name,
            self.feature_name,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )
        return tables

    @property
    def label_data(self) -> object:
        return self.labels.variant_data.labels

    @property
    def label_plane_count(self) -> int:
        return len(self.labels.measurement_planes())

    @property
    def label_planes(self) -> tuple[object, ...]:
        return tuple(plane.labels for plane in self.labels.measurement_planes())

    def label_domain(self) -> tuple[int, ...]:
        """Return the declared label-ID domain for this request."""
        plane_domains = self.label_plane_domains()
        return tuple(
            sorted(
                {
                    object_id
                    for plane_domain in plane_domains
                    for object_id in plane_domain
                }
            )
        )

    def label_plane_domains(self) -> tuple[tuple[int, ...], ...]:
        """Return the declared object-ID domain of each label plane."""
        plane_domains = self.labels.measurement_plane_domains()
        if len(plane_domains) != self.label_plane_count:
            raise ValueError(
                "Object-label measurement plane cardinality must match declared "
                f"domains; got {self.label_plane_count} planes and "
                f"{len(plane_domains)} domains."
            )
        return plane_domains

    def measurement_query(
        self,
        *,
        label_domain: tuple[int, ...] | None = None,
    ) -> RuntimeObjectLabelMeasurementQuery:
        """Return the cache/query identity for this label-aligned feature."""
        return RuntimeObjectLabelMeasurementQuery(
            axis_id=self.adapter.request.axis_scope.axis_id,
            group_key=self.group_key,
            object_name=self.object_name,
            feature_name=self.feature_name,
            label_domain=(
                self.label_domain() if label_domain is None else label_domain
            ),
            label_plane_domains=self.label_plane_domains(),
            slice_index=self.table_scope_slice_index,
        )

    def values(self) -> tuple[np.ndarray, ...]:
        """Return object measurements aligned to this request's label planes."""
        label_domain = self.label_domain()
        query = self.measurement_query(label_domain=label_domain)
        object_label_values_cache = (
            self.adapter.request.context.runtime_value_store.query_cache(
                RuntimeObjectLabelMeasurementQueryCache
            )
        )
        cached = object_label_values_cache.cached_value(query)
        if cached is not None:
            return cached
        child_name = child_count_feature_child_name(self.feature_name)
        relationship_spec = None
        if child_name is not None:
            source_ref = ArtifactSpec.input(
                self.object_name,
                ObjectLabelsArtifactType,
            ).ref()
            target_ref = ArtifactSpec.input(
                child_name,
                ObjectLabelsArtifactType,
            ).ref()
            matches = tuple(
                spec
                for spec, declaration in ArtifactSpecCollection(
                    edge_plan.spec
                    for edge_plan in self.adapter.request.artifact_inputs.values()
                ).relation_refs(ObjectRelationshipDeclaration)
                if declaration.source == source_ref and declaration.target == target_ref
            )
            if len(matches) > 1:
                raise ValueError(
                    "Child-count endpoints select multiple compiled relationship "
                    f"inputs: {source_ref!r} -> {target_ref!r}: "
                    f"{tuple(spec.name for spec in matches)!r}."
                )
            relationship_spec = matches[0] if matches else None
        if relationship_spec is not None:
            values = RelationshipChildCountLabelMeasurement(
                adapter=self.adapter,
                relationship_spec=relationship_spec,
                object_name=self.object_name,
                feature_name=self.feature_name,
                group_key=self.group_key,
                slice_index=self.table_scope_slice_index,
                labels=self.labels,
            ).required_values()
        else:
            tables = self.measurement_tables(match_group=False)
            if not tables:
                raise ValueError(
                    f"Object feature {self.feature_name!r} for {self.object_name!r} "
                    "requires a declared relationship or measurement artifact input."
                )
            values = MeasurementLabelSliceFeatureQuery(
                measurement_tables=tables,
                feature_name=self.feature_name,
                object_name=self.object_name,
                row_axis=MeasurementRowAxisField.SLICE_INDEX,
                plane_projector=self.adapter,
                dialect=CELLPROFILER_MEASUREMENT_DIALECT,
            ).values_for_labels(self.labels)
        return object_label_values_cache.store_value(query, values)

@dataclass(frozen=True, slots=True, kw_only=True)
class RelationshipChildCountLabelMeasurement(ObjectLabelMeasurementSliceRequest):
    """Resolve label-aligned child-count vectors from relationship artifacts."""

    relationship_spec: ArtifactSpec

    @property
    def child_count_child_name(self) -> str:
        child_name = child_count_feature_child_name(self.feature_name)
        if child_name is None:
            raise ValueError(
                f"Feature {self.feature_name!r} is not a declared child-count feature."
            )
        return child_name

    def required_values(self) -> tuple[np.ndarray, ...]:
        plane_records = self.valid_plane_records()
        return tuple(
            self.values_for_plane(slice_index, label_plane, plane_records)
            for slice_index, label_plane in enumerate(self.label_planes)
        )

    def valid_plane_records(self) -> tuple[RuntimeRelationshipPlaneRecord, ...]:
        child_name = self.child_count_child_name
        plane_records = self.plane_records()
        if not plane_records:
            raise ValueError(
                f"Relationship input {self.relationship_spec.name!r} has no records."
            )
        if any(
            plane_record.relationship.declaration.source.name != self.object_name
            or plane_record.relationship.declaration.target.name != child_name
            for plane_record in plane_records
        ):
            raise ValueError(
                f"Relationship input {self.relationship_spec.name!r} has "
                "endpoints that do not match the requested child-count feature."
            )
        return plane_records

    def plane_records(self) -> tuple[RuntimeRelationshipPlaneRecord, ...]:
        return RelationshipPlaneProjectionResolution.from_value(
            self.relationship_spec.name,
            self.adapter.get_relationship(
                self.relationship_spec.name,
                artifact_type=self.relationship_spec.artifact_type,
                group_key=self.group_key,
            ),
            label_plane_count=len(self.label_planes),
        ).records

    def values_for_plane(
        self,
        slice_index: int,
        label_plane: object,
        plane_records: tuple[RuntimeRelationshipPlaneRecord, ...],
    ) -> np.ndarray:
        del label_plane
        object_ids = self.label_plane_domains()[slice_index]
        counts_by_parent = {object_id: 0.0 for object_id in object_ids}
        for plane_record in plane_records:
            relationship_slice_indices = self.relationship_slice_indices(
                plane_record,
                slice_index=slice_index,
            )
            if not relationship_slice_indices:
                continue
            for parent_id, relationship_slice_index in zip(
                plane_record.relationship.payload.source_ids,
                relationship_slice_indices,
                strict=True,
            ):
                if relationship_slice_index != slice_index:
                    continue
                parent_id = int(parent_id)
                if parent_id not in counts_by_parent:
                    raise ValueError(
                        f"Relationship parent ID {parent_id} is outside the declared "
                        f"object domain {object_ids!r} on slice {slice_index}."
                    )
                counts_by_parent[parent_id] += 1.0
        return ObjectLabelMeasurementValues.from_value_mapping(
            object_ids,
            counts_by_parent,
        ).values

    def relationship_slice_indices(
        self,
        plane_record: RuntimeRelationshipPlaneRecord,
        *,
        slice_index: int,
    ) -> tuple[int, ...]:
        relationship = plane_record.relationship
        return plane_record.for_plane_record_relationship_slice_indices(slice_index, relationship, self)


@dataclass(slots=True)
class CellProfilerMeasurementVector:
    """CellProfiler-facing projection of one object/image measurement vector."""

    slices: tuple[RuntimeCallableArgument, ...]
    plane_projection: RuntimePlaneAxisValueProjection | None = None

    def __post_init__(self) -> None:
        self.slices = tuple(self.slices)

    @property
    def slice_aligned_value(self) -> CellProfilerSliceAlignedValues:
        return CellProfilerSliceAlignedValues(
            tuple(np.asarray(value) for value in self.slices)
        )

    def single_slice_array(self) -> np.ndarray:
        if len(self.slices) != 1:
            raise ValueError(
                "A non-stacked object-measurement vector requires exactly one "
                f"resolved vector, got {len(self.slices)}."
            )
        return np.asarray(self.slices[0])

    @property
    def runtime_value(self) -> RuntimeCallableArgument:
        if self.plane_projection is None:
            return self.single_slice_array()
        return self.plane_projection.resolve_measurement_vector_value(self)


@dataclass(frozen=True, slots=True, kw_only=True)
class CellProfilerObjectMeasurementVectorBinding(ObjectLabelMeasurementSliceRequest):
    """Nominal binding from object-label runtime inputs to measurement vectors."""

    request: RuntimeInputBindingRequest

    @classmethod
    def for_object(
        cls,
        request: RuntimeInputBindingRequest,
        *,
        object_ref: ArtifactSpec | str,
        feature_name: str,
        labels: ObjectLabelValue | None = None,
        slice_index: int | None = None,
    ) -> CellProfilerObjectMeasurementVectorBinding:
        object_ref_is_spec = isinstance(object_ref, ArtifactSpec)
        object_spec = (
            object_ref
            if object_ref_is_spec
            else ArtifactSpecCollection(request.object_inputs).by_name(object_ref)
        )
        if object_spec is None:
            raise ValueError(
                f"Object measurement vector input {object_ref!r} is not declared "
                f"for {request.adapter.request.require_callable_contract().module_name}; available object inputs are "
                f"{ArtifactSpecCollection(request.object_inputs).names()}."
            )
        resolved_slice_index = slice_index
        if resolved_slice_index is None:
            resolved_slice_index = request.adapter.runtime_slice_plane_index()
        label_payload = labels
        if label_payload is None:
            label_payload = request.label_payload_for(object_spec)
        return cls(
            adapter=request.adapter,
            object_name=object_spec.name,
            feature_name=feature_name,
            group_key=request.adapter.request.group_key,
            slice_index=resolved_slice_index,
            labels=label_payload,
            request=request,
        )

    def values(self) -> tuple[np.ndarray, ...]:
        return MeasurementLabelSliceFeatureQuery(
            measurement_tables=self.measurement_tables(),
            feature_name=self.feature_name,
            object_name=self.object_name,
            row_axis=MeasurementRowAxisField.SLICE_INDEX,
            plane_projector=self.adapter,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        ).values_for_labels(self.labels)

    def measurement_tables(
        self,
        *,
        match_group: bool = True,
    ) -> tuple[MeasurementTable, ...]:
        """Return feature-bearing tables from exact declared measurement inputs."""

        del match_group
        declared = self.request.declared_measurement_tables()
        if not declared:
            raise ValueError(
                f"{self.adapter.request.require_callable_contract().module_name} feature {self.feature_name!r} "
                "requires a declared MeasurementsArtifactType runtime input."
            )
        matches = ColumnarMeasurementTableSchema.tables_for_object_feature(
            declared,
            self.object_name,
            self.feature_name,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        )
        if not matches:
            raise ValueError(
                f"{self.adapter.request.require_callable_contract().module_name} declared measurement inputs do "
                f"not provide feature {self.feature_name!r} for object "
                f"{self.object_name!r}."
            )
        return matches

    def vector(self) -> CellProfilerMeasurementVector:
        return self.vector_from_slices(self.values())

    def vector_from_slices(
        self,
        slices: tuple[RuntimeCallableArgument, ...],
    ) -> CellProfilerMeasurementVector:
        """Attach this binding's exact runtime-plane selection to resolved values."""

        return CellProfilerMeasurementVector(
            slices,
            plane_projection=self.labels.declared_plane_projection(),
        )


def _runtime_batch_query_cache(
    bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...],
) -> RuntimeObjectLabelMeasurementQueryCache:
    return bindings[0].request.adapter.request.context.runtime_value_store.query_cache(
        RuntimeObjectLabelMeasurementQueryCache
    )


def _query_runtime_batch_vectors(
    feature_name: str,
    bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...],
) -> Mapping[str, tuple[np.ndarray, ...]]:
    adapter = bindings[0].request.adapter
    table_started_at = time.perf_counter()
    measurement_tables_by_identity: dict[int, MeasurementTable] = {}
    for binding in bindings:
        for table in binding.measurement_tables():
            measurement_tables_by_identity.setdefault(id(table), table)
    measurement_tables = tuple(measurement_tables_by_identity.values())
    log_label_batch_profile(
        "adapter_object_label_batch_tables",
        time.perf_counter() - table_started_at,
        feature_name=feature_name,
        count=len(measurement_tables),
    )
    if not measurement_tables:
        raise ValueError(
            f"Object feature {feature_name!r} requires declared measurement tables."
        )
    query_started_at = time.perf_counter()
    vectors = MeasurementLabelSliceFeatureBatchQuery(
        measurement_tables=measurement_tables,
        feature_name=feature_name,
        labels_by_object={
            binding.object_name: binding.labels for binding in bindings
        },
        row_axis=MeasurementRowAxisField.SLICE_INDEX,
        plane_projector=adapter,
        dialect=CELLPROFILER_MEASUREMENT_DIALECT,
    ).values_by_object()
    log_label_batch_profile(
        "adapter_object_label_batch_query",
        time.perf_counter() - query_started_at,
        feature_name=feature_name,
        count=len(vectors),
    )
    cache_started_at = time.perf_counter()
    store_cache = _runtime_batch_query_cache(bindings)
    for binding in bindings:
        store_cache.store_value(binding.measurement_query(), vectors[binding.object_name])
    log_label_batch_profile(
        "adapter_object_label_batch_cache",
        time.perf_counter() - cache_started_at,
        feature_name=feature_name,
        count=len(vectors),
    )
    return vectors


def resolve_object_measurement_vector_batch(
    bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...],
) -> tuple[CellProfilerMeasurementVector, ...]:
    """Resolve object-measurement vector bindings, batching shared-feature queries."""
    if not bindings:
        return ()
    feature_names = tuple(dict.fromkeys(binding.feature_name for binding in bindings))
    if len(bindings) == 1 or len(feature_names) != 1:
        return tuple(binding.vector() for binding in bindings)
    feature_name = feature_names[0]
    started_at = time.perf_counter()
    group_key = bindings[0].group_key
    mismatched = tuple(
        binding.object_name
        for binding in bindings
        if binding.feature_name != feature_name or binding.group_key != group_key
    )
    if mismatched:
        raise ValueError(
            "Object measurement vector batch bindings must share feature_name "
            f"and group_key; mismatched objects: {mismatched!r}."
        )
    store_cache = _runtime_batch_query_cache(bindings)
    cached_vectors = {
        binding.object_name: cached
        for binding in bindings
        if (cached := store_cache.cached_value(binding.measurement_query())) is not None
    }
    missing_bindings = tuple(
        binding for binding in bindings if binding.object_name not in cached_vectors
    )
    queried_vectors = (
        _query_runtime_batch_vectors(feature_name, missing_bindings)
        if missing_bindings
        else {}
    )
    vectors = {**cached_vectors, **queried_vectors}
    resolved_vectors = tuple(
        binding.vector_from_slices(vectors[binding.object_name])
        for binding in bindings
    )
    log_label_batch_profile(
        "adapter_object_label_batch_values",
        time.perf_counter() - started_at,
        feature_name=feature_name,
        count=len(vectors),
    )
    return resolved_vectors
