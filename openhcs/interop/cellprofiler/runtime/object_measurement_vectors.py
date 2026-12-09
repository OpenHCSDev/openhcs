"""Object-measurement vector binding authorities for CellProfiler runtime."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
import time
from types import MappingProxyType

import numpy as np

from openhcs.core.artifact_store.measurement_slice_feature_batch_query import MeasurementLabelSliceFeatureBatchQuery
from openhcs.core.artifact_store.measurement_slice_feature_queries import MeasurementLabelSliceFeatureQuery
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection
from openhcs.core.measurements.measurement_feature_queries import RuntimeObjectLabelMeasurementQueryCache
from openhcs.core.measurements.runtime_measurements import (
    MeasurementRowAxisField,
)
from openhcs.core.measurements.runtime_measurements import (
    MeasurementTable,
)
from openhcs.core.object_labels.runtime_object_labels import (
    ObjectLabelValue,
)
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
)
from openhcs.interop.cellprofiler.measurement_dialect import (
    CELLPROFILER_MEASUREMENT_DIALECT,
)
from openhcs.interop.cellprofiler.runtime.artifact_binding import (
    RuntimeInputBindingRequest,
)
from openhcs.interop.cellprofiler.runtime.measurement_image_requests import CellProfilerSliceAlignedValues
from openhcs.interop.cellprofiler.runtime.object_label_measurements import (
    ObjectLabelMeasurementSliceRequest,
)
from openhcs.core.measurements.measurement_feature_queries import (
    ColumnarMeasurementTableSchema,
)
from openhcs.interop.cellprofiler.runtime.runtime_profile import (
    CellProfilerRuntimeProfileLogger,
)
from openhcs.core.steps.function_runtime import RuntimeCallableArgument

from openhcs.interop.cellprofiler.runtime.adapter import CellProfilerRuntimeAdapter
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
            object_name=object_spec.name,
            feature_name=feature_name,
            group_key=request.adapter.request.group_key,
            slice_index=resolved_slice_index,
            labels=label_payload,
            request=request,
        )

    def values(
        self,
        adapter: CellProfilerRuntimeAdapter,
    ) -> tuple[np.ndarray, ...]:
        del adapter
        return MeasurementLabelSliceFeatureQuery(
            measurement_tables=self.measurement_tables(self.request.adapter),
            feature_name=self.feature_name,
            object_name=self.object_name,
            row_axis=MeasurementRowAxisField.SLICE_INDEX,
            plane_projector=self.request.adapter,
            dialect=CELLPROFILER_MEASUREMENT_DIALECT,
        ).values_for_labels(self.labels)

    def measurement_tables(
        self,
        adapter: CellProfilerRuntimeAdapter,
        *,
        match_group: bool = True,
    ) -> tuple[MeasurementTable, ...]:
        """Return feature-bearing tables from exact declared measurement inputs."""

        del adapter, match_group
        declared = self.request.declared_measurement_tables()
        if not declared:
            raise ValueError(
                f"{self.request.adapter.request.require_callable_contract().module_name} feature {self.feature_name!r} "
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
                f"{self.request.adapter.request.require_callable_contract().module_name} declared measurement inputs do "
                f"not provide feature {self.feature_name!r} for object "
                f"{self.object_name!r}."
            )
        return matches

    def vector(self) -> CellProfilerMeasurementVector:
        return self.vector_from_slices(self.values(self.request.adapter))

    def vector_from_slices(
        self,
        slices: tuple[RuntimeCallableArgument, ...],
    ) -> CellProfilerMeasurementVector:
        """Attach this binding's exact runtime-plane selection to resolved values."""

        return CellProfilerMeasurementVector(
            slices,
            plane_projection=self.labels.declared_plane_projection(),
        )


@dataclass(frozen=True, slots=True)
class CellProfilerObjectMeasurementVectorBatchBinding:
    """Batch object-measurement vector bindings that share runtime semantics."""

    bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...]

    def vectors(self) -> tuple[CellProfilerMeasurementVector, ...]:
        if not self.bindings:
            return ()
        if len(self.bindings) == 1:
            return self.independent_vectors()
        shared_feature_name = self.shared_feature_name
        if shared_feature_name is None:
            return self.independent_vectors()
        return self.runtime_batch_vectors(shared_feature_name)

    @property
    def feature_names(self) -> tuple[str, ...]:
        """Return unique feature names in binding order."""
        return tuple(dict.fromkeys(binding.feature_name for binding in self.bindings))

    @property
    def shared_feature_name(self) -> str | None:
        """Return the shared feature name required for runtime batch resolution."""
        feature_names = self.feature_names
        if len(feature_names) != 1:
            return None
        return feature_names[0]

    def independent_vectors(self) -> tuple[CellProfilerMeasurementVector, ...]:
        """Resolve bindings independently when no single feature owns the batch."""
        return tuple(binding.vector() for binding in self.bindings)

    def runtime_batch_vectors(
        self,
        feature_name: str,
    ) -> tuple[CellProfilerMeasurementVector, ...]:
        """Resolve same-feature object vectors through one runtime batch query."""
        started_at = time.perf_counter()
        adapter = self.bindings[0].request.adapter
        group_key = self.bindings[0].group_key
        mismatched = tuple(
            binding.object_name
            for binding in self.bindings
            if binding.feature_name != feature_name or binding.group_key != group_key
        )
        if mismatched:
            raise ValueError(
                "Object measurement vector batch bindings must share feature_name "
                f"and group_key; mismatched objects: {mismatched!r}."
            )
        cached_vectors = self.cached_runtime_batch_vectors(adapter)
        missing_bindings = tuple(
            binding
            for binding in self.bindings
            if binding.object_name not in cached_vectors
        )
        queried_vectors = {}
        if missing_bindings:
            queried_vectors = self.query_runtime_batch_vectors(
                adapter,
                feature_name,
                missing_bindings,
            )
        vectors = {**cached_vectors, **queried_vectors}
        resolved_vectors = tuple(
            binding.vector_from_slices(vectors[binding.object_name])
            for binding in self.bindings
        )
        CellProfilerRuntimeProfileLogger.label_batch(
            "adapter_object_label_batch_values",
            time.perf_counter() - started_at,
            feature_name=feature_name,
            count=len(vectors),
        )
        return resolved_vectors

    def query_runtime_batch_vectors(
        self,
        adapter: CellProfilerRuntimeAdapter,
        feature_name: str,
        bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...],
    ) -> Mapping[str, tuple[np.ndarray, ...]]:
        table_started_at = time.perf_counter()
        measurement_tables_by_object = MappingProxyType(
            {
                binding.object_name: binding.measurement_tables(adapter)
                for binding in bindings
            }
        )
        measurement_tables_by_identity: dict[int, MeasurementTable] = {}
        for tables in measurement_tables_by_object.values():
            for table in tables:
                table_identity = id(table)
                if table_identity not in measurement_tables_by_identity:
                    measurement_tables_by_identity[table_identity] = table
        measurement_tables = tuple(measurement_tables_by_identity.values())
        CellProfilerRuntimeProfileLogger.label_batch(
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
        CellProfilerRuntimeProfileLogger.label_batch(
            "adapter_object_label_batch_query",
            time.perf_counter() - query_started_at,
            feature_name=feature_name,
            count=len(vectors),
        )
        cache_started_at = time.perf_counter()
        self.cache_runtime_batch_vectors(adapter, vectors, bindings)
        CellProfilerRuntimeProfileLogger.label_batch(
            "adapter_object_label_batch_cache",
            time.perf_counter() - cache_started_at,
            feature_name=feature_name,
            count=len(vectors),
        )
        return vectors

    def cache_runtime_batch_vectors(
        self,
        adapter: CellProfilerRuntimeAdapter,
        vectors: Mapping[str, tuple[np.ndarray, ...]],
        bindings: tuple[CellProfilerObjectMeasurementVectorBinding, ...],
    ) -> None:
        store_cache = adapter.request.context.runtime_value_store.query_cache(
            RuntimeObjectLabelMeasurementQueryCache
        )
        for binding in bindings:
            values = vectors[binding.object_name]
            query = binding.measurement_query(adapter)
            store_cache.store_value(query, values)

    def cached_runtime_batch_vectors(
        self,
        adapter: CellProfilerRuntimeAdapter,
    ) -> dict[str, tuple[np.ndarray, ...]]:
        store_cache = adapter.request.context.runtime_value_store.query_cache(
            RuntimeObjectLabelMeasurementQueryCache
        )
        cached_vectors: dict[str, tuple[np.ndarray, ...]] = {}
        for binding in self.bindings:
            query = binding.measurement_query(adapter)
            cached = store_cache.cached_value(query)
            if cached is not None:
                cached_vectors[binding.object_name] = cached
        return cached_vectors
