from __future__ import annotations

from dataclasses import dataclass, field as dataclass_field
from typing import Any

from openhcs.core.artifact_store.runtime_artifact_records import (
    RuntimeArtifactQuery,
    StoredRuntimeValue,
)
from openhcs.core.artifact_store.runtime_artifact_values import RuntimeValue
from openhcs.core.artifact_store.runtime_stores import RuntimeValueStore
from openhcs.core.axes.axis_declarations import PartitionAxis
from openhcs.core.axes.component_group_scope import RuntimeExecutionAxisScope
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan
from openhcs.core.payload.runtime_plane_projection import (
    RuntimePlaneAxisValueProjection,
    RuntimeSlicePlaneAxis,
)
from openhcs.core.payload.runtime_slice_projection import RuntimeSliceProjection
from openhcs.core.source.source_binding_plans import CompiledSourceBindingPlan
from openhcs.core.source.source_matching import (
    SourceAxisMetadataScope,
    SourceImageSetIdentityCompatibility,
    SourceImageSetIdentityPolicy,
)


@dataclass(frozen=True)
class RuntimeArtifactInput:
    """Bind one compiled artifact input to an exact runtime axis coordinate."""

    edge_plan: InvocationArtifactInputEdgePlan
    axis_scope: RuntimeExecutionAxisScope
    backend: str
    source_binding_plan: CompiledSourceBindingPlan = dataclass_field(
        default_factory=CompiledSourceBindingPlan
    )

    def __post_init__(self) -> None:
        if not self.backend:
            raise ValueError("RuntimeArtifactInput.backend cannot be empty.")
        if self.edge_plan.storage_plan is None or self.edge_plan.projection is None:
            raise ValueError(
                "RuntimeArtifactInput requires a storage-backed compiled input edge."
            )
        self.edge_plan.projection.validate_axis_projection(self.edge_plan.storage_plan)

    def records(
        self,
        store: RuntimeValueStore,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Resolve records selected by the compiled producer/consumer scopes."""

        storage_plan = self.edge_plan.storage_plan
        projection = self.edge_plan.projection
        producer_scope = storage_plan.group_scope
        selection_scope = projection.producer_selection_scope
        if self.selects_complete_producer():
            return self.all_records(store)

        runtime_key = selection_scope.runtime_key_from_scope(self.axis_scope)
        selected_key = producer_scope.resolve_runtime_key(
            selection_scope.select_runtime_key(runtime_key)
        )
        return self._records(store, producer_scope, selected_key)

    def selects_complete_producer(self) -> bool:
        """Derive whole-producer selection from this exact compiled projection."""

        storage_plan = self.edge_plan.storage_plan
        projection = self.edge_plan.projection
        producer_scope = storage_plan.group_scope
        selection_scope = projection.producer_selection_scope
        return (
            projection.selects_declared_complete_producer(self.edge_plan.spec, storage_plan)
            or storage_plan.composes_producer_groups(
                ComponentSet.of(projection.consumer_variable_components)
            )
            or (
                selection_scope == producer_scope
                and selection_scope.names_several_keys
            )
        )

    def candidate_execution_scopes(
        self,
        store: RuntimeValueStore,
        execution_scope: ComponentGroupScope,
        *,
        variable_components: ComponentSet,
    ) -> dict[RuntimeExecutionAxisScope, str]:
        """Discover correlated consumer coordinates from exact producer records.

        Discovery retains addresses for diagnostics; admission through records()
        subsequently validates and resolves the current producer value.
        """

        storage_plan = self.edge_plan.storage_plan
        producer_scope = storage_plan.group_scope
        projection = self.edge_plan.projection
        selection_scope = projection.producer_selection_scope
        selects_complete_producer = self.selects_complete_producer()
        projected_components = projection.projected_variable_components(storage_plan)
        identity_policy = self._source_context_identity_policy()
        candidates = tuple(
            record
            for query in producer_scope.queries_for_input_plan(
                RuntimeArtifactQuery,
                axis_id=self.axis_scope.axis_id,
                input_plan=storage_plan,
                backend=self.backend,
            )
            for record in store.find_matching(query)
        )
        scopes = {}
        for record in candidates:
            record_scope = record.key.scope
            if record_scope.component is not producer_scope.component:
                continue
            if not selects_complete_producer and not selection_scope.contains_runtime_key(
                record_scope.value_text
            ):
                continue
            record_coordinates = dict(record_scope.source_component_values)
            if selects_complete_producer:
                record_coordinates.pop(producer_scope.component, None)
            if projected_components:
                provenance = record.data.metadata.source_provenance
                metadata_rows = provenance.projected_component_metadata_rows()
            else:
                metadata_rows = (None,)
            for metadata in metadata_rows:
                if metadata is None and projected_components:
                    continue
                coordinates = dict(record_coordinates)
                for component in projected_components:
                    component_value = projection.component_scope(
                        component
                    ).value_for_plane(metadata, component)
                    if component_value is None:
                        break
                    if not SourceAxisMetadataScope.constraint_matches_metadata(
                        metadata, component.name, component_value,
                    ):
                        break
                    existing_value = coordinates.get(component)
                    if existing_value is not None and not SourceAxisMetadataScope.constraint_matches_metadata(
                        metadata, component.name, existing_value,
                    ):
                        break
                    coordinates.setdefault(component, component_value)
                else:
                    runtime_value = coordinates.get(execution_scope.component)
                    for component_key in execution_scope.candidate_keys(runtime_value):
                        if (
                            not selects_complete_producer
                            and not selection_scope.admits_record_key(
                                execution_scope.component,
                                component_key,
                                record_scope.value_text,
                            )
                        ):
                            continue
                        fixed_group_value = coordinates.get(execution_scope.component)
                        if fixed_group_value is not None and fixed_group_value != component_key:
                            continue
                        fixed_values = tuple(
                            (component, value)
                            for component, value in coordinates.items()
                            if component is not execution_scope.component
                            and not issubclass(component, PartitionAxis)
                            and component not in variable_components
                            and identity_policy.is_identity_component(component)
                        )
                        scope = RuntimeExecutionAxisScope.from_raw(
                            self.axis_scope.axis_id,
                            component=execution_scope.component,
                            value=component_key,
                            fixed_component_values=fixed_values,
                        )
                        scopes.setdefault(scope, record.location.path)
        return scopes

    def all_records(
        self,
        store: RuntimeValueStore,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Resolve every producer group explicitly declared by this plan."""

        storage_plan = self.edge_plan.storage_plan
        producer_scope = storage_plan.group_scope
        return producer_scope.for_has_compiled_keys_all_records(store, self, storage_plan, RuntimeArtifactQuery)

    def composed_value(
        self,
        records: tuple[StoredRuntimeValue, ...],
    ) -> Any:
        """Compose exact records after projecting the runtime-axis coordinate."""

        return self._compose(tuple(self._axis_value(record) for record in records))

    def projected_values(
        self,
        store: RuntimeValueStore,
    ) -> tuple[RuntimeValue, ...]:
        """Return exact producer values projected into this consumer scope."""

        return tuple(self._axis_value(record) for record in self.records(store))

    def resolve_value(self, store: RuntimeValueStore) -> Any:
        """Resolve this compiled input to its invocation value."""

        return self._compose(self.projected_values(store))

    def _compose(self, values: tuple[RuntimeValue, ...]) -> Any:
        """Compose plainly, or rebuild the producer's group axis when consumed."""

        storage_plan = self.edge_plan.storage_plan
        consumer_components = ComponentSet.of(
            self.edge_plan.projection.consumer_variable_components
        )
        if not storage_plan.composes_producer_groups(consumer_components):
            return RuntimeValue.compose(values)
        return RuntimeValue.compose_groups(
            values,
            storage_plan.group_scope.require_grouped("Producer-group composition"),
        )

    def _axis_value(self, value: RuntimeValue) -> RuntimeValue:
        projected_components = ComponentSet.of(
            self.edge_plan.projection.projected_variable_components(
                self.edge_plan.storage_plan
            )
        )
        if not projected_components:
            return value

        component_values = tuple(
            (
                component.name,
                self._consumer_component_value(component),
            )
            for component in projected_components
        )
        metadata_scope = SourceAxisMetadataScope.from_component_values(component_values)
        payload = value.data
        source_provenance = payload.metadata.source_provenance
        plane_metadata = (
            source_provenance.source_image_provenance_planes.runtime_component_metadata
        )
        if not plane_metadata:
            scalar_metadata = source_provenance.source_component_metadata
            if scalar_metadata is None:
                raise RuntimeError(
                    "Artifact input "
                    f"{self.edge_plan.storage_plan.name!r} declares producer variable "
                    f"components {projected_components.as_tuple()!r} but carries no "
                    "source component metadata."
                )
            if not metadata_scope.matches_metadata(scalar_metadata):
                raise RuntimeError(
                    "Artifact input "
                    f"{self.edge_plan.storage_plan.name!r} scalar source metadata does "
                    f"not match consumer scope {metadata_scope.component_values!r}."
                )
            return value

        matching_indices = metadata_scope.matching_indices(plane_metadata)
        if not matching_indices:
            raise RuntimeError(
                "Artifact input "
                f"{self.edge_plan.storage_plan.name!r} has no producer plane for "
                f"consumer scope {metadata_scope.component_values!r}."
            )
        slice_count = RuntimeSliceProjection.slice_count_from_values((payload,))
        if slice_count is None:
            if len(plane_metadata) == 1 and matching_indices == (0,):
                return value
            raise RuntimeError(
                "Artifact input "
                f"{self.edge_plan.storage_plan.name!r} carries multiple "
                f"{projected_components.as_tuple()!r} source planes without a "
                "declared runtime-slice axis."
            )
        if len(plane_metadata) != slice_count:
            raise RuntimeError(
                "Artifact input "
                f"{self.edge_plan.storage_plan.name!r} source metadata count "
                f"{len(plane_metadata)} does not match its declared runtime-slice "
                f"count {slice_count}."
            )
        if len(matching_indices) != 1:
            raise RuntimeError(
                "Artifact input "
                f"{self.edge_plan.storage_plan.name!r} consumer scope "
                f"{metadata_scope.component_values!r} selects multiple producer "
                f"runtime slices {matching_indices!r}."
            )
        return RuntimeValue(
            key=value.key,
            data=RuntimeSliceProjection.value_for_slice(
                payload,
                RuntimePlaneAxisValueProjection.from_selected_plane(
                    axis=RuntimeSlicePlaneAxis,
                    plane_index=matching_indices[0],
                    axis_size=slice_count,
                ),
            ),
            materialization_source_metadata=value.materialization_source_metadata,
        )

    def _consumer_component_value(self, component: type[Axis]) -> str:
        component_scope = self.edge_plan.projection.component_scope(component)
        if component_scope is None:
            raise RuntimeError(
                "Artifact input "
                f"{self.edge_plan.storage_plan.name!r} has no compiled coordinate "
                f"for component {component.name!r}."
            )
        runtime_value = self.axis_scope.value_text_for_component(component)
        return component_scope.select_runtime_key(runtime_value)

    def _records(
        self,
        store: RuntimeValueStore,
        producer_scope: ComponentGroupScope,
        group_key: str | None,
    ) -> tuple[StoredRuntimeValue, ...]:
        query = RuntimeArtifactQuery.from_input_plan(
            input_plan=self.edge_plan.storage_plan,
            axis_id=self.axis_scope.axis_id,
            backend=self.backend,
            group_key=group_key,
        )
        address_records = tuple(store.find_matching(query))
        records = tuple(
            record
            for record in address_records
            if record.key.scope.component is producer_scope.component
            and record.key.scope.value_text == group_key
            and self._matches_execution_scope(record)
        )
        if not records:
            raise RuntimeError(
                f"Missing RuntimeValueStore record for planned artifact input "
                f"{self.edge_plan.storage_plan.name!r} at producer group "
                f"({producer_scope.component}, {group_key!r}) and execution scope "
                f"{self.axis_scope!r}; address-matched candidate scopes "
                f"{tuple(record.key.scope for record in address_records)!r}."
            )
        return self._validate_selected_records(records, producer_scope, group_key)

    def _validate_selected_records(
        self,
        records: tuple[StoredRuntimeValue, ...],
        producer_scope: ComponentGroupScope,
        group_key: str | None,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Preserve semantic partitions while rejecting unresolved scope ambiguity."""

        if len(records) <= 1:
            return records
        record_scopes = frozenset(record.key.scope for record in records)
        semantic_ids = tuple(record.key.semantic_id for record in records)
        if (
            len(record_scopes) != 1
            or any(semantic_id is None for semantic_id in semantic_ids)
            or len(frozenset(semantic_ids)) != len(semantic_ids)
        ):
            raise RuntimeError(
                f"Ambiguous RuntimeValueStore records for planned artifact input "
                f"{self.edge_plan.storage_plan.name!r} at producer group "
                f"({producer_scope.component}, {group_key!r}) and execution scope "
                f"{self.axis_scope!r}: {records!r}."
            )
        return records

    def _matches_execution_scope(
        self,
        record: StoredRuntimeValue,
    ) -> bool:
        """Match image-set context, preserving declared producer/axis projections."""

        projected_components = ComponentSet.of(
            self.edge_plan.projection.projected_variable_components(
                self.edge_plan.storage_plan
            )
        )
        record_scope = record.key.scope
        # Producer groups are selected above by the exact compiled edge. Fixed
        # coordinates constrain context on either side; projected stack axes are
        # selected from payload provenance by _axis_value, not by record scope.
        context_components = ComponentSet.collect(
            (component for component, _value in self.axis_scope.fixed_component_values),
            (component for component, _value in record_scope.fixed_component_values),
        ).excluding(
            ComponentSet.collect(
                projected_components,
                (self.edge_plan.storage_plan.group_scope.component,),
            )
        )
        identity_policy = self._source_context_identity_policy()
        context_components = (
            context_components
            .intersection(record_scope.source_components)
            .intersection(self.axis_scope.source_components)
            .intersection(ComponentSet(identity_policy.identity_components()))
        )
        # Exact producer/address/group selection has already proved identity.
        # No shared additional constraint is vacuously satisfied here; this does
        # not relax the evidence requirement of plane-identity compatibility.
        if not context_components:
            return True
        return SourceImageSetIdentityCompatibility(
            record_scope.source_image_set_identity(
                identity_policy, components=context_components,
            ),
            self.axis_scope.source_image_set_identity(
                identity_policy, components=context_components,
            ),
        ).matches()

    def _source_context_identity_policy(self) -> SourceImageSetIdentityPolicy:
        """Use declared consumer context, otherwise the stored producer's context."""

        context_sources = self.edge_plan.spec.source_context_sources()
        if not context_sources and self.edge_plan.storage_plan is not None:
            producer_source = self.edge_plan.storage_plan.source_context_source()
            context_sources = () if producer_source is None else (producer_source,)
        if not context_sources:
            return SourceImageSetIdentityPolicy()
        return self.source_binding_plan.for_artifact_refs(context_sources).image_set_identity_policy()
