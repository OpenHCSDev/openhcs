"""Runtime stores for typed artifact values."""

from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass
from typing import Any, TypeVar, cast


from openhcs.constants.constants import Backend
from openhcs.core.artifact_store.runtime_artifact_batch import RuntimeArtifactAddress
from openhcs.core.artifact_store.runtime_artifact_records import (
    RuntimeArtifactLocation,
    RuntimeArtifactQuery,
    StoredRuntimeValue,
)
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactSpecRef
from metaclass_registry.caches import BoundedCache
from openhcs.core.artifact_store.runtime_artifact_values import RuntimeValue
from openhcs.core.artifact_store.runtime_artifact_values import ArtifactKey
from openhcs.core.artifacts.kinds import ArtifactType


@dataclass(frozen=True)
class RuntimeStoreObservationCursor:
    """Cursor into the append-only runtime artifact observation stream."""

    index: int
    revision: int

    def __post_init__(self) -> None:
        if self.index < 0:
            raise ValueError("RuntimeStoreObservationCursor.index cannot be negative.")
        if self.revision < 0:
            raise ValueError(
                "RuntimeStoreObservationCursor.revision cannot be negative."
            )


StoreQueryCacheT = TypeVar("StoreQueryCacheT", bound=BoundedCache[Any, Any])


class RuntimeValueStore:
    """Source of truth for validated runtime artifact values in one context."""

    def __init__(self) -> None:
        self._records_by_location: OrderedDict[
            tuple[ArtifactKey, RuntimeArtifactLocation],
            StoredRuntimeValue,
        ] = OrderedDict()
        self._observation_records: list[StoredRuntimeValue | None] = []
        self._current_location_by_key: dict[ArtifactKey, RuntimeArtifactLocation] = {}
        self._revision = 0
        self._query_caches: dict[
            type[BoundedCache[Any, Any]],
            BoundedCache[Any, Any],
        ] = {}

    def query_cache(self, cache_type: type[StoreQueryCacheT]) -> StoreQueryCacheT:
        """Return a bounded derived-value cache owned by this store's lifetime.

        Concrete cache types separate query domains. Every store mutation clears
        their values; transport reconstructs the store without derived caches.
        """
        cache = self._query_caches.get(cache_type)
        if cache is None:
            cache = cache_type()
            self._query_caches[cache_type] = cache
        return cast(StoreQueryCacheT, cache)

    def __getstate__(self) -> dict[str, object]:
        state = dict(self.__dict__)
        del state["_query_caches"]
        return state

    def __setstate__(self, state: dict[str, object]) -> None:
        self.__dict__.update(state)
        self._query_caches = {}

    @staticmethod
    def address_matches_plan(
        address: RuntimeArtifactAddress,
        plan: ArtifactPlan,
        *,
        axis_id: str,
    ) -> bool:
        """Match a runtime address to one exact compiled artifact plan."""

        key = address.key
        if key.name != plan.name or key.artifact_type is not plan.artifact_type:
            return False
        if key.scope.axis_id != axis_id:
            return False
        if key.scope.component is not plan.group_scope.component:
            return False
        resolved_plan = (
            plan.for_group(key.scope.value_text)
            if plan.group_scope.as_grouped()
            else plan
        )
        if resolved_plan is None:
            return False
        return address.location.path == resolved_plan.path

    @property
    def revision(self) -> int:
        """Return the mutation revision for cache-safe runtime queries."""
        return self._revision

    def record(
        self,
        value: RuntimeValue,
        *,
        path: str,
        backend: str,
    ) -> StoredRuntimeValue:
        """Record a validated value and its persistence location."""
        record = StoredRuntimeValue(
            key=value.key,
            data=value.data,
            materialization_source_metadata=value.materialization_source_metadata,
            location=RuntimeArtifactLocation(path=path, backend=backend),
        )
        existing = self._current_record(value.key)
        if existing is not None:
            _validate_overwrite(existing, record)
        self._records_by_location[(value.key, record.location)] = record
        self._observation_records.append(record)
        self._current_location_by_key[value.key] = record.location
        self._mark_mutated()
        return record

    def replace(
        self,
        value: RuntimeValue,
        *,
        path: str,
        backend: str,
    ) -> StoredRuntimeValue:
        """Replace the current binding for a typed artifact key.

        Path planning treats repeated producers for the same artifact name as a
        new workspace binding. This method makes that replacement explicit while
        keeping record() strict for accidental duplicate writes.
        """
        record = StoredRuntimeValue(
            key=value.key,
            data=value.data,
            materialization_source_metadata=value.materialization_source_metadata,
            location=RuntimeArtifactLocation(path=path, backend=backend),
        )
        self._records_by_location[(value.key, record.location)] = record
        self._observation_records.append(record)
        self._current_location_by_key[value.key] = record.location
        self._mark_mutated()
        return record

    def resolve(
        self,
        query: RuntimeArtifactQuery,
        *,
        purpose: str,
    ) -> StoredRuntimeValue:
        """Resolve exactly one runtime artifact record for a planned operation."""
        records = self.find_matching(query)
        if not records:
            same_name_records = tuple(
                record
                for record in self._records_by_location.values()
                if record.key.name == query.name
                and record.key.artifact_type is query.artifact_type
                and record.key.scope.axis_id == query.axis_id
            )
            candidate_locations = tuple(
                (
                    record.key.scope.value_text,
                    record.location.backend,
                    record.location.path,
                )
                for record in same_name_records
            )
            raise RuntimeError(
                f"Missing RuntimeValueStore record for {purpose} "
                f"'{query.name}' ({query.artifact_type.value}) on axis "
                f"'{query.axis_id}' target {query.target!r}. "
                f"Candidate same-name records: {candidate_locations!r}."
            )
        if len(records) > 1:
            raise RuntimeError(
                f"Ambiguous RuntimeValueStore records for {purpose} "
                f"'{query.name}' ({query.artifact_type.value}) on axis '{query.axis_id}': "
                f"{records!r}."
            )
        return records[0]

    def find_matching(
        self,
        query: RuntimeArtifactQuery,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Return stored records matched by a typed runtime artifact query."""
        cache_key = (self._revision, query)
        cache = self.query_cache(BoundedCache)
        cached = cache.cached_value(cache_key)
        if cached is not None:
            return cached
        result = tuple(
            record
            for record in self._records_by_location.values()
            if query.matches(record)
        )
        cache.store_value(cache_key, result)
        return result

    def get(self, key: ArtifactKey) -> StoredRuntimeValue:
        """Return one stored value by exact typed artifact key."""
        record = self._current_record(key)
        if record is None:
            raise KeyError(f"Runtime artifact key not found: {key!r}")
        return record

    def find(
        self,
        *,
        name: str | None = None,
        artifact_type: ArtifactType | None = None,
        axis_id: str | None = None,
        group_component: type[Axis] | None = None,
        group_key: str | None = None,
        match_component: bool = False,
        match_group: bool = False,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Find stored values by semantic identity fields."""
        cache_key = (
            self._revision,
            name,
            artifact_type,
            axis_id,
            group_component,
            group_key,
            match_component,
            match_group,
        )
        cache = self.query_cache(BoundedCache)
        cached = cache.cached_value(cache_key)
        if cached is not None:
            return cached
        records: list[StoredRuntimeValue] = []
        for record in self._records_by_location.values():
            key = record.key
            if name is not None and key.name != name:
                continue
            if artifact_type is not None and key.artifact_type is not artifact_type:
                continue
            if axis_id is not None and key.scope.axis_id != axis_id:
                continue
            if match_component and key.scope.component is not group_component:
                continue
            if match_group and key.scope.value_text != group_key:
                continue
            records.append(record)
        result = tuple(records)
        cache.store_value(cache_key, result)
        return result

    def find_by_location(
        self,
        *,
        path: str,
        backend: str,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Find stored values persisted at a VFS location."""
        location = RuntimeArtifactLocation(path=path, backend=backend)
        return tuple(
            record
            for record in self._records_by_location.values()
            if record.location == location
        )

    def keys(self) -> tuple[ArtifactKey, ...]:
        """Return stored keys in insertion order."""
        return tuple(record.key for record in self._records_by_location.values())

    def values(self) -> tuple[StoredRuntimeValue, ...]:
        """Return stored records in insertion order."""
        return tuple(self._records_by_location.values())

    @property
    def observed_values(self) -> tuple[StoredRuntimeValue, ...]:
        """Return retained runtime artifact writes in their original order."""
        return tuple(record for record in self._observation_records if record is not None)

    def observation_cursor(self) -> RuntimeStoreObservationCursor:
        """Return a cursor for future observation-delta queries."""
        return RuntimeStoreObservationCursor(
            index=len(self._observation_records),
            revision=self._revision,
        )

    def observed_values_after(
        self,
        cursor: RuntimeStoreObservationCursor,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Return retained writes after ``cursor``, skipping retired slots."""
        if cursor.index > len(self._observation_records):
            raise ValueError(
                "RuntimeStoreObservationCursor.index is beyond the current "
                f"observation stream length: {cursor.index} > "
                f"{len(self._observation_records)}."
            )
        return tuple(
            record for record in self._observation_records[cursor.index :]
            if record is not None
        )

    def release_unconsumed(
        self,
        retained_refs: frozenset[ArtifactSpecRef],
        retained_records: tuple[StoredRuntimeValue, ...],
        *,
        filemanager: Any,
    ) -> None:
        """Retire dead payloads jointly, preserving observation cursor positions.

        Typed future declarations conservatively retain every producer version
        and group of a needed artifact. Parent-selected exact addresses retain
        their observation history. Empty stream slots mark retired writes, not
        fabricated runtime values.
        """
        retained_addresses = {(record.key, record.location) for record in retained_records}
        retained_inputs = {
            (ref.artifact_type, ref.name)
            for ref in retained_refs
            if ref.plan_type is ArtifactInputPlan
        }

        def retained(record: StoredRuntimeValue) -> bool:
            return (
                (record.key.artifact_type, record.key.name) in retained_inputs
                or (record.key, record.location) in retained_addresses
            )

        retired = tuple(
            record for record in self.observed_values if not retained(record)
        )
        if not retired:
            return
        live_locations = {
            record.location for record in self._records_by_location.values()
            if retained(record)
        }
        for location in dict.fromkeys(record.location for record in retired):
            if location not in live_locations and location.backend == Backend.MEMORY.value:
                if filemanager.exists(location.path, location.backend):
                    filemanager.delete(location.path, location.backend)
        for address, record in tuple(self._records_by_location.items()):
            if not retained(record):
                del self._records_by_location[address]
        for index, record in enumerate(self._observation_records):
            if record is not None and not retained(record):
                self._observation_records[index] = None
        self._current_location_by_key = {
            key: location
            for key, location in self._current_location_by_key.items()
            if (key, location) in self._records_by_location
        }
        self._mark_mutated()

    def clear(self) -> None:
        """Release every runtime artifact record owned by this execution context."""
        self._records_by_location.clear()
        self._observation_records.clear()
        self._current_location_by_key.clear()
        self._mark_mutated()

    def merge_observed_values(
        self,
        records: tuple[StoredRuntimeValue, ...],
    ) -> None:
        """Merge observed records produced across an execution boundary."""
        if records and self.observed_values == records:
            return
        for record in records:
            key = (record.key, record.location)
            self._records_by_location[key] = record
            self._current_location_by_key[record.key] = record.location
        if records:
            self._observation_records.extend(records)
            self._mark_mutated()

    def __len__(self) -> int:
        return len(self._records_by_location)

    def _current_record(self, key: ArtifactKey) -> StoredRuntimeValue | None:
        location = self._current_location_by_key.get(key)
        if location is None:
            return None
        return self._records_by_location.get((key, location))

    def _mark_mutated(self) -> None:
        self._revision += 1
        for cache in self._query_caches.values():
            cache.clear()


def _validate_overwrite(
    existing: StoredRuntimeValue,
    incoming: StoredRuntimeValue,
) -> None:
    if existing.location.backend != incoming.location.backend:
        raise ValueError(
            f"Runtime artifact '{incoming.key.name}' already exists in backend "
            f"'{existing.location.backend}', cannot overwrite from "
            f"'{incoming.location.backend}'."
        )
    if existing.location.path != incoming.location.path:
        raise ValueError(
            f"Runtime artifact '{incoming.key.name}' already exists at "
            f"'{existing.location.path}', cannot overwrite at "
            f"'{incoming.location.path}'."
        )


