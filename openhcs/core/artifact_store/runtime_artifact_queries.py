"""Semantic queries over typed OpenHCS runtime artifacts."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import cast


from openhcs.core.artifacts.kinds import SpatialGridArtifactType
from openhcs.core.measurements.measurement_feature_queries import ColumnarMeasurementTableSchema
from metaclass_registry.caches import BoundedCache
from openhcs.core.measurements.runtime_measurements import MeasurementScope
from openhcs.core.measurements.runtime_measurements import (
    MeasurementTable,
)
from openhcs.core.measurements.runtime_spatial_grid import (
    SpatialGrid,
)
from openhcs.core.measurements.measurement_dialect import MeasurementDialect
from openhcs.core.artifact_store.runtime_stores import RuntimeValueStore


class RuntimeMeasurementTablesQueryCache(
    BoundedCache[
        tuple[str, str | None],
        tuple[MeasurementTable, ...],
    ]
):
    """Store-owned measurement tables for one axis and component group."""


@dataclass(frozen=True)
class RuntimeArtifactQueryContext:
    """Execution-scope view over a RuntimeValueStore."""

    store: RuntimeValueStore
    axis_id: str
    group_key: str | None = None
    match_group: bool = False

    def __post_init__(self) -> None:
        if not self.axis_id:
            raise ValueError("RuntimeArtifactQueryContext.axis_id cannot be empty.")

    def find(
        self,
        *,
        artifact_type: ArtifactType | None = None,
        name: str | None = None,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Find runtime records in this execution scope."""
        return self.store.find(
            name=name,
            artifact_type=artifact_type,
            axis_id=self.axis_id,
            group_key=self.group_key,
            match_group=self.match_group,
        )

    def resolve(
        self,
        *,
        name: str,
        artifact_type: ArtifactType,
        purpose: str = "runtime artifact",
    ) -> StoredRuntimeValue:
        """Resolve exactly one runtime record in this execution scope."""
        records = self.find(name=name, artifact_type=artifact_type)
        if not records:
            raise RuntimeError(
                f"Missing {purpose} '{name}' ({artifact_type.value}) on axis "
                f"'{self.axis_id}'."
            )
        if len(records) > 1:
            raise RuntimeError(
                f"Ambiguous {purpose} '{name}' ({artifact_type.value}) on axis "
                f"'{self.axis_id}': {runtime_record_locations(records)}."
            )
        return records[0]


def runtime_record_locations(records: Sequence[StoredRuntimeValue]) -> tuple[str, ...]:
    """Return compact runtime-record identities without formatting payload data."""
    return tuple(
        f"{record.key.scope.value_text or '<none>'}@{record.location.backend}:{record.location.path}"
        for record in records
    )


@dataclass(frozen=True)
class MeasurementObjectQuery:
    """Query for measurement tables describing one object set."""

    object_name: str

    def __post_init__(self) -> None:
        if not self.object_name:
            raise ValueError("MeasurementObjectQuery.object_name cannot be empty.")

    def matches(self, table: MeasurementTable) -> bool:
        if table.subject.scope.is_object:
            return table.subject.name == self.object_name
        return self.object_name in ColumnarMeasurementTableSchema.from_table(
            table
        ).object_names(table)


@dataclass(frozen=True)
class MeasurementScopeQuery:
    """Query for measurement tables describing a semantic scope."""

    scope: MeasurementScope
    name: str | None = None

    def __post_init__(self) -> None:
        MeasurementScope(self.scope)
        if self.name == "":
            raise ValueError("MeasurementScopeQuery.name cannot be empty.")

    def matches(self, table: MeasurementTable) -> bool:
        if table.subject.scope is not MeasurementScope(self.scope):
            return False
        return self.name is None or table.subject.name == self.name


def runtime_measurement_tables(
    context: RuntimeArtifactQueryContext,
) -> tuple[MeasurementTable, ...]:
    """Return all measurement tables in a runtime query context."""
    cache_key = (context.axis_id, context.group_key)
    store_cache = context.store.query_cache(RuntimeMeasurementTablesQueryCache)
    records = tuple(
        record
        for record in context.find()
        if record.key.artifact_type.bears_measurements
    )
    # Stored tables retain their carrier identity. Derived geometry views must
    # observe the current geometry rather than caching a detached row snapshot.
    stored_tables_only = all(
        record.key.artifact_type.caches_measurement_table_query for record in records
    )
    cached = store_cache.cached_value(cache_key) if stored_tables_only else None
    if cached is not None:
        return cached

    tables = tuple(
        table
        for record in records
        for table in record.key.artifact_type.measurement_tables(
            record, MeasurementDialect.for_active_family()
        )
    )
    return store_cache.store_value(cache_key, tables) if stored_tables_only else tables


def runtime_spatial_grid(
    context: RuntimeArtifactQueryContext,
    name: str,
) -> SpatialGrid:
    """Return one spatial-grid artifact as a native OpenHCS value."""
    record = context.resolve(
        name=name,
        artifact_type=SpatialGridArtifactType,
        purpose="spatial grid artifact",
    )
    return cast(SpatialGrid, record.data)


def _measurement_table_may_declare_object_name(table: MeasurementTable) -> bool:
    """Return whether table or row schema declares object ownership."""
    return table.subject.for_subject_measurement_table_may_declare_object_name(table)


