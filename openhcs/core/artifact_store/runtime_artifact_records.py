from __future__ import annotations

from dataclasses import dataclass, field as dataclass_field


from openhcs.core.artifact_store.runtime_artifact_values import RuntimeValue
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.artifacts.plans import ArtifactInputPlan
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan


@dataclass(frozen=True)
class RuntimeArtifactLocation:
    """Persisted artifact location with facts retained by its writer."""

    path: str
    backend: str
    table_header: tuple[str, ...] | None = dataclass_field(default=None, compare=False)
    table_row_count: int | None = dataclass_field(default=None, compare=False)

    def __post_init__(self) -> None:
        if not self.path:
            raise ValueError("RuntimeArtifactLocation.path cannot be empty.")
        if not self.backend:
            raise ValueError("RuntimeArtifactLocation.backend cannot be empty.")
        if (self.table_header is None) != (self.table_row_count is None):
            raise ValueError("Saved table locations require both header and row count.")
        if self.table_header is not None:
            object.__setattr__(self, "table_header", tuple(self.table_header))
            if not all(isinstance(name, str) for name in self.table_header):
                raise TypeError("Saved table headers must contain text fields.")
            if not isinstance(self.table_row_count, int) or self.table_row_count < 0:
                raise ValueError("Saved table row count must be a nonnegative integer.")

    @classmethod
    def from_output(cls, output: Output, backend: str) -> RuntimeArtifactLocation:
        """Retain writer-owned file facts after its physical values are released."""
        shape = output.table_shape()
        return cls(
            path=output.path,
            backend=backend,
            table_header=None if shape is None else shape[0],
            table_row_count=None if shape is None else shape[1],
        )

    def saved_table_shape(self) -> tuple[tuple[str, ...], int] | None:
        """Return persisted table header and row count when this location owns a saved table."""
        if self.table_header is None or self.table_row_count is None:
            return None
        return (self.table_header, self.table_row_count)


class RuntimeArtifactQueryTarget:
    """Nominal runtime-artifact address matched after semantic key fields."""

    def matches(self, record: StoredRuntimeValue) -> bool:
        raise NotImplementedError


@dataclass(frozen=True)
class RuntimeArtifactLocationTarget(RuntimeArtifactQueryTarget):
    """Runtime-artifact query target for one persisted VFS location."""

    location: RuntimeArtifactLocation

    def matches(self, record: StoredRuntimeValue) -> bool:
        return record.location == self.location


@dataclass(frozen=True)
class RuntimeArtifactDynamicComponentTarget(RuntimeArtifactQueryTarget):
    """Match discovered groups at their compiled producer-owned locations."""

    input_plan: ArtifactInputPlan = dataclass_field(hash=False)
    backend: str

    def __post_init__(self) -> None:
        if not self.backend:
            raise ValueError(
                "RuntimeArtifactDynamicComponentTarget.backend cannot be empty."
            )
        object.__setattr__(
            self, "input_plan", self.input_plan.runtime_query_snapshot()
        )

    def matches(self, record: StoredRuntimeValue) -> bool:
        return record.key.scope.matches_dynamic_artifact_target(
            self, record.location, RuntimeArtifactLocation
        )


@dataclass(frozen=True)
class RuntimeArtifactQuery:
    """Typed lookup for one planned runtime artifact record."""

    name: str
    artifact_type: ArtifactType
    axis_id: str
    target: RuntimeArtifactQueryTarget

    @classmethod
    def records_for_input_edge(
        cls,
        edge: InvocationArtifactInputEdgePlan,
        records: tuple[StoredRuntimeValue, ...],
        *,
        axis_id: str,
        backend: str,
    ) -> tuple[StoredRuntimeValue, ...]:
        """Select observed records in the compiled producer-group order.

        Unstored sources have no runtime records. Missing records remain empty;
        the consuming invocation owns required-input admission across axes.
        """
        return edge.for_edge_records_for_input_edge(cls, axis_id, backend, records)

    @classmethod
    def from_input_plan(
        cls,
        input_plan: ArtifactInputPlan,
        *,
        axis_id: str,
        backend: str,
        group_key: str | None = None,
    ) -> RuntimeArtifactQuery:
        """Build the runtime-store location query for one compiled artifact input."""
        return cls(
            name=input_plan.name,
            artifact_type=input_plan.artifact_type,
            axis_id=axis_id,
            target=RuntimeArtifactLocationTarget(
                RuntimeArtifactLocation(
                    path=input_plan.path_for_runtime_query(group_key),
                    backend=backend,
                )
            ),
        )

    @classmethod
    def dynamic_from_input_plan(
        cls,
        input_plan: ArtifactInputPlan,
        *,
        axis_id: str,
        backend: str,
    ) -> RuntimeArtifactQuery:
        """Build the dynamic runtime-store query for one dynamically grouped input."""
        return cls(
            name=input_plan.name,
            artifact_type=input_plan.artifact_type,
            axis_id=axis_id,
            target=RuntimeArtifactDynamicComponentTarget(input_plan, backend),
        )

    @classmethod
    def from_output_plan(
        cls,
        output_plan: ArtifactOutputPlan,
        *,
        axis_id: str,
        backend: str,
        group_key: str | None = None,
    ) -> RuntimeArtifactQuery:
        """Build the exact runtime-store query for one compiled artifact output."""
        resolved_plan = (
            output_plan.for_ungrouped_invocation()
            if group_key is None
            else output_plan.for_invocation_group(group_key)
        )
        return cls(
            name=resolved_plan.name,
            artifact_type=resolved_plan.artifact_type,
            axis_id=axis_id,
            target=RuntimeArtifactLocationTarget(
                RuntimeArtifactLocation(
                    path=resolved_plan.path,
                    backend=backend,
                )
            ),
        )

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("RuntimeArtifactQuery.name cannot be empty.")
        if not self.axis_id:
            raise ValueError("RuntimeArtifactQuery.axis_id cannot be empty.")

    def matches(self, record: StoredRuntimeValue) -> bool:
        key = record.key
        if key.name != self.name:
            return False
        if key.artifact_type is not self.artifact_type:
            return False
        if key.scope.axis_id != self.axis_id:
            return False
        if not self.target.matches(record):
            return False
        return True


@dataclass(frozen=True, kw_only=True)
class StoredRuntimeValue(RuntimeValue):
    """A validated runtime value with its persistence boundary."""

    location: RuntimeArtifactLocation

    def with_grouped_value(
        self,
        value: RuntimeValue,
        *,
        path: str,
        backend: str,
    ) -> StoredRuntimeValue:
        """Return a stored record for ``value`` persisted at ``(path, backend)``."""
        return type(self)(
            key=value.key,
            data=value.data,
            materialization_source_metadata=value.materialization_source_metadata,
            location=RuntimeArtifactLocation(
                path=path,
                backend=backend,
            ),
        )
