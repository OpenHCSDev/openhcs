from __future__ import annotations

import inspect
from collections.abc import Mapping
from dataclasses import dataclass, field as dataclass_field
from pathlib import Path
from types import MappingProxyType
from typing import Any

from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.artifact_store.runtime_artifact_values import (
    ArtifactKey,
    RuntimeValue,
)
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.artifacts.plans import ArtifactInputPlan, ArtifactSpecRef
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.callable.function_patterns import InvocationArtifactInputEdgePlan
from openhcs.core.source.source_binding_plans import CompiledSourceBindingPlan
from openhcs.core.source.source_matching import SourceImageSetIdentityPolicy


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


def replace_runtime_artifact_payload(
    filemanager: Any,
    data: Any,
    location: RuntimeArtifactLocation,
) -> None:
    """Persist the current payload for a latest-binding runtime artifact."""
    filemanager.ensure_directory(str(Path(location.path).parent), location.backend)
    if filemanager.exists(location.path, location.backend):
        filemanager.delete(location.path, location.backend)
    filemanager.save(data, location.path, location.backend)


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


@dataclass(frozen=True)
class RuntimeArtifactBatch(RuntimeParameterDeclarationABC):
    """Immutable contract-selected runtime records for one plate invocation."""

    input_specs: tuple[ArtifactSpec, ...]
    records_by_axis: Mapping[str, tuple[StoredRuntimeValue, ...]]
    source_image_set_identity_policy: SourceImageSetIdentityPolicy
    source_binding_plan: CompiledSourceBindingPlan = dataclass_field(
        default_factory=CompiledSourceBindingPlan
    )

    def __post_init__(self) -> None:
        input_specs = tuple(self.input_specs)
        for spec in input_specs:
            if not isinstance(spec, ArtifactSpec):
                raise TypeError(
                    "RuntimeArtifactBatch.input_specs must contain ArtifactSpec "
                    f"values, got {type(spec).__name__}."
                )

        records_by_axis: dict[str, tuple[StoredRuntimeValue, ...]] = {}
        for axis_id, records in self.records_by_axis.items():
            if not isinstance(axis_id, str) or not axis_id:
                raise TypeError(
                    "RuntimeArtifactBatch.records_by_axis keys must be "
                    "non-empty strings."
                )
            frozen_records = tuple(records)
            for record in frozen_records:
                if not isinstance(record, StoredRuntimeValue):
                    raise TypeError(
                        "RuntimeArtifactBatch.records_by_axis must contain "
                        f"StoredRuntimeValue values, got {type(record).__name__}."
                    )
                if record.key.scope.axis_id != axis_id:
                    raise ValueError(
                        "RuntimeArtifactBatch record axis does not match its "
                        f"records_by_axis key {axis_id!r}."
                    )
            records_by_axis[axis_id] = frozen_records

        object.__setattr__(self, "input_specs", input_specs)
        object.__setattr__(
            self,
            "records_by_axis",
            MappingProxyType(records_by_axis),
        )

    def __reduce__(self):
        """Transport the admitted batch through ordinary worker pipes."""
        return (
            type(self),
            (
                self.input_specs,
                dict(self.records_by_axis),
                self.source_image_set_identity_policy,
                self.source_binding_plan,
            ),
        )

    @classmethod
    def require_parameter_name(cls) -> str:
        """Return the runtime-owned callable parameter name."""
        return "artifact_batch"

    @classmethod
    def parameter(cls) -> inspect.Parameter:
        """Return the required keyword-only runtime parameter declaration."""
        return inspect.Parameter(
            cls.require_parameter_name(),
            inspect.Parameter.KEYWORD_ONLY,
            annotation=cls,
        )

    def specs_of_type(
        self,
        artifact_type: type[ArtifactType],
    ) -> tuple[ArtifactSpec, ...]:
        """Return declared input specs of one exact artifact type."""
        return tuple(
            spec for spec in self.input_specs if spec.artifact_type is artifact_type
        )

    def records(
        self,
        ref: ArtifactSpecRef,
    ) -> Mapping[str, tuple[StoredRuntimeValue, ...]]:
        """Return selected records for one declared input reference."""
        if not isinstance(ref, ArtifactSpecRef):
            raise TypeError("RuntimeArtifactBatch.records requires ArtifactSpecRef.")
        if all(spec.ref() != ref for spec in self.input_specs):
            raise KeyError(
                "Undeclared runtime artifact reference: "
                f"{ref.artifact_type.value}:{ref.name}."
            )
        return MappingProxyType(
            {
                axis_id: tuple(
                    record
                    for record in records
                    if record.key.name == ref.name
                    and record.key.artifact_type is ref.artifact_type
                )
                for axis_id, records in self.records_by_axis.items()
            }
        )

    def records_of_type(
        self,
        artifact_type: type[ArtifactType],
    ) -> Mapping[str, tuple[StoredRuntimeValue, ...]]:
        """Return selected records for all declared inputs of one type."""
        declared_names = frozenset(
            spec.name for spec in self.specs_of_type(artifact_type)
        )
        return MappingProxyType(
            {
                axis_id: tuple(
                    record
                    for record in records
                    if record.key.artifact_type is artifact_type
                    and record.key.name in declared_names
                )
                for axis_id, records in self.records_by_axis.items()
            }
        )


@dataclass(frozen=True)
class RuntimeArtifactAddress:
    """Runtime artifact address projected from a stored runtime value."""

    key: ArtifactKey
    location: RuntimeArtifactLocation
    value_type: str | None = None

    @classmethod
    def from_record(cls, record: StoredRuntimeValue) -> RuntimeArtifactAddress:
        return cls(
            key=record.key,
            location=record.location,
            value_type=type(record.data).__qualname__,
        )

    def for_address_with_runtime_address(self):
        """Handle address presence for ArtifactPlanViewRow.with_runtime_address."""
        return '' if self.value_type is None else self.value_type
