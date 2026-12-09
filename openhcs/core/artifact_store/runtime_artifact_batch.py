from __future__ import annotations

import inspect
from collections.abc import Mapping
from dataclasses import dataclass, field as dataclass_field
from pathlib import Path
from types import MappingProxyType
from typing import Any

from python_introspect import RuntimeParameterDeclarationABC

from openhcs.core.artifact_store.runtime_artifact_records import (
    RuntimeArtifactLocation,
    StoredRuntimeValue,
)
from openhcs.core.artifact_store.runtime_artifact_values import ArtifactKey
from openhcs.core.artifacts.kinds import ArtifactType
from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.source.source_binding_plans import CompiledSourceBindingPlan
from openhcs.core.source.source_matching import SourceImageSetIdentityPolicy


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
