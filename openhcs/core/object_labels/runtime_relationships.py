"""Nominal runtime relationship values."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any, ClassVar, Self

from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.artifacts.plans import ArtifactPlan
from openhcs.core.artifacts.relations import ArtifactSpecRelation
from openhcs.core.callable.pure2d_strategies import Pure2DAuxiliaryOutputAggregator
from openhcs.core.object_labels.runtime_relationship_values import (
    DirectedObjectRelationshipPayload,
    ObjectRelationship,  # noqa: F401
)
from openhcs.core.artifacts.kinds import (
    ArtifactType,
    ObjectLabelsArtifactType,
    ObjectLineageArtifactType,
)


from openhcs.core.payload.runtime_plane_projection import RuntimePlaneAxis

from openhcs.core.measurements.runtime_measurements import MeasurementScalarLiteral
from openhcs.core.measurements.measurement_declarations import ObjectReferenceFeatureMarker
from openhcs.core.artifacts.plans import ArtifactSpecRef


class DirectParentReferenceFeatureMarker(ObjectReferenceFeatureMarker):
    """Semantic marker for a child's direct parent-object reference."""


@dataclass(frozen=True)
class ObjectRelationshipDeclaration(ArtifactSpecRelation):
    """Authoritative directed relationship semantics for one artifact output."""

    exported_field_names: ClassVar[tuple[str, ...]] = (
        "relationship_type",
        "source_role",
        "target_role",
        "source_object",
        "target_object",
        "producer_module_number",
    )

    def exported_columns(self) -> dict[str, object]:
        """Render the declaration owned by every exported edge row."""
        return dict(
            zip(
                self.exported_field_names,
                (
                    self.relationship_type,
                    self.source_role,
                    self.target_role,
                    self.source.name,
                    self.target.name,
                    self.producer_module_number,
                ),
                strict=True,
            )
        )

    relation_key = "object_relationship_declaration"
    target_plan_type: ClassVar[type[ArtifactPlan]] = ArtifactPlan
    source_artifact_type: ClassVar[type[ArtifactType]] = ObjectLabelsArtifactType
    target: ArtifactSpecRef
    relationship_type: str
    source_role: str
    target_role: str
    source_id_field: str
    target_id_field: str
    producer_module_number: int
    source_runtime_slice_offset: int = 0
    target_runtime_slice_offset: int = 0

    def __post_init__(self) -> None:
        super().__post_init__()
        if self.target.artifact_type is not ObjectLabelsArtifactType:
            raise ValueError(
                "ObjectRelationshipDeclaration target must be object labels, got "
                f"{self.target.artifact_type.value}:{self.target.name}."
            )
        _require_name(self.relationship_type, "relationship_type")
        _require_name(self.source_role, "source_role")
        _require_name(self.target_role, "target_role")
        _require_name(self.source_id_field, "source_id_field")
        _require_name(self.target_id_field, "target_id_field")
        if self.producer_module_number < 1:
            raise ValueError(
                "ObjectRelationshipDeclaration.producer_module_number must be a "
                f"positive integer, got {self.producer_module_number!r}."
            )

    @classmethod
    def parent_child(
        cls,
        *,
        source: ArtifactSpecRef,
        target: ArtifactSpecRef,
        producer_module_number: int,
        relationship_type: str = "parent_child",
        source_runtime_slice_offset: int = 0,
        target_runtime_slice_offset: int = 0,
    ) -> ObjectRelationshipDeclaration:
        """Declare canonical parent-to-child object lineage."""

        return cls(
            source=source,
            target=target,
            relationship_type=relationship_type,
            source_role="parent",
            target_role="child",
            source_id_field="parent_id",
            target_id_field="child_id",
            producer_module_number=producer_module_number,
            source_runtime_slice_offset=source_runtime_slice_offset,
            target_runtime_slice_offset=target_runtime_slice_offset,
        )

    @classmethod
    def from_exported_values(
        cls,
        relationship_type: str,
        source_role: str,
        target_role: str,
        source_object: str,
        target_object: str,
        producer_module_number: object,
    ) -> Self:
        """Restore the complete declared parent/child edge grammar from CSV."""
        source = ArtifactSpec.output(source_object, ObjectLabelsArtifactType).ref()
        target = ArtifactSpec.output(target_object, ObjectLabelsArtifactType).ref()
        module = MeasurementScalarLiteral(producer_module_number).integer_value
        if module is None:
            raise ValueError("Relationship producer module number is required.")
        canonical = cls.parent_child(
            source=source, target=target, producer_module_number=module
        )
        roles = (source_role, target_role)
        canonical_roles = (canonical.source_role, canonical.target_role)
        fields = (canonical.source_id_field, canonical.target_id_field)
        if roles == canonical_roles:
            source_field, target_field = fields
        elif roles == canonical_roles[::-1]:
            target_field, source_field = fields
        else:
            raise ValueError(f"Unsupported exported relationship roles {roles!r}.")
        return cls(
            source=source,
            target=target,
            relationship_type=relationship_type,
            source_role=roles[0],
            target_role=roles[1],
            source_id_field=source_field,
            target_id_field=target_field,
            producer_module_number=module,
        )

    def require_target_spec(self, spec: ArtifactSpec) -> None:
        super().require_target_spec(spec)
        if not issubclass(spec.artifact_type, ObjectLineageArtifactType):
            raise ValueError(
                "ObjectRelationshipDeclaration requires an object-lineage artifact "
                f"target, got {spec.artifact_type.value}:{spec.name}."
            )

    def for_plan_type(
        self,
        plan_type: type[ArtifactPlan],
    ) -> ObjectRelationshipDeclaration:
        """Project endpoint identities with the relationship artifact role."""

        return replace(
            self,
            source=self.source.for_plan_type(plan_type),
            target=self.target.for_plan_type(plan_type),
        )

    def artifact_name(self) -> str:
        """Return the deterministic identity owned by this declaration."""

        return "_".join(
            (
                "module",
                str(self.producer_module_number),
                self.relationship_type,
                self.source.name,
                self.target.name,
                "relationships",
            )
        )

    def dependency_refs(self) -> tuple[ArtifactSpecRef, ...]:
        """Return both object-label endpoints required by this relationship."""

        return (self.source, self.target)

    def projects_parent_child_measurements(self) -> bool:
        """Return whether this declaration contributes Parent/Children rows."""

        return self.source_role == "parent" and self.target_role == "child"

    def endpoint_runtime_slice_indices(
        self,
        payload_slice_index: int,
        slice_count: int,
    ) -> tuple[int | None, int | None]:
        """Project one payload slice onto both declared endpoint slices."""

        source_index = int(payload_slice_index) + self.source_runtime_slice_offset
        target_index = int(payload_slice_index) + self.target_runtime_slice_offset
        return (
            source_index if 0 <= source_index < int(slice_count) else None,
            target_index if 0 <= target_index < int(slice_count) else None,
        )


class DirectedRelationshipPure2DOutputAggregator(Pure2DAuxiliaryOutputAggregator):
    """Aggregate directed relationships over one declared PURE_2D plane axis."""

    value_type = DirectedObjectRelationshipPayload

    def aggregate_values(
        self,
        values: list[Any],
        memory_type: str,
        *,
        plane_axis: type[RuntimePlaneAxis],
    ) -> DirectedObjectRelationshipPayload:
        del memory_type, plane_axis
        return DirectedObjectRelationshipPayload(
            source_ids=tuple(
                source_id for value in values for source_id in value.source_ids
            ),
            target_ids=tuple(
                target_id for value in values for target_id in value.target_ids
            ),
            slice_indices=tuple(
                slice_index
                for slice_index, value in enumerate(values)
                for _target_id in value.target_ids
            ),
            slice_count=len(values),
        )


def _require_name(value: str, field_name: str) -> None:
    if not value:
        raise ValueError(f"{field_name} cannot be empty.")
