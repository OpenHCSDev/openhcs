"""Core nominal runtime object-relationship value payloads."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any, Self

from openhcs._presence import OptionalPresence
from openhcs.core.artifacts.payloads import NamedArtifactPayload
from openhcs.core.payload.runtime_plane_projection import (
    RuntimeSliceCountRuntimeSliceProjectableValue,
    RuntimeSliceIdentityProjectableValue,
    RuntimeSliceIndexedValue,
)
from openhcs.core.source.source_image_provenance import (
    SourceImageProvenance,
    SourceImageProvenanceFields,
)

_EMPTY_SOURCE_PROVENANCE = SourceImageProvenance()


@dataclass(kw_only=True)
class ObjectRelationship(
    SourceImageProvenanceFields,
    RuntimeSliceIndexedValue,
    NamedArtifactPayload,
):
    """Native OpenHCS directed object relationship value."""

    name: str
    declaration: object
    payload: DirectedObjectRelationshipPayload

    @classmethod
    def from_payload(
        cls,
        *,
        name: str,
        declaration: object,
        payload: DirectedObjectRelationshipPayload,
        source_provenance: SourceImageProvenance = _EMPTY_SOURCE_PROVENANCE,
    ) -> Self:
        """Bind one endpoint-neutral payload to its compiled declaration."""

        if not isinstance(payload, DirectedObjectRelationshipPayload):
            raise TypeError(
                "ObjectRelationship.from_payload requires a directed relationship "
                f"payload, got {type(payload).__name__}."
            )
        return cls(
            name=name,
            declaration=declaration,
            payload=payload,
            source_provenance=source_provenance,
        )

    def __post_init__(self, *source_provenance_values: object) -> None:
        self.require_name()
        self.absorb_explicit_source_provenance(source_provenance_values)
        self.normalize_source_provenance_fields()

    def runtime_slice_count(self) -> int | None:
        return self.payload.slice_count

    def project_runtime_slice(self, slice_index: int) -> ObjectRelationship:
        """Return only relationship rows belonging to one runtime slice."""
        source_provenance = self.source_provenance.for_source_plane(slice_index)
        return ObjectRelationship(
            name=self.name,
            declaration=self.declaration,
            payload=self.payload.project_runtime_slice(slice_index),
            source_provenance=source_provenance,
        )

    def relationship_columns(self) -> dict[str, Any]:
        """Return semantic relationship columns without payload provenance."""

        columns = self.declaration.exported_columns()
        columns[self.declaration.source_id_field] = self.payload.source_ids
        columns[self.declaration.target_id_field] = self.payload.target_ids
        if self.payload.slice_indices:
            columns["slice_index"] = self.payload.slice_indices
        if self.payload.slice_count is not None:
            columns["slice_count"] = self.payload.slice_count
        return columns

    def as_table(self) -> dict[str, Any]:
        """Return table-like relationship columns for materialization."""

        table = self.relationship_columns()
        if self.source_path is not None:
            table["source_path"] = self.source_path
        if self.source_component_metadata is not None:
            table["source_component_metadata"] = self.source_component_metadata
        if self.source_image_provenance_planes.has_values:
            table["source_image_provenance_planes"] = (
                self.source_image_provenance_planes
            )
        return table

    def row_mappings(self) -> tuple[Mapping[str, Any], ...]:
        """Return canonical relationship columns expanded into row mappings."""

        table = self.relationship_columns()
        vector_columns = {
            self.declaration.source_id_field: self.payload.source_ids,
            self.declaration.target_id_field: self.payload.target_ids,
        }
        if self.payload.slice_indices:
            vector_columns["slice_index"] = self.payload.slice_indices
        return tuple(
            {
                field_name: (
                    vector_columns[field_name][row_index]
                    if field_name in vector_columns
                    else value
                )
                for field_name, value in table.items()
            }
            for row_index in range(len(self.payload.source_ids))
        )

    def handle_distance_rows(self):
        return self.payload

    def relationship_plane_records(
        self,
        owner: Any,
        label_plane_count: int,
        relationship_name: str,
        record_cls: Any,
    ) -> Any:
        del label_plane_count, relationship_name
        return owner(records=(record_cls(self),))

    def canonical_relationships_for(
        self,
        recorder: Any,
        spec: Any,
        declaration: Any,
    ) -> tuple[ObjectRelationship, ...]:
        del recorder
        if self.declaration != declaration:
            raise ValueError(
                f"Relationship output {spec.ref()!r} payload declaration "
                "differs from its callable artifact relation."
            )
        return (self,)


def _directed_relationship_payload_fields(
    source_ids: Iterable[int],
    target_ids: Iterable[int],
    slice_indices: Iterable[int],
    slice_count: int | None,
    *,
    payload_name: str,
) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...], int | None]:
    """Normalize the shared axis contract for one directed relationship payload."""

    normalized_source_ids = tuple(int(source_id) for source_id in source_ids)
    normalized_target_ids = tuple(int(target_id) for target_id in target_ids)
    if len(normalized_source_ids) != len(normalized_target_ids):
        raise ValueError(
            f"{payload_name} source and target IDs must have equal length, got "
            f"{len(normalized_source_ids)} and {len(normalized_target_ids)}."
        )
    normalized_slice_indices = tuple(int(index) for index in slice_indices)
    if normalized_slice_indices and len(normalized_slice_indices) != len(
        normalized_source_ids
    ):
        raise ValueError(
            f"{payload_name} slice_indices must be empty or match the relationship "
            f"count, got {len(normalized_slice_indices)} for "
            f"{len(normalized_source_ids)} relationships."
        )
    if any(index < 0 for index in normalized_slice_indices):
        raise ValueError(f"{payload_name} slice_indices cannot be negative.")
    normalized_slice_count = next(
        (int(count) for count in OptionalPresence.from_optional(slice_count)),
        None,
    )
    if normalized_slice_count is not None and normalized_slice_count < 0:
        raise ValueError(f"{payload_name} slice_count cannot be negative.")
    if (
        normalized_slice_count is not None
        and normalized_slice_indices
        and max(normalized_slice_indices) >= normalized_slice_count
    ):
        raise ValueError(
            f"{payload_name} slice_indices must be smaller than slice_count "
            f"{normalized_slice_count}."
        )
    return (
        normalized_source_ids,
        normalized_target_ids,
        normalized_slice_indices,
        normalized_slice_count,
    )


@dataclass(frozen=True)
class DirectedObjectRelationshipPayload(
    RuntimeSliceCountRuntimeSliceProjectableValue,
    RuntimeSliceIndexedValue,
    RuntimeSliceIdentityProjectableValue,
):
    """Endpoint-neutral directed object ID pairs awaiting contract binding."""

    source_ids: tuple[int, ...]
    target_ids: tuple[int, ...]
    slice_indices: tuple[int, ...] = ()
    slice_count: int | None = None

    def __post_init__(self) -> None:
        values = _directed_relationship_payload_fields(
            self.source_ids,
            self.target_ids,
            self.slice_indices,
            self.slice_count,
            payload_name=type(self).__name__,
        )
        for field_name, value in zip(
            ("source_ids", "target_ids", "slice_indices", "slice_count"),
            values,
            strict=True,
        ):
            object.__setattr__(self, field_name, value)

    def with_runtime_slice_identity(
        self, *, slice_index: int, slice_count: int
    ) -> DirectedObjectRelationshipPayload:
        return type(self)(
            source_ids=self.source_ids,
            target_ids=self.target_ids,
            slice_indices=tuple(int(slice_index) for _ in self.source_ids),
            slice_count=int(slice_count),
        )

    def with_fallback_slice_pairs(
        self,
        *,
        source_ids: tuple[int, ...],
        target_ids: tuple[int, ...],
        slice_index: int,
    ) -> DirectedObjectRelationshipPayload:
        """Retain this payload if already slice-scoped, else build a slice-scoped replacement."""
        if self.slice_indices or self.slice_count is not None:
            return self
        return type(self)(
            source_ids=source_ids,
            target_ids=target_ids,
            slice_indices=tuple(slice_index for _ in target_ids),
            slice_count=slice_index + 1,
        )

    def runtime_slice_pairs(
        self,
    ) -> tuple[tuple[int, tuple[tuple[int, int], ...]], ...] | None:
        """Return relationship pairs partitioned by their declared runtime slice."""

        if self.slice_count is None:
            return None
        pairs_by_slice: list[list[tuple[int, int]]] = [
            [] for _slice_index in range(self.slice_count)
        ]
        if self.slice_indices:
            for slice_index, source_id, target_id in zip(
                self.slice_indices,
                self.source_ids,
                self.target_ids,
                strict=True,
            ):
                pairs_by_slice[slice_index].append((source_id, target_id))
        elif self.source_ids:
            if self.slice_count != 1:
                raise ValueError(
                    "Multi-slice relationship pairs require explicit slice indices."
                )
            pairs_by_slice[0].extend(zip(self.source_ids, self.target_ids, strict=True))
        return tuple(
            (slice_index, tuple(pairs))
            for slice_index, pairs in enumerate(pairs_by_slice)
        )

    def project_runtime_slice(
        self, slice_index: int
    ) -> DirectedObjectRelationshipPayload:
        if not self.slice_indices:
            if (
                self.slice_count is not None
                and self.slice_count > 1
                and self.source_ids
            ):
                raise ValueError(
                    "Cannot slice a multi-plane DirectedObjectRelationshipPayload "
                    "without slice_indices."
                )
            return self
        pairs = tuple(
            (source_id, target_id)
            for source_id, target_id, relationship_slice_index in zip(
                self.source_ids,
                self.target_ids,
                self.slice_indices,
                strict=True,
            )
            if relationship_slice_index == int(slice_index)
        )
        return type(self)(
            source_ids=tuple(source_id for source_id, _target_id in pairs),
            target_ids=tuple(target_id for _source_id, target_id in pairs),
            slice_count=1,
        )

    def slice_indices_for_label_planes(self, label_plane_count: int) -> tuple[int, ...]:
        """Resolve per-pair label plane indices validated against ``label_plane_count``."""
        relationship_slice_indices = tuple(self.slice_indices)
        if self.slice_count is None:
            if label_plane_count != 1 or relationship_slice_indices:
                raise ValueError(
                    "Relationship records aligned to multiple label planes must declare "
                    "slice_count and slice_indices."
                )
            return tuple(0 for _source_id in self.source_ids)
        if self.slice_count != label_plane_count:
            raise ValueError(
                f"Relationship declares {self.slice_count} slices for "
                f"{label_plane_count} label planes."
            )
        if relationship_slice_indices:
            return relationship_slice_indices
        if self.source_ids and self.slice_count != 1:
            raise ValueError(
                "Non-empty multi-slice relationships require one slice_index per pair."
            )
        return tuple(0 for _source_id in self.source_ids)

    def canonical_relationships_for(
        self,
        recorder: Any,
        spec: Any,
        declaration: Any,
    ) -> tuple[ObjectRelationship, ...]:
        return (
            ObjectRelationship.from_payload(
                name=spec.name,
                declaration=declaration,
                payload=self,
                source_provenance=recorder.source_provenance(),
            ),
        )

