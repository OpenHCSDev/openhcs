from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass, replace

from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.artifacts.relations import (
    AssembledStackGroupLineageSourceRelation,
    SourceStackLineageSourceRelation,
)
from openhcs.core.artifacts.specs import ArtifactSpec, ArtifactSpecCollection


class MainFlowStackOutputSpec(ArtifactSpec):
    """An output retaining the invocation's source-stack axes and provenance."""

    def bind_main_flow_source(self, sources: ArtifactSpecCollection) -> ArtifactSpec:
        if not sources:
            return self
        if len(sources) != 1:
            raise ValueError(
                f"Output {self.name!r} requires one compiled main-flow source, "
                f"got {sources.names()!r}."
            )
        return self.with_group_scope_relation(
            SourceStackLineageSourceRelation(source=sources[0].ref())
        )


class MainFlowPlaneProjectionOutputSpec(ArtifactSpec):
    """An explicit plane projection from the invocation's assembled image stack."""

    def bind_main_flow_source(self, sources: ArtifactSpecCollection) -> ArtifactSpec:
        if not sources:
            return self
        declared_sources = frozenset(self.group_scope_sources())
        new_relations = tuple(
            AssembledStackGroupLineageSourceRelation(source=source.ref())
            for source in sources
            if source.ref() not in declared_sources
        )
        if not new_relations:
            return self
        return replace(self, relations=(*self.relations, *new_relations))


@dataclass(frozen=True, slots=True)
class ArtifactSpecAccumulator:
    """Ordered merge of artifact specs for one producer or consumer role."""

    role: str
    specs: OrderedDict[ArtifactSpecRef, ArtifactSpec]

    @classmethod
    def empty(cls, role: str) -> ArtifactSpecAccumulator:
        """Create an empty ordered accumulator for an artifact role."""
        return cls(role=role, specs=OrderedDict())

    def add(self, incoming: ArtifactSpec) -> None:
        """Merge an incoming spec into this accumulator."""
        ref = incoming.ref()
        if ref not in self.specs:
            self.specs[ref] = incoming
            return
        self.specs[ref] = self.merge_existing(
            existing=self.specs[ref],
            incoming=incoming,
        )

    def merge_existing(
        self,
        *,
        existing: ArtifactSpec,
        incoming: ArtifactSpec,
    ) -> ArtifactSpec:
        """Merge two declarations for the same exact artifact reference."""
        if existing.ref() != incoming.ref():
            raise ValueError(
                f"Cannot merge distinct {self.role} artifact refs: "
                f"{existing.ref()!r} and {incoming.ref()!r}."
            )
        name = incoming.name
        merged_fields: dict[str, Any] = {}
        for attr, what in (
            ("materialization", "materialization"),
            ("sidecar_role", "sidecar role"),
            ("measurement_feature_owner", "measurement feature owner"),
        ):
            existing_value = getattr(existing, attr)
            incoming_value = getattr(incoming, attr)
            if existing_value is None:
                merged_fields[attr] = incoming_value
            elif incoming_value is not None and incoming_value != existing_value:
                raise ValueError(f"Conflicting {self.role} artifact {what} for '{name}'.")
            else:
                merged_fields[attr] = existing_value
        return replace(
            existing,
            required=existing.required or incoming.required,
            relations=tuple(dict.fromkeys((*existing.relations, *incoming.relations))),
            **merged_fields,
        )
