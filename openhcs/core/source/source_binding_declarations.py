"""Source-binding declaration mixin and group-by key helpers."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import replace
from typing import Self

from openhcs.core.artifacts.plans import ArtifactSpecRef
from openhcs.core.artifacts.specs import ArtifactSpec
from openhcs.core.axes.axis_declarations import Axis, AxisFamily
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.source.source_binding_roles import (
    BroadcastSource,
    MatchedSource,
    PrimaryPlaneRole,
)
from openhcs.core.source.source_bindings import (
    FromPipelineStart,
    NamedSourceBinding,
)
from openhcs.core.source.source_matching import SourceImageSetIdentityPolicy
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.core.source.source_selectors import _coerce_component
from openhcs.core.source.source_spatial_domain import SourceSpatialDomain


class SourceBindingDeclarationsMixin:
    """Shared named-binding view for editable and compiled source plans."""

    bindings: tuple[NamedSourceBinding, ...] | None
    source_stack_components: tuple[type[Axis], ...]
    source_spatial_domain: SourceSpatialDomain

    def image_set_identity_policy(
        self,
        *,
        group_component: type[Axis] | None = None,
    ) -> SourceImageSetIdentityPolicy:
        """Return image-plane membership declared by source and group semantics.

        Equal singleton coordinates across primary bindings constrain the field;
        they do not declare another plane-member axis. Explicit stack/group axes
        still declare membership, even when the current coordinates are equal.
        A single binding has no cross-binding fixed-coordinate witness.
        """

        bindings = self.primary_plane_bindings
        shared_components = frozenset(
            component
            for component in AxisFamily.active().axes
            if len(bindings) > 1
            for values in (
                tuple(binding.component_values(component) for binding in bindings),
            )
            if len(values[0]) == 1 and all(value == values[0] for value in values[1:])
        )
        return SourceImageSetIdentityPolicy(
            frozenset(
                ComponentSet.collect(
                    self.source_stack_components,
                    (
                        selector.component
                        for binding in bindings
                        for selector in (
                            *binding.selector.components,
                            *binding.component_identity,
                        )
                        if selector.component not in shared_components
                    ),
                    (group_component,),
                )
            )
        )

    @property
    def binding_declarations(self) -> tuple[NamedSourceBinding, ...]:
        """Named bindings explicitly declared on this plan."""

        return tuple(self.bindings or ())

    @property
    def matched_source_bindings(self) -> tuple[NamedSourceBinding, ...]:
        """Bindings that determine source-set membership and cardinality."""

        return tuple(
            binding
            for binding in self.binding_declarations
            if binding.source_set_role is MatchedSource
        )

    @property
    def broadcast_source_bindings(self) -> tuple[NamedSourceBinding, ...]:
        """Bindings appended to every assembled source set."""

        return tuple(
            binding
            for binding in self.binding_declarations
            if binding.source_set_role is BroadcastSource
        )

    @property
    def primary_plane_bindings(self) -> tuple[NamedSourceBinding, ...]:
        """Bindings materialized as primary image planes."""

        return tuple(
            binding
            for binding in self.binding_declarations
            if binding.projection_role is PrimaryPlaneRole
        )

    def binding_for_alias(
        self,
        alias: str,
    ) -> NamedSourceBinding | None:
        """Return the declaration for one source alias when present."""
        for binding in self.binding_declarations:
            if binding.alias == alias:
                return binding
        return None

    def binding_for_artifact_ref(
        self,
        ref: ArtifactSpecRef,
    ) -> NamedSourceBinding | None:
        """Return the source declaration for one exact artifact input ref."""
        if not isinstance(ref, ArtifactSpecRef):
            raise TypeError(
                "SourceBindingDeclarationsMixin.binding_for_artifact_ref requires "
                f"an ArtifactSpecRef, got {type(ref).__name__}."
            )
        return next(
            (
                binding
                for binding in self.binding_declarations
                if binding.input_spec().ref() == ref
            ),
            None,
        )

    def declares_artifact_ref(self, ref: ArtifactSpecRef) -> bool:
        """Return whether this plan declares one exact artifact input ref."""
        return self.binding_for_artifact_ref(ref) is not None

    @property
    def primary_plane_aliases(self) -> tuple[str, ...]:
        """Return aliases materialized into the primary source image stack."""
        return tuple(binding.alias for binding in self.primary_plane_bindings)

    @property
    def measurement_source_names(self) -> tuple[str, ...]:
        """Return source qualifiers available to measurement feature names."""
        names = {
            name
            for binding in self.binding_declarations
            for name in binding.measurement_source_names
        }
        return tuple(sorted(names, key=str.lower))

    def requires_step_input_component_stack(
        self,
        components: tuple[type[Axis], ...],
    ) -> bool:
        """Whether any declaration needs component-resolved step input."""
        return any(
            binding.requires_step_input_component_stack(components)
            for binding in self.binding_declarations
        )

    @property
    def requires_pipeline_start_resolution(self) -> bool:
        """Whether any declaration resolves from the pipeline-start universe."""
        return any(
            binding.origin.handle_requires_pipeline_start_resolution()
            for binding in self.binding_declarations
        )

    @property
    def requires_pipeline_start_source_set(self) -> bool:
        """Whether pipeline-start declarations form a multi-member source set."""
        return (
            sum(
                1
                for binding in self.binding_declarations
                if binding.origin is FromPipelineStart
                and binding.source_set_role is MatchedSource
            )
            > 1
        )

    @property
    def requires_step_input_selector_resolution(self) -> bool:
        """Whether step-input declarations need selector-aware matching."""
        return any(
            binding.origin.handle_requires_step_input_selector_resolution(binding)
            for binding in self.binding_declarations
        )

    def bindings_for_component_group(
        self,
        component: type[Axis],
        group_key: str,
    ) -> tuple[NamedSourceBinding, ...]:
        """Return bindings compatible with one typed execution group."""
        normalized_group_key = str(group_key)
        normalized_component = _coerce_component(
            component,
            "SourceBindingDeclarationsMixin.bindings_for_component_group.component",
        )
        matching_bindings = tuple(
            binding
            for binding in self.binding_declarations
            if binding.is_compatible_with_component_group(
                normalized_component, normalized_group_key
            )
        )
        if not matching_bindings:
            raise ValueError(
                f"No source binding declares {normalized_component.name} group {normalized_group_key!r}."
            )
        return matching_bindings

    def requires_cross_group_candidate_resolution(
        self,
        component: type[Axis],
        group_key: str,
    ) -> bool:
        """Return whether this semantic group must search other source groups."""

        if not self.binding_declarations:
            return False
        return any(
            binding.requires_cross_group_candidate_resolution(component, group_key)
            for binding in self.bindings_for_component_group(component, group_key)
        )

    def bindings_for_represented_source_stack(
        self,
        source_image_names: Iterable[str],
        *,
        variable_components: ComponentSet,
    ) -> tuple[NamedSourceBinding, ...]:
        """Return bindings represented directly or across one declared stack."""

        if not isinstance(variable_components, ComponentSet):
            raise TypeError(
                "Source binding stack projection requires a ComponentSet, got "
                f"{type(variable_components).__name__}."
            )
        represented_names = frozenset(str(name) for name in source_image_names)
        represented_bindings = tuple(
            binding
            for binding in self.binding_declarations
            if binding.alias in represented_names
        )

        def belongs_to_represented_stack(binding: NamedSourceBinding) -> bool:
            if binding.alias in represented_names:
                return True
            binding_identity = {
                selector.component: selector.value
                for selector in binding.component_identity
            }
            for represented in represented_bindings:
                represented_identity = {
                    selector.component: selector.value
                    for selector in represented.component_identity
                }
                if binding_identity.keys() != represented_identity.keys():
                    continue
                differing_components = tuple(
                    component
                    for component, value in binding_identity.items()
                    if represented_identity[component] != value
                )
                if differing_components and all(
                    component in variable_components
                    for component in differing_components
                ):
                    return True
            return False

        return tuple(
            binding
            for binding in self.binding_declarations
            if belongs_to_represented_stack(binding)
        )

    def for_represented_source_stack(
        self,
        source_image_names: Iterable[str],
        *,
        variable_components: ComponentSet,
    ) -> Self:
        """Return this plan projected through exact payload source provenance."""

        return replace(
            self,
            bindings=self.bindings_for_represented_source_stack(
                source_image_names,
                variable_components=variable_components,
            ),
        )

    def for_component_group(
        self,
        component: type[Axis],
        group_key: str,
    ) -> Self:
        """Return these declarations scoped to one typed component group."""
        return replace(
            self,
            bindings=self.bindings_for_component_group(component, group_key),
        )

    def for_execution_axis_scope(
        self,
        axis_scope: RuntimeExecutionAxisScope,
    ) -> Self:
        """Project declarations to one typed runtime component coordinate."""

        if not self.has_primary_content or not axis_scope.has_value:
            return self
        component = axis_scope.component
        if component is None:
            raise RuntimeError(
                "A valued runtime execution scope must declare its component."
            )
        return self.for_component_group(
            component,
            axis_scope.require_value_text(),
        )

    def component_group_keys_for_artifact_specs(
        self,
        component: type[Axis],
        specs: Iterable[ArtifactSpec],
        available_artifacts: ArtifactSpecCollection,
        *,
        realized_source_metadata: Iterable[SourceMetadataMapping] | None = None,
    ) -> tuple[str, ...]:
        """Trace artifact group lineage to this plan's component selectors."""

        resolved_component = _coerce_component(
            component,
            "SourceBindingDeclarationsMixin.component_group_keys_for_artifact_specs.component",
        )
        realized_metadata = (
            None
            if realized_source_metadata is None
            else tuple(realized_source_metadata)
        )
        return tuple(
            dict.fromkeys(
                value
                for binding in self.bindings_for_artifact_specs(
                    specs,
                    available_artifacts,
                )
                for value in binding.component_values(
                    resolved_component,
                    realized_source_metadata=realized_metadata,
                )
            )
        )

    def bindings_for_artifact_specs(
        self,
        specs: Iterable[ArtifactSpec],
        available_artifacts: ArtifactSpecCollection,
    ) -> tuple[NamedSourceBinding, ...]:
        """Trace exact artifact group lineage to its source declarations."""

        if not self.binding_declarations:
            return ()

        def source_bindings(
            spec: ArtifactSpec,
            visited: frozenset[ArtifactSpecRef],
        ) -> tuple[NamedSourceBinding, ...]:
            ref = spec.ref()
            if ref in visited:
                return ()
            next_visited = visited | {ref}
            binding = self.binding_for_artifact_ref(ref)
            direct_bindings = (binding,) if binding is not None else ()
            if spec.relations:
                declared_spec = spec
            elif direct_bindings:
                return direct_bindings
            else:
                declared_spec = available_artifacts.by_name_and_artifact_type(
                    spec.name,
                    spec.artifact_type,
                )
                if declared_spec is None:
                    raise ValueError(
                        f"Artifact group lineage references unavailable {ref!r}."
                    )
            relation_bindings: list[NamedSourceBinding] = []
            for source_ref in declared_spec.group_scope_sources():
                source_spec = available_artifacts.by_name_and_artifact_type(
                    source_ref.name,
                    source_ref.artifact_type,
                )
                if (
                    source_spec is None
                    or source_spec.for_plan_type(source_ref.plan_type).ref()
                    != source_ref
                ):
                    raise ValueError(
                        "Artifact group-lineage relation references unavailable "
                        f"source {source_ref!r}."
                    )
                relation_bindings.extend(source_bindings(source_spec, next_visited))
            return tuple(dict.fromkeys((*direct_bindings, *relation_bindings)))

        return self.bindings_for_artifact_refs(
            binding.input_spec().ref()
            for spec in specs
            for binding in source_bindings(spec, frozenset())
        )

    def for_artifact_specs(
        self,
        specs: Iterable[ArtifactSpec],
        available_artifacts: ArtifactSpecCollection,
    ) -> Self:
        """Project these declarations through exact artifact lineage."""

        return replace(
            self,
            bindings=self.bindings_for_artifact_specs(
                specs,
                available_artifacts,
            ),
        )

    def runtime_variable_components_for_artifact_specs(
        self,
        specs: Iterable[ArtifactSpec],
        available_artifacts: ArtifactSpecCollection,
        consumer_variable_components: ComponentSet,
    ) -> ComponentSet | None:
        """Return source axes visible to a consumer, or None without lineage."""

        if not isinstance(consumer_variable_components, ComponentSet):
            raise TypeError(
                "Source binding runtime variable components require a ComponentSet."
            )
        bindings = self.bindings_for_artifact_specs(specs, available_artifacts)
        if not bindings:
            return None

        fixed_components = ComponentSet(
            tuple(
                component
                for component in consumer_variable_components
                for binding_values in (
                    tuple(binding.component_values(component) for binding in bindings),
                )
                if all(len(values) == 1 for values in binding_values)
                and len({values[0] for values in binding_values}) == 1
            )
        )
        return consumer_variable_components.excluding(fixed_components)

    def bindings_for_artifact_refs(
        self,
        artifact_refs: Iterable[ArtifactSpecRef],
    ) -> tuple[NamedSourceBinding, ...]:
        """Return bindings whose exact input refs are selected."""
        refs = frozenset(artifact_refs)
        if any(False for ref in refs):
            raise TypeError(
                "SourceBindingDeclarationsMixin.bindings_for_artifact_refs "
                "requires ArtifactSpecRef values."
            )
        return tuple(
            binding
            for binding in self.binding_declarations
            if binding.input_spec().ref() in refs
        )

    def for_artifact_refs(
        self,
        artifact_refs: Iterable[ArtifactSpecRef],
    ) -> Self:
        """Return this source-binding config scoped to exact artifact refs."""
        return replace(
            self,
            bindings=self.bindings_for_artifact_refs(artifact_refs),
        )


def source_binding_group_keys_for_group_by(
    source_bindings: SourceBindingDeclarationsMixin,
    group_by: type[GroupingDeclaration],
    *,
    realized_source_metadata: Iterable[SourceMetadataMapping] | None = None,
) -> tuple[str, ...]:
    """Return ordered binding component values for the grouping component."""

    if not isinstance(source_bindings, SourceBindingDeclarationsMixin):
        raise TypeError(
            "source_binding_group_keys_for_group_by requires "
            f"SourceBindingDeclarationsMixin, got {type(source_bindings).__name__}."
        )
    grouping_axes = group_by.grouping_axes()
    if not grouping_axes:
        return ()
    (component,) = grouping_axes
    realized_metadata = (
        None if realized_source_metadata is None else tuple(realized_source_metadata)
    )
    return tuple(
        dict.fromkeys(
            value
            for binding in source_bindings.primary_plane_bindings
            for value in binding.component_values(
                component,
                realized_source_metadata=realized_metadata,
            )
        )
    )
