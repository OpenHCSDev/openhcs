from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import ClassVar

from metaclass_registry import AutoRegisterMeta

from openhcs.core.axes.axis_declarations import Axis
from openhcs.core.axes.component_set import ComponentSet
from openhcs.core.payload.field_spec import FieldSpec
from openhcs.core.source.source_binding_declarations import SourceBindingDeclarationsMixin
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_metadata_filters import (
    MetadataExtractionRule,
    normalize_source_binding_values,
)
from openhcs.core.source.source_selectors import _require_name
from openhcs.core.source.source_spatial_domain import SourceSpatialDomain


@dataclass(frozen=True)
class SourceBindingMatchField:
    """Metadata field from one alias used as a source-set pairing key."""

    alias: str
    """Declared source-binding alias contributing one side of the pairing key."""

    metadata_field: str
    """Metadata field read from that alias when constructing the shared key."""

    def __post_init__(self) -> None:
        _require_name(self.alias, "SourceBindingMatchField.alias")
        _require_name(
            self.metadata_field,
            "SourceBindingMatchField.metadata_field",
        )
        object.__setattr__(self, "alias", str(self.alias))
        object.__setattr__(self, "metadata_field", str(self.metadata_field))


@dataclass(frozen=True)
class SourceBindingMatchDimension:
    """One shared source-set key, expressed as alias-to-metadata-field pairs."""

    fields: tuple[SourceBindingMatchField, ...] = ()
    """One metadata-field declaration for each alias participating in this key."""

    def __post_init__(self) -> None:
        fields = normalize_source_binding_values(
            "SourceBindingMatchDimension.fields",
            self.fields,
            SourceBindingMatchField,
        )
        aliases = tuple(match_field.alias for match_field in fields)
        duplicate = next(
            (alias for index, alias in enumerate(aliases) if alias in aliases[:index]),
            None,
        )
        if duplicate is not None:
            raise ValueError(
                f"SourceBindingMatchDimension contains duplicate alias {duplicate!r}."
            )
        object.__setattr__(self, "fields", fields)

    def field_for_alias(self, alias: str) -> str | None:
        for match_field in self.fields:
            if match_field.alias == alias:
                return match_field.metadata_field
        return None


@dataclass(frozen=True)
class SourceSetPairing(ABC, metaclass=AutoRegisterMeta):
    """How the matched source aliases are paired into logical source sets.

    Each way of pairing is a subclass. ``name`` is its spelling in forms and in
    CellProfiler's NamesAndTypes "Image set matching method" setting.
    """

    __registry_key__ = "name"
    __skip_if_no_key__ = True

    name: ClassVar[str | None] = None

    dimensions: ClassVar[tuple[SourceBindingMatchDimension, ...]] = ()
    """Shared metadata keys pairing the aliases; none when pairing by order."""

    @classmethod
    def keyed_by(
        cls, dimensions: tuple[SourceBindingMatchDimension, ...]
    ) -> SourceSetPairing:
        """This pairing keyed by ``dimensions``; pairing by order takes no keys."""

        return cls()

    @staticmethod
    def named(name: str) -> type[SourceSetPairing]:
        """Return the pairing class spelled ``name`` (case-insensitive)."""

        pairing = SourceSetPairing.__registry__.get(name.strip().casefold())
        if pairing is None:
            raise ValueError(
                f"Unknown source-set pairing {name!r}; expected one of "
                f"{tuple(SourceSetPairing.__registry__)!r}."
            )
        return pairing

    @classmethod
    def handle_names_and_types_match_plan(cls, module, _match_metadata_dimensions) -> SourceSetPairing:
        """Dispatch behavior for _names_and_types_match_plan."""
        metadata_values = tuple((value.strip() for value in module.get_setting_values('Match metadata') if value.strip()))
        dimensions = ()
        if metadata_values:
            if len(metadata_values) != 1:
                raise ValueError('NamesAndTypes Match metadata requires one shared declaration.')
            dimensions = _match_metadata_dimensions(metadata_values[0])
        return PairByMetadata(dimensions=dimensions)


@dataclass(frozen=True)
class PairByOrder(SourceSetPairing):
    """Pair the aliases' sources by their deterministic source order."""

    name = "order"

    @classmethod
    def handle_names_and_types_match_plan(cls, module, _match_metadata_dimensions) -> SourceSetPairing:
        return PairByOrder()


@dataclass(frozen=True)
class PairByMetadata(SourceSetPairing):
    """Pair the aliases' sources by shared metadata keys."""

    name = "metadata"

    dimensions: tuple[SourceBindingMatchDimension, ...] = ()
    """Ordered shared metadata keys; each names one field per alias."""

    @classmethod
    def keyed_by(
        cls, dimensions: tuple[SourceBindingMatchDimension, ...]
    ) -> SourceSetPairing:
        return cls(dimensions=dimensions)

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "dimensions",
            normalize_source_binding_values(
                "PairByMetadata.dimensions",
                self.dimensions,
                SourceBindingMatchDimension,
            ),
        )


@dataclass(frozen=True, kw_only=True)
class _SourceBindingPlanBase(ABC):
    """Shared typed source-binding plan fields across editable and compiled views."""

    bindings: tuple[NamedSourceBinding, ...] = ()
    """Named semantic source bindings available to pipelines and inherited by steps."""

    source_stack_components: tuple[type[Axis], ...] = ()
    """Ordered plate components that form one logical source image stack."""

    source_spatial_domain: SourceSpatialDomain = field(
        default_factory=SourceSpatialDomain
    )
    """Declared intrinsic image dimensions, independent of stack transport."""

    metadata_rules: tuple[MetadataExtractionRule, ...] = ()
    """Regex/metadata extraction rules that add semantic fields for matching sources."""

    match_plan: SourceSetPairing = PairByOrder()
    """How the matched aliases pair into logical source sets."""

    metadata_fields: tuple[FieldSpec, ...] = ()
    """Exact scalar schema for source-literal metadata fields."""

    def _normalize_common_fields(self) -> None:
        metadata_rules = object.__getattribute__(self, "metadata_rules")
        if metadata_rules is not None:
            metadata_rules = tuple(metadata_rules)
            for rule in metadata_rules:
                if not isinstance(rule, MetadataExtractionRule):
                    raise TypeError(
                        f"{type(self).__name__}.metadata_rules must contain "
                        "MetadataExtractionRule values, got "
                        f"{type(rule).__name__}."
                    )
        object.__setattr__(self, "metadata_rules", metadata_rules)

        match_plan = object.__getattribute__(self, "match_plan")
        # None is ObjectState's inherited (unset) value on lazy plans.
        if not isinstance(match_plan, SourceSetPairing | None):
            raise TypeError(
                f"{type(self).__name__}.match_plan must be a SourceSetPairing, "
                f"got {type(match_plan).__name__}."
            )

        metadata_fields = object.__getattribute__(self, "metadata_fields")
        if metadata_fields is not None:
            metadata_fields = FieldSpec.merge_exact(
                (tuple(metadata_fields),),
                context=f"{type(self).__name__}.metadata_fields",
            )
        object.__setattr__(self, "metadata_fields", metadata_fields)

    @property
    def metadata_rule_declarations(self) -> tuple[MetadataExtractionRule, ...]:
        """Metadata rules explicitly declared on this plan."""

        return tuple(self.metadata_rules or ())

    @property
    @abstractmethod
    def has_primary_content(self) -> bool:
        """Whether the subclass-specific binding payload is empty."""


@dataclass(frozen=True)
class CompiledSourceBindingPlan(SourceBindingDeclarationsMixin, _SourceBindingPlanBase):
    """Immutable compile-time source binding plan for one step."""

    def __post_init__(self) -> None:
        bindings = normalize_source_binding_values(
            "CompiledSourceBindingPlan.bindings",
            self.bindings,
            NamedSourceBinding,
        )
        seen_aliases: set[str] = set()
        for binding in bindings:
            if binding.alias in seen_aliases:
                raise ValueError(
                    "CompiledSourceBindingPlan.bindings contains duplicate alias "
                    f"{binding.alias!r}."
                )
            seen_aliases.add(binding.alias)
        object.__setattr__(self, "bindings", bindings)
        object.__setattr__(
            self,
            "source_stack_components",
            ComponentSet.collect(self.source_stack_components).as_tuple(),
        )
        self._normalize_common_fields()

    @property
    def has_primary_content(self) -> bool:
        return bool(self.bindings)

    def for_main_flow_scope(
        self,
        *,
        component: type[Axis] | None,
        group_key: str | None,
    ) -> CompiledSourceBindingPlan:
        """Project implicit main-flow image bindings onto one component group."""

        if not self.has_primary_content:
            return self
        return self if group_key is None else self.for_component_group(component, group_key)

    def select_anchors(
        self,
        pattern_list: Sequence[str],
        policy: SourceBoundAnchorPatternPolicy,
        source_context: SourcePatternResolutionContext,
    ) -> tuple[str, ...]:
        """Anchors ``policy`` selects for these bindings; none when nothing is bound."""

        if not self.bindings:
            return ()
        return tuple(
            policy.select(
                pattern_list,
                bindings=self.bindings,
                source_context=source_context,
            )
        )

    def __reduce__(
        self,
    ) -> tuple[
        object,
        tuple[
            tuple[NamedSourceBinding, ...],
            tuple[MetadataExtractionRule, ...],
            SourceSetPairing,
            tuple[FieldSpec, ...],
            tuple[type[Axis], ...],
            SourceSpatialDomain,
        ],
    ]:
        """Serialize source-binding plan state for multiprocessing."""
        return (
            self.__class__._from_pickled_state,
            (
                self.bindings,
                self.metadata_rules,
                self.match_plan,
                self.metadata_fields,
                self.source_stack_components,
                self.source_spatial_domain,
            ),
        )

    def compiled_plan_for_map(
        self,
        *,
        realized_source_metadata=None,
    ) -> CompiledSourceBindingPlan:
        """An already-compiled source binding plan passes through unchanged."""
        del realized_source_metadata
        return self

    @classmethod
    def _from_pickled_state(
        cls,
        bindings: tuple[NamedSourceBinding, ...],
        metadata_rules: tuple[MetadataExtractionRule, ...],
        match_plan: SourceSetPairing,
        metadata_fields: tuple[FieldSpec, ...],
        source_stack_components: tuple[type[Axis], ...],
        source_spatial_domain: SourceSpatialDomain,
    ) -> CompiledSourceBindingPlan:
        return cls(
            bindings=bindings,
            metadata_rules=metadata_rules,
            match_plan=match_plan,
            metadata_fields=metadata_fields,
            source_stack_components=source_stack_components,
            source_spatial_domain=source_spatial_domain,
        )


@dataclass(frozen=True)
class CompiledSourceUniversePlan:
    """Frozen source-file universe decisions for one compiled step."""

    requires_step_input_selector_resolution: bool = False
    uses_pipeline_start_binding_origin: bool = False

    @classmethod
    def from_source_binding_plan(
        cls,
        source_binding_plan: CompiledSourceBindingPlan,
    ) -> CompiledSourceUniversePlan:
        uses_pipeline_start_binding_origin = (
            source_binding_plan.has_primary_content
            and any(
                binding.origin.handle_from_source_binding_plan()
                for binding in source_binding_plan.bindings
            )
        )
        return cls(
            requires_step_input_selector_resolution=(
                source_binding_plan.requires_step_input_selector_resolution
            ),
            uses_pipeline_start_binding_origin=uses_pipeline_start_binding_origin,
        )
