"""Shared source-binding candidate selection for planning and runtime."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass
from typing import Sequence


from openhcs.core.registry import NominalTypeKeyedRegistry
from openhcs.core.source.source_binding_candidate_matcher import SourceBindingCandidateMatcher
from openhcs.core.source.source_binding_plans import (
    PairByMetadata,
    PairByOrder,
    SourceSetPairing,
)
from openhcs.core.source.source_pattern_resolution import (
    SourceCandidatePath,
    SourcePatternResolutionContext,
)
from openhcs.core.source.source_matching import source_metadata_value
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_metadata import SourceMetadataMapping


@dataclass(frozen=True)
class SourceAnchorPatternSelection:
    """Resolved source-compatible anchors plus the authority that owns them."""

    patterns: tuple[SourceCandidatePath, ...]
    reason: str

    @classmethod
    def selected(
        cls,
        patterns: Sequence[SourceCandidatePath],
        *,
        reason: str = "source selectors resolved at anchor boundary",
    ) -> SourceAnchorPatternSelection:
        return cls(patterns=tuple(patterns), reason=reason)

    @classmethod
    def deferred_to_runtime(
        cls,
        patterns: Sequence[SourceCandidatePath],
        *,
        reason: str,
    ) -> SourceAnchorPatternSelection:
        return cls(patterns=tuple(patterns), reason=reason)


@dataclass(frozen=True)
class SourceWorkspaceAnchorNarrowing:
    """Contract for partial anchors materialized from a virtual source workspace."""

    source_context: SourcePatternResolutionContext
    compatible_count: int
    alias_count: int

    def allows_runtime_completion(self) -> bool:
        return (
            self.source_context.has_virtual_source_workspace
            and 0 < self.compatible_count < self.alias_count
        )


@dataclass(frozen=True)
class SourceBindingMatchResolution:
    """Alias match result for one source-bound anchor pattern."""

    binding: NamedSourceBinding | None
    """The one matching binding; none when resolution is deferred to runtime."""
    reason: str

    @classmethod
    def matched(
        cls,
        binding: NamedSourceBinding,
    ) -> SourceBindingMatchResolution:
        return cls(
            binding=binding,
            reason="exactly one selector binding matched the anchor",
        )

    @classmethod
    def deferred_to_runtime(
        cls,
        *,
        reason: str,
    ) -> SourceBindingMatchResolution:
        return cls(
            binding=None,
            reason=reason,
        )

    def require_binding(self) -> NamedSourceBinding:
        if self.binding is None:
            raise RuntimeError(
                f"Source binding resolution was deferred to runtime: {self.reason}."
            )
        return self.binding

    def metadata_image_set_key(
        self,
        selector: object,
        metadata: object,
        *,
        allow_missing: bool,
    ) -> object | None:
        """Resolve the image-set key when statically bound, else return ``None``."""
        if self.binding is None:
            return None
        return selector._metadata_image_set_key(
            metadata, binding=self.binding, allow_missing=allow_missing
        )


class SourceBoundAnchorPatternPolicy(
    NominalTypeKeyedRegistry, registry_family=True
):
    """Choose execution anchors from source-bound inputs by the declared pairing."""

    def __init__(self, match_plan: SourceSetPairing) -> None:
        self._match_plan = match_plan

    @classmethod
    def for_plan(
        cls,
        plan: CompiledSourceBindingPlan,
    ) -> SourceBoundAnchorPatternPolicy:
        policy_types = cls.strategy_types_for_nominal_value(plan.match_plan)
        if not policy_types:
            raise TypeError(
                "No source-bound anchor policy is registered for "
                f"{type(plan.match_plan).__name__}."
            )
        return policy_types[0](plan.match_plan)

    @abstractmethod
    def select(
        self,
        pattern_list: Sequence[SourceCandidatePath],
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> list[SourceCandidatePath]:
        """Return source-compatible anchor patterns for one execution group."""

    def _source_compatible_anchor_selection(
        self,
        pattern_list: Sequence[SourceCandidatePath],
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> SourceAnchorPatternSelection:
        anchor_bindings = self._anchor_bindings(
            bindings,
            source_context=source_context,
        )
        if not anchor_bindings:
            return SourceAnchorPatternSelection.selected(
                pattern_list,
                reason="no selector bindings participate in execution anchoring",
            )

        compatible = [
            pattern
            for pattern in pattern_list
            if any(
                self._pattern_matches_source_binding(
                    pattern,
                    binding=binding,
                    source_context=source_context,
                )
                for binding in anchor_bindings
            )
        ]
        if compatible:
            return SourceAnchorPatternSelection.selected(compatible)
        if self._metadata_selector_fields_are_unavailable(
            pattern_list,
            bindings=anchor_bindings,
            source_context=source_context,
        ):
            return SourceAnchorPatternSelection.deferred_to_runtime(
                pattern_list,
                reason=(
                    "selector metadata fields are unavailable at the execution "
                    "anchor boundary"
                ),
            )
        if self._file_selector_paths_are_unavailable(
            bindings=anchor_bindings,
            source_context=source_context,
        ):
            return SourceAnchorPatternSelection.deferred_to_runtime(
                pattern_list,
                reason=(
                    "selector file paths are unavailable at the execution "
                    "anchor boundary"
                ),
            )
        return SourceAnchorPatternSelection.selected(
            (),
            reason="source selectors resolved no compatible anchor patterns",
        )

    @staticmethod
    def _metadata_selector_fields_are_unavailable(
        pattern_list: Sequence[SourceCandidatePath],
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> bool:
        metadata_fields = tuple(
            selector.field
            for binding in bindings
            for selector in binding.selector.metadata
        )
        return bool(metadata_fields) and not any(
            source_context.has_metadata_field(pattern_list, field)
            for field in metadata_fields
        )

    @staticmethod
    def _file_selector_paths_are_unavailable(
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> bool:
        return not source_context.has_virtual_source_workspace and any(
            binding.selector.filters for binding in bindings
        )

    @staticmethod
    def _selector_bindings(
        bindings: Sequence[NamedSourceBinding],
    ) -> tuple[NamedSourceBinding, ...]:
        return SourceBindingCandidateMatcher.selector_bindings(bindings)

    @staticmethod
    def _anchor_bindings(
        bindings: Sequence[NamedSourceBinding],
        *,
        source_context: SourcePatternResolutionContext,
    ) -> tuple[NamedSourceBinding, ...]:
        return SourceBindingCandidateMatcher.execution_anchor_bindings(
            bindings,
            source_context=source_context,
        )

    @staticmethod
    def _pattern_matches_source_binding(
        pattern: SourceCandidatePath,
        *,
        binding: NamedSourceBinding,
        source_context: SourcePatternResolutionContext,
    ) -> bool:
        return SourceBindingCandidateMatcher.matches(
            pattern,
            binding=binding,
            source_context=source_context,
        )


class MatchedImageSetAnchorPatternPolicy(SourceBoundAnchorPatternPolicy):
    """Collapse multi-alias source anchors to one representative per image set."""

    def select(
        self,
        pattern_list: Sequence[SourceCandidatePath],
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> list[SourceCandidatePath]:
        selection = self._source_compatible_anchor_selection(
            pattern_list,
            bindings=bindings,
            source_context=source_context,
        )
        compatible = list(selection.patterns)
        anchor_bindings = self._anchor_bindings(
            bindings,
            source_context=source_context,
        )
        if len(anchor_bindings) < 2:
            return compatible

        complete_source_set_anchors = tuple(
            pattern
            for pattern in compatible
            if SourceBindingCandidateMatcher.candidate_represents_complete_source_set(
                pattern,
                bindings=anchor_bindings,
                source_context=source_context,
            )
        )
        if complete_source_set_anchors:
            if len(complete_source_set_anchors) != len(compatible):
                raise ValueError(
                    "Matched source binding anchors mix complete source-set "
                    "templates with individual source-alias candidates."
                )
            return list(complete_source_set_anchors)

        return self._deduplicate_matched_image_sets(
            compatible,
            selector_bindings=anchor_bindings,
            source_context=source_context,
        )

    @abstractmethod
    def _deduplicate_matched_image_sets(
        self,
        compatible: Sequence[SourceCandidatePath],
        *,
        selector_bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> list[SourceCandidatePath]:
        """Return one execution anchor per matched image set."""


class OrderMatchedImageSetAnchorPatternPolicy(MatchedImageSetAnchorPatternPolicy):
    """Source aliases are paired by order within one logical image set."""

    value_type = PairByOrder

    def _deduplicate_matched_image_sets(
        self,
        compatible: Sequence[SourceCandidatePath],
        *,
        selector_bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> list[SourceCandidatePath]:
        alias_count = len(selector_bindings)
        if len(compatible) % alias_count:
            if SourceWorkspaceAnchorNarrowing(
                source_context=source_context,
                compatible_count=len(compatible),
                alias_count=alias_count,
            ).allows_runtime_completion():
                return list(compatible)
            raise ValueError(
                "ORDER source binding produced an incomplete image set: "
                f"{len(compatible)} source anchors for {alias_count} aliases."
            )
        return [
            pattern
            for index, pattern in enumerate(compatible)
            if index % alias_count == 0
        ]


class MetadataMatchedImageSetAnchorPatternPolicy(MatchedImageSetAnchorPatternPolicy):
    """Source aliases are paired by declared metadata dimensions."""

    value_type = PairByMetadata

    def _deduplicate_matched_image_sets(
        self,
        compatible: Sequence[SourceCandidatePath],
        *,
        selector_bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> list[SourceCandidatePath]:
        if not self._match_plan.dimensions:
            raise ValueError(
                "METADATA source binding requires explicit match dimensions "
                "to collapse source-bound execution anchors."
            )

        deduplicated: list[SourceCandidatePath] = []
        seen: set[tuple[str, ...]] = set()
        for pattern in compatible:
            metadata = source_context.candidate_metadata(pattern).first_required(
                pattern
            )
            binding = self._matching_binding(
                pattern,
                selector_bindings=selector_bindings,
                source_context=source_context,
            )
            key = binding.metadata_image_set_key(
                self,
                metadata,
                allow_missing=source_context.has_virtual_source_workspace,
            )
            if key is None:
                return list(compatible)
            if key in seen:
                continue
            seen.add(key)
            deduplicated.append(pattern)
        return deduplicated

    def _matching_binding(
        self,
        pattern: SourceCandidatePath,
        *,
        selector_bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> SourceBindingMatchResolution:
        matches = tuple(
            binding
            for binding in selector_bindings
            if self._pattern_matches_source_binding(
                pattern,
                binding=binding,
                source_context=source_context,
            )
        )
        if len(matches) > 1 and source_context.has_virtual_source_workspace:
            return SourceBindingMatchResolution.matched(matches[0])
        if len(matches) == 0 and source_context.has_virtual_source_workspace:
            return SourceBindingMatchResolution.deferred_to_runtime(
                reason=(
                    "virtual source workspace did not expose enough selector "
                    "metadata to bind this anchor to one alias"
                )
            )
        if len(matches) != 1:
            raise ValueError(
                "METADATA source binding expected exactly one alias match for "
                f"{pattern!s}, got {len(matches)}."
            )
        return SourceBindingMatchResolution.matched(matches[0])

    def _metadata_image_set_key(
        self,
        metadata: SourceMetadataMapping,
        *,
        binding: NamedSourceBinding,
        allow_missing: bool = False,
    ) -> tuple[str, ...] | None:
        values: list[str] = []
        for dimension in self._match_plan.dimensions:
            field = dimension.field_for_alias(binding.alias)
            if field is None:
                raise ValueError(
                    "METADATA source binding dimension is missing alias "
                    f"{binding.alias!r}."
                )
            value = source_metadata_value(metadata, field)
            if value is None:
                if allow_missing:
                    return None
                raise ValueError(
                    "METADATA source binding could not read match field "
                    f"{field!r} for alias {binding.alias!r}."
                )
            values.append(value)
        return tuple(values)
