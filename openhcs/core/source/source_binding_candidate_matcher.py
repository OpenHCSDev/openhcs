from __future__ import annotations

from typing import Sequence

from openhcs.core.source.source_binding_roles import MatchedSource
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_matching import source_filters_match
from openhcs.core.source.source_pattern_resolution import (
    SourceCandidatePath,
    SourcePatternResolutionContext,
)


class SourceBindingCandidateMatcher:
    """Match source-binding selectors against candidate source paths."""

    @staticmethod
    def selector_bindings(
        bindings: Sequence[NamedSourceBinding],
    ) -> tuple[NamedSourceBinding, ...]:
        return tuple(
            binding
            for binding in bindings
            if binding.required and binding.requires_selector_resolution
        )

    @classmethod
    def candidate_represents_complete_source_set(
        cls,
        candidate: SourceCandidatePath,
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> bool:
        """Return whether one anchor resolves every required source alias."""

        required_bindings = tuple(binding for binding in bindings if binding.required)
        return bool(required_bindings) and all(
            cls.matches(
                candidate,
                binding=binding,
                source_context=source_context,
            )
            for binding in required_bindings
        )

    @classmethod
    def execution_anchor_bindings(
        cls,
        bindings: Sequence[NamedSourceBinding],
        *,
        source_context: SourcePatternResolutionContext,
    ) -> tuple[NamedSourceBinding, ...]:
        """Return declarations resolvable at the execution-anchor boundary."""

        resolvable_bindings = (
            tuple(binding for binding in bindings if binding.required)
            if source_context.source_projections_by_virtual_path
            else cls.selector_bindings(bindings)
        )
        return tuple(
            binding
            for binding in resolvable_bindings
            if binding.source_set_role is MatchedSource
        )

    @staticmethod
    def matches(
        candidate: SourceCandidatePath,
        *,
        binding: NamedSourceBinding,
        source_context: SourcePatternResolutionContext,
    ) -> bool:
        if not source_context.candidate_matches_source_binding_projection(
            candidate,
            binding,
        ):
            return False
        selector = binding.selector
        if not any(
            source_filters_match(path, selector.filters)
            for path in source_context.candidate_filter_paths(candidate)
        ):
            return False

        if not selector.components and not selector.metadata:
            return True

        return selector.metadata_candidates_match(source_context.candidate_metadata(candidate))

    @classmethod
    def compatible_candidates(
        cls,
        candidates: Sequence[SourceCandidatePath],
        *,
        bindings: Sequence[NamedSourceBinding],
        source_context: SourcePatternResolutionContext,
    ) -> tuple[SourceCandidatePath, ...]:
        projection_candidates = tuple(
            candidate
            for candidate in candidates
            if not bindings
            or any(
                source_context.candidate_matches_source_binding_projection(
                    candidate,
                    binding,
                )
                for binding in bindings
            )
        )
        selector_bindings = cls.selector_bindings(bindings)
        if not selector_bindings:
            return projection_candidates
        return tuple(
            candidate
            for candidate in projection_candidates
            if any(
                cls.matches(
                    candidate,
                    binding=binding,
                    source_context=source_context,
                )
                for binding in selector_bindings
            )
        )
