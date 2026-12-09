"""Matched source-binding image sets and source identity resolution context."""

from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType
from typing import Mapping, Sequence

from openhcs.core.source.source_binding_candidate_matcher import SourceBindingCandidateMatcher
from openhcs.core.source.source_binding_plans import SourceSetPairing
from openhcs.core.source.source_binding_roles import MatchedSource
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_image_identity import SourceImageIdentity
from openhcs.core.source.source_image_provenance import SourceImageProvenance
from openhcs.core.source.source_matching import (
    SourceImageSetIdentity,
    SourceImageSetIdentityCompatibility,
    SourceImageSetIdentityPolicy,
    semantic_source_metadata_value,
)
from openhcs.core.source.source_metadata_records import SourceMetadataRecord
from openhcs.core.source.source_path_identity import source_path_identity_key
from openhcs.core.source.source_pattern_resolution import (
    DeclaredSourceMetadataRecord,
    SourceCandidatePath,
    SourcePatternResolutionContext,
)


class SourceIdentityResolutionContext(SourcePatternResolutionContext):
    """Resolve exact provenance identities through declared source paths and metadata."""

    __slots__ = ()

    def _candidate_matches_source_identity(
        self,
        candidate: SourceCandidatePath,
        source_identity: SourceImageIdentity,
    ) -> bool:
        """Return whether one candidate has the exact declared source identity."""

        if not source_identity.addressable:
            return False
        return source_identity.for_source_identity_candidate_matches_source_identity(candidate, self)

    def _identity_paths_for_candidate(
        self,
        candidate: SourceCandidatePath,
    ) -> tuple[str, ...]:
        return (
            self.source_path_for(candidate),
            *self.runtime_paths_for_candidate(candidate),
        )

    def matching_candidates_for_source_identities(
        self,
        identities: Sequence[SourceImageIdentity],
        candidates: Sequence[SourceCandidatePath],
    ) -> tuple[tuple[SourceCandidatePath, ...], ...]:
        """Resolve a batch without rescanning unrelated paths for each identity."""

        if self.resolution_snapshot is not None:
            return self.resolution_snapshot.matching_candidates_for_source_identities(
                identities, candidates,
            )

        candidates = self.declared_positions_for_candidates(candidates)
        candidates_by_path: dict[str, list[SourceCandidatePath]] = {}
        for candidate in candidates:
            path_keys = dict.fromkeys(
                source_path_identity_key(path)
                for path in self._identity_paths_for_candidate(candidate)
            )
            for path_key in path_keys:
                candidates_by_path.setdefault(path_key, []).append(candidate)
        matches_by_identity: list[tuple[SourceCandidatePath, ...]] = []
        for identity in identities:
            identity_path = identity.path
            identity_candidates = (
                candidates
                if identity_path is None
                else candidates_by_path.get(source_path_identity_key(identity_path), ())
            )
            matches_by_identity.append(
                tuple(
                    candidate
                    for candidate in identity_candidates
                    if self._candidate_matches_source_identity(candidate, identity)
                )
            )
        return tuple(matches_by_identity)


@dataclass(frozen=True, kw_only=True)
class SourceBindingMatchedImageSet(SourceIdentityResolutionContext):
    """Resolve all declared source aliases for one matched image-set anchor."""

    bindings: tuple[NamedSourceBinding, ...]
    match_plan: SourceSetPairing
    identity_policy: SourceImageSetIdentityPolicy

    @property
    def matched_bindings(self) -> tuple[NamedSourceBinding, ...]:
        """Return declarations that determine source-set cardinality."""

        return tuple(
            binding
            for binding in self.bindings
            if binding.source_set_role is MatchedSource
        )

    @classmethod
    def from_plan(
        cls,
        *,
        bindings: Sequence[NamedSourceBinding],
        match_plan: SourceSetPairing,
        source_context: SourcePatternResolutionContext,
        identity_policy: SourceImageSetIdentityPolicy,
    ) -> SourceBindingMatchedImageSet:
        return cls(
            parser=source_context.parser,
            source_paths_by_virtual_path=source_context.source_paths_by_virtual_path,
            source_metadata_by_path=source_context.source_metadata_by_path,
            metadata_rules=source_context.metadata_rules,
            source_projections_by_virtual_path=(
                source_context.source_projections_by_virtual_path
            ),
            resolution_snapshot=source_context.resolution_snapshot,
            bindings=tuple(bindings),
            match_plan=match_plan,
            identity_policy=identity_policy,
        )

    def expand(
        self,
        anchors: Sequence[SourceCandidatePath],
        *,
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        """Return source files for every alias in each selected image-set anchor."""
        selector_bindings = SourceBindingCandidateMatcher.selector_bindings(
            self.matched_bindings
        )
        resolution_bindings = (
            self.matched_bindings
            if self.source_projections_by_virtual_path
            else selector_bindings
        )
        if len(resolution_bindings) == 1:
            return self._expand_single_alias(
                anchors,
                binding=resolution_bindings[0],
                source_universe=source_universe,
            )
        if not self.match_plan.dimensions:
            selected = self._complete_alias_set(anchors, resolution_bindings)
            if selected is not None:
                return selected
            if not resolution_bindings:
                # No alias selects files: the candidate matcher keeps every anchor.
                return SourceBindingCandidateMatcher.compatible_candidates(
                    anchors, bindings=(), source_context=self,
                )
            return tuple(
                dict.fromkeys(
                    candidate
                    for binding in resolution_bindings
                    for candidate in self._expand_single_alias(
                        anchors,
                        binding=binding,
                        source_universe=source_universe,
                    )
                )
            )

        selected_anchor_candidates = self._complete_alias_set(
            anchors, resolution_bindings
        )
        if selected_anchor_candidates is not None:
            return selected_anchor_candidates

        expanded: list[SourceCandidatePath] = []
        for anchor in anchors:
            anchor_binding = self._matching_binding(
                anchor,
                selector_bindings=resolution_bindings,
            )
            if anchor_binding is None:
                continue
            expanded.extend(
                self._expand_anchor(
                    anchor,
                    anchor_binding=anchor_binding,
                    selector_bindings=resolution_bindings,
                    source_universe=source_universe,
                )
            )
        if not expanded:
            return SourceBindingCandidateMatcher.compatible_candidates(
                anchors,
                bindings=resolution_bindings,
                source_context=self,
            )
        return tuple(dict.fromkeys(expanded))

    def members_for_binding(
        self,
        binding: NamedSourceBinding,
        *,
        anchor_provenance: SourceImageProvenance,
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        """Resolve one binding's exact members in the current source image sets."""

        if binding not in self.bindings:
            raise ValueError(
                f"Source binding {binding.alias!r} is not declared by this image set."
            )
        anchor_identities = anchor_provenance.represented_source_identities
        if not anchor_identities:
            raise ValueError(
                "Exact source-binding membership requires addressable runtime "
                "provenance."
            )
        candidates = SourceBindingCandidateMatcher.compatible_candidates(
            source_universe,
            bindings=(binding,),
            source_context=self,
        )
        if not candidates:
            return ()
        declared_candidates = tuple(
            dict.fromkeys((*self.source_paths_by_virtual_path, *source_universe))
        )
        anchors: list[SourceCandidatePath] = []
        matches_by_identity = self.matching_candidates_for_source_identities(
            anchor_identities,
            declared_candidates,
        )
        for anchor_identity, matches in zip(anchor_identities, matches_by_identity):
            if len(matches) != 1:
                raise ValueError(
                    "Source binding requires one exact declared source-set position "
                    f"for runtime provenance {anchor_identity.identity!r}, got "
                    f"{matches!r}."
                )
            anchors.append(matches[0])
        return self._expand_single_alias(
            tuple(dict.fromkeys(anchors)),
            binding=binding,
            source_universe=source_universe,
            compatible_source_candidates=candidates,
        )

    def _expand_single_alias(
        self,
        anchors: Sequence[SourceCandidatePath],
        *,
        binding: NamedSourceBinding,
        source_universe: Sequence[SourceCandidatePath],
        compatible_source_candidates: Sequence[SourceCandidatePath] | None = None,
    ) -> tuple[SourceCandidatePath, ...]:
        compatible_anchors = SourceBindingCandidateMatcher.compatible_candidates(
            anchors,
            bindings=(binding,),
            source_context=self,
        )
        if compatible_anchors:
            return compatible_anchors
        if not source_universe:
            return ()

        anchor_identities = frozenset(
            self._source_image_set_identity(anchor) for anchor in anchors
        )
        if compatible_source_candidates is None:
            compatible_source_candidates = (
                SourceBindingCandidateMatcher.compatible_candidates(
                    source_universe,
                    bindings=(binding,),
                    source_context=self,
                )
            )
        return tuple(
            candidate
            for candidate in compatible_source_candidates
            if SourceImageSetIdentityCompatibility.any_match(
                frozenset((self._source_image_set_identity(candidate),)),
                anchor_identities,
            )
        )

    def _source_image_set_identity(
        self,
        candidate: SourceCandidatePath,
    ) -> SourceImageSetIdentity:
        metadata_candidates = self.candidate_metadata(candidate)
        metadata = (
            metadata_candidates.values[0]
            if metadata_candidates.values
            else DeclaredSourceMetadataRecord(())
        )
        return SourceImageSetIdentity.from_metadata(
            metadata,
            fallback_source_path=self.source_path_for(candidate),
            policy=self.identity_policy,
        )

    def _expand_anchor(
        self,
        anchor: SourceCandidatePath,
        *,
        anchor_binding: NamedSourceBinding,
        selector_bindings: tuple[NamedSourceBinding, ...],
        source_universe: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        anchor_metadata = self.candidate_metadata(anchor).first_required(anchor)
        anchor_values = self._dimension_values(
            anchor_metadata,
            anchor_binding,
            allow_missing=self.has_virtual_source_workspace,
        )
        if anchor_values is None:
            return tuple(
                dict.fromkeys(
                    candidate
                    for binding in selector_bindings
                    for candidate in self._expand_single_alias(
                        (anchor,),
                        binding=binding,
                        source_universe=source_universe,
                    )
                )
            )
        if not anchor_values:
            raise ValueError(
                "Matched source image-set anchor lacks metadata declared by the "
                f"match plan: {anchor!s}."
            )

        selected: list[SourceCandidatePath] = []
        for binding in selector_bindings:
            matches = tuple(
                candidate
                for candidate in source_universe
                if self._candidate_matches_anchor_set(
                    candidate,
                    binding=binding,
                    anchor_values=anchor_values,
                )
            )
            if len(matches) != 1:
                raise ValueError(
                    "Matched source image set expected exactly one candidate for "
                    f"alias {binding.alias!r} anchored by {anchor!s}, got "
                    f"{len(matches)}."
                )
            selected.append(matches[0])
        return tuple(selected)

    def _complete_alias_set(
        self,
        candidates: Sequence[SourceCandidatePath],
        selector_bindings: tuple[NamedSourceBinding, ...],
    ) -> tuple[SourceCandidatePath, ...] | None:
        if not selector_bindings:
            return None
        selected: list[SourceCandidatePath] = []
        for binding in selector_bindings:
            matches = tuple(
                candidate
                for candidate in candidates
                if SourceBindingCandidateMatcher.matches(
                    candidate,
                    binding=binding,
                    source_context=self,
                )
            )
            if len(matches) != 1:
                return None
            selected.append(matches[0])
        return tuple(dict.fromkeys(selected))

    def _matching_binding(
        self,
        candidate: SourceCandidatePath,
        *,
        selector_bindings: tuple[NamedSourceBinding, ...],
    ) -> NamedSourceBinding | None:
        matches = tuple(
            binding
            for binding in selector_bindings
            if SourceBindingCandidateMatcher.matches(
                candidate,
                binding=binding,
                source_context=self,
            )
        )
        if not matches:
            return None
        if len(matches) != 1:
            raise ValueError(
                "Matched source image-set anchor must resolve to exactly one "
                f"source alias, got {len(matches)} for {candidate!s}."
            )
        return matches[0]

    def _candidate_matches_anchor_set(
        self,
        candidate: SourceCandidatePath,
        *,
        binding: NamedSourceBinding,
        anchor_values: Mapping[int, str],
    ) -> bool:
        if not SourceBindingCandidateMatcher.matches(
            candidate,
            binding=binding,
            source_context=self,
        ):
            return False
        metadata = self.candidate_metadata(candidate).first_required(candidate)
        candidate_values = self._dimension_values(
            metadata,
            binding,
            allow_missing=self.has_virtual_source_workspace,
        )
        if candidate_values is None:
            return False
        if not candidate_values:
            raise ValueError(
                f"Source alias {binding.alias!r} has no match-plan dimensions."
            )
        return all(
            anchor_values.get(dimension_index) == value
            for dimension_index, value in candidate_values.items()
        )

    def _dimension_values(
        self,
        metadata: SourceMetadataRecord,
        binding: NamedSourceBinding,
        *,
        allow_missing: bool = False,
    ) -> Mapping[int, str] | None:
        values: dict[int, str] = {}
        for dimension_index, dimension in enumerate(self.match_plan.dimensions):
            field = dimension.field_for_alias(binding.alias)
            if field is None:
                continue
            value = semantic_source_metadata_value(metadata, field)
            if value is None:
                if allow_missing:
                    return None
                raise ValueError(
                    "Source binding match plan could not read metadata field "
                    f"{field!r} for alias {binding.alias!r}."
                )
            values[dimension_index] = str(value)
        return MappingProxyType(values)
