"""Shared source-binding candidate selection for planning and runtime."""

from __future__ import annotations

from abc import abstractmethod
from dataclasses import dataclass, field, replace
from functools import lru_cache
from pathlib import Path
from types import MappingProxyType
from typing import Mapping, Sequence

from openhcs._registry import NominalTypeKeyedRegistry

from openhcs.core.source.source_binding_plans import (
    PairByMetadata,
    PairByOrder,
    SourceSetPairing,
)
from openhcs.core.source.source_metadata_filters import MetadataExtractionRule
from openhcs.core.util.path_pattern_matching import PathPatternTemplateMatcher
from openhcs.core.source.source_bindings import MatchedSource
from openhcs.core.source.source_metadata import SourceMetadataFields, SourceMetadataRecord
from openhcs.core.source.source_matching import (
    merge_source_metadata,
    metadata_from_rules,
    source_filters_match,
    source_metadata_value,
)
from openhcs.core.source.source_path_identity import (
    source_path_identity,
    source_path_identity_key,
    source_path_posix,
)
from openhcs.core.dataset_sources.interfaces import FilenameParser
from openhcs.core.source.source_bindings import NamedSourceBinding
from openhcs.core.source.source_metadata import SourceMetadataMapping
from openhcs.core.source.source_projection import SourceProjection
from openhcs.core.source.source_workspace_projection import VirtualWorkspaceSourceProjection


SourceCandidatePath = str


@lru_cache(maxsize=65536)
def _cached_source_candidate_pattern_keys(pattern_path: str) -> tuple[str, ...]:
    """Return candidate source path spellings used for selector matching."""

    return tuple(
        dict.fromkeys(
            (pattern_path, source_path_posix(pattern_path), Path(pattern_path).name)
        )
    )


@dataclass(frozen=True, eq=False)
class DeclaredSourceMetadataRecord(SourceMetadataRecord):
    """Live declared metadata that still requires path-specific fallbacks."""

    @classmethod
    def from_mapping(
        cls, metadata: SourceMetadataMapping
    ) -> DeclaredSourceMetadataRecord:
        return cls(tuple((str(key), value) for key, value in metadata.items()))

    def resolve(
        self,
        path: str,
        parser: FilenameParser,
        metadata_rules: tuple[MetadataExtractionRule, ...],
    ) -> SourceMetadataRecord | None:
        """Fill parser and extraction-rule fields absent from declarations."""
        metadata: dict[str, SourceMetadataValue] = {}
        merge_source_metadata(metadata, self, path=path)
        parsed_metadata = parser.parse_filename(path)
        if parsed_metadata is not None:
            merge_source_metadata(
                metadata,
                {
                    key: value
                    for key, value in parsed_metadata.wire_mapping().items()
                    if key not in metadata
                },
                path=path,
            )
        rule_metadata = metadata_from_rules(path, metadata_rules)
        if rule_metadata:
            merge_source_metadata(
                metadata,
                {
                    key: value
                    for key, value in rule_metadata.items()
                    if key not in metadata
                },
                path=path,
            )
        return self.from_mapping(metadata) if metadata else None


@dataclass(frozen=True)
class SourceMetadataCandidates:
    """Candidate metadata records resolved for one source-binding pattern."""

    values: tuple[SourceMetadataRecord, ...]

    def __iter__(self):
        return iter(self.values)

    def __bool__(self) -> bool:
        return bool(self.values)

    def first_required(self, pattern: SourceCandidatePath) -> SourceMetadataRecord:
        if self.values:
            return self.values[0]
        raise ValueError(
            "Source binding metadata resolution found no parser-readable metadata "
            f"for candidate {pattern!s}."
        )


@dataclass(frozen=True)
class SourceCandidatePathResolution:
    """Virtual and mapped-source path views for one source-binding candidate."""

    pattern_keys: tuple[str, ...]
    virtual_paths: tuple[str, ...]
    mapped_source_paths: tuple[str, ...]

    def metadata_paths(self) -> tuple[str, ...]:
        if self.virtual_paths:
            return tuple(
                dict.fromkeys(
                    (*self.virtual_paths, *self.mapped_source_paths, *self.pattern_keys)
                )
            )
        return tuple(dict.fromkeys((*self.pattern_keys, *self.mapped_source_paths)))

    def filter_paths(self) -> tuple[str, ...]:
        if self.mapped_source_paths:
            return tuple(dict.fromkeys(self.mapped_source_paths))
        if self.virtual_paths:
            return tuple(dict.fromkeys((*self.virtual_paths, *self.pattern_keys)))
        return self.pattern_keys


@dataclass(frozen=True)
class SourcePatternResolutionContext:
    """Source paths and metadata available while filtering execution candidates."""

    parser: FilenameParser
    source_paths_by_virtual_path: Mapping[str, str]
    source_metadata_by_path: Mapping[str, SourceMetadataRecord] = field(
        default_factory=dict
    )
    metadata_rules: tuple[MetadataExtractionRule, ...] = ()
    source_projections_by_virtual_path: Mapping[str, SourceProjection] = field(
        default_factory=dict
    )
    resolution_snapshot: RuntimeSourceResolutionSnapshot | None = None

    @classmethod
    def from_sources(
        cls,
        *,
        parser: FilenameParser,
        source_paths_by_virtual_path: Mapping[str, str],
        source_metadata_by_path: Mapping[str, SourceMetadataMapping] | None = None,
        metadata_rules: tuple[MetadataExtractionRule, ...] = (),
    ) -> SourcePatternResolutionContext:
        if source_metadata_by_path is None:
            metadata_by_path: Mapping[str, SourceMetadataRecord] = {}
        else:
            metadata_by_path = {
                str(path): SourceMetadataRecord.coerce(
                    metadata,
                    default_cls=DeclaredSourceMetadataRecord,
                )
                for path, metadata in source_metadata_by_path.items()
            }
        return cls(
            parser=parser,
            source_paths_by_virtual_path=source_paths_by_virtual_path,
            source_metadata_by_path=metadata_by_path,
            metadata_rules=metadata_rules,
        )

    @classmethod
    def from_projection(
        cls,
        *,
        parser: FilenameParser,
        projection: VirtualWorkspaceSourceProjection,
        metadata_rules: tuple[MetadataExtractionRule, ...] = (),
    ) -> SourcePatternResolutionContext:
        return replace(
            cls.from_sources(
                parser=parser,
                source_paths_by_virtual_path=MappingProxyType(
                    {
                        virtual_path: source_ref.backend_address
                        for virtual_path, source_ref in (
                            projection.source_refs_by_virtual_path.items()
                        )
                    }
                ),
                source_metadata_by_path=projection.source_metadata_by_path,
                metadata_rules=metadata_rules,
            ),
            source_projections_by_virtual_path=(
                projection.source_projections_by_virtual_path
            ),
        )

    @property
    def has_virtual_source_workspace(self) -> bool:
        return bool(self.source_paths_by_virtual_path)

    def candidate_paths(self, pattern: SourceCandidatePath) -> tuple[str, ...]:
        return self._candidate_path_resolution(pattern).metadata_paths()

    def candidate_filter_paths(self, pattern: SourceCandidatePath) -> tuple[str, ...]:
        resolution = self._candidate_path_resolution(pattern)
        source_filter_paths = tuple(
            dict.fromkeys(
                source_filter_path
                for metadata in self.metadata_for_paths(resolution.metadata_paths())
                for source_filter_path in SourceMetadataFields.source_filter_paths(
                    metadata
                )
            )
        )
        if source_filter_paths:
            return source_filter_paths
        return resolution.filter_paths()

    def _candidate_path_resolution(
        self,
        pattern: SourceCandidatePath,
    ) -> SourceCandidatePathResolution:
        if self.resolution_snapshot is not None:
            admitted = self.resolution_snapshot.path_resolutions.get(pattern)
            if admitted is not None:
                return admitted
        keys = _cached_source_candidate_pattern_keys(pattern)
        exact_virtual_path = next(
            (key for key in keys if key in self.source_paths_by_virtual_path),
            None,
        )
        if exact_virtual_path is not None:
            projection = self.source_projections_by_virtual_path.get(exact_virtual_path)
            virtual_matches = (
                tuple(
                    path
                    for path, declared in self.source_projections_by_virtual_path.items()
                    if declared is projection
                )
                if projection is not None else (exact_virtual_path,)
            )
        else:
            virtual_matches = tuple(
                dict.fromkeys(
                    virtual_path
                    for key in keys
                    for virtual_path in self._matching_virtual_paths(key)
                )
            )
        mapped = tuple(
            self.source_paths_by_virtual_path[key]
            for key in (*keys, *virtual_matches)
            if key in self.source_paths_by_virtual_path
        )
        return SourceCandidatePathResolution(
            pattern_keys=keys,
            virtual_paths=virtual_matches,
            mapped_source_paths=mapped,
        )

    def _matching_virtual_paths(self, pattern_key: str) -> tuple[str, ...]:
        if pattern_key in self.source_paths_by_virtual_path:
            return ()
        matcher = PathPatternTemplateMatcher.from_pattern(pattern_key)
        if matcher is None:
            return ()
        return tuple(
            virtual_path
            for virtual_path in self.source_paths_by_virtual_path
            if not source_path_identity(virtual_path).is_absolute()
            and matcher.matches(source_path_identity(virtual_path).name)
        )

    def candidate_metadata(
        self,
        pattern: SourceCandidatePath,
    ) -> SourceMetadataCandidates:
        return self.metadata_for_paths(self.candidate_paths(pattern))

    def source_path_for(self, path: str) -> str:
        """Return the physical source path represented by a runtime path."""
        resolved_paths = self._candidate_path_resolution(path).mapped_source_paths
        if resolved_paths:
            return str(resolved_paths[0])
        return str(path)

    def virtual_paths_for_source(self, source_path: str) -> tuple[str, ...]:
        """Return exact virtual-workspace paths declared for one source path."""

        return self.virtual_paths_for_sources((source_path,))[0]

    def virtual_paths_for_sources(
        self,
        source_paths: Sequence[str],
    ) -> tuple[tuple[str, ...], ...]:
        """Resolve exact physical addresses in one pass over the declarations."""
        positions_by_source: dict[str, list[str]] = {}
        for position, source in self.source_paths_by_virtual_path.items():
            positions_by_source.setdefault(source_path_identity_key(source), []).append(
                position
            )
        return tuple(
            tuple(positions_by_source.get(source_path_identity_key(source), ()))
            for source in source_paths
        )

    def declared_positions_for_candidates(
        self,
        candidates: Sequence[SourceCandidatePath],
    ) -> tuple[SourceCandidatePath, ...]:
        """Project exact physical spellings onto their declared workspace positions.

        Workspace positions are not physical-file identities: several positions
        may address different planes in one store. Lookup spellings backed by
        the same nominal projection are aliases of one position. Mapping-only
        declarations and distinct projections retain their separate positions.
        No basename, filesystem resolution or physical-ref equality participates.
        """
        projection_positions: dict[int, SourceCandidatePath] = {}
        for position, projection in self.source_projections_by_virtual_path.items():
            projection_positions.setdefault(id(projection), position)
        positions: list[SourceCandidatePath] = []
        for candidate, virtual_paths in zip(
            candidates, self.virtual_paths_for_sources(candidates), strict=True
        ):
            declared_positions = (
                (candidate,)
                if candidate in self.source_paths_by_virtual_path
                else virtual_paths or (candidate,)
            )
            for position in declared_positions:
                projection = self.source_projections_by_virtual_path.get(position)
                positions.append(
                    projection_positions[id(projection)]
                    if projection is not None else position
                )
        return tuple(dict.fromkeys(positions))

    def runtime_paths_for_candidate(
        self,
        candidate_path: str,
    ) -> tuple[str, ...]:
        """Project one source candidate through exact workspace provenance."""

        declared_virtual_paths = self._candidate_path_resolution(
            candidate_path
        ).virtual_paths
        if declared_virtual_paths:
            return declared_virtual_paths
        virtual_paths = self.virtual_paths_for_source(candidate_path)
        if virtual_paths:
            return virtual_paths
        return (candidate_path,)

    def candidate_matches_source_binding_projection(
        self,
        candidate_path: str,
        binding: NamedSourceBinding,
    ) -> bool:
        """Match a virtual candidate through its nominal source projection."""

        if not self.source_projections_by_virtual_path:
            return True
        resolution = self._candidate_path_resolution(candidate_path)
        virtual_paths = resolution.virtual_paths
        if not virtual_paths:
            virtual_paths = self.virtual_paths_for_source(candidate_path)
        if not virtual_paths:
            return True
        projections = tuple(
            self.source_projections_by_virtual_path.get(path) for path in virtual_paths
        )
        return any(
            projection is not None and projection.matches_binding(binding)
            for projection in projections
        )

    def metadata_for_paths(
        self,
        paths: tuple[str, ...],
    ) -> SourceMetadataCandidates:
        return SourceMetadataCandidates(
            tuple(
                metadata
                for path in paths
                for metadata in (self.metadata_for_path(path),)
                if metadata is not None
            )
        )

    def metadata_for_path(self, path: str) -> SourceMetadataRecord | None:
        record = self.source_metadata_by_path.get(path)
        if record is None:
            record = DeclaredSourceMetadataRecord(())
        return record.resolve(path, self.parser, self.metadata_rules)

    def merged_metadata_for_paths(
        self,
        paths: tuple[str, ...],
    ) -> SourceMetadataRecord | None:
        """Return one metadata record merged from all path identities."""
        metadata: dict[str, SourceMetadataValue] = {}
        for path in dict.fromkeys(paths):
            path_metadata = self.metadata_for_path(path)
            if path_metadata is not None:
                merge_source_metadata(metadata, path_metadata, path=path)
        if metadata:
            return DeclaredSourceMetadataRecord.from_mapping(metadata)
        return None

    def source_metadata_by_paths(
        self,
        paths: Sequence[str],
    ) -> Mapping[str, SourceMetadataMapping]:
        """Return resolved metadata keyed by the paths visible in a source universe."""
        metadata_by_path: dict[str, SourceMetadataMapping] = {}
        for path in dict.fromkeys(str(path) for path in paths):
            metadata = self.metadata_for_path(path)
            if metadata is not None:
                metadata_by_path[path] = metadata
        return MappingProxyType(metadata_by_path)

    def has_metadata_field(
        self,
        patterns: Sequence[SourceCandidatePath],
        field: str,
    ) -> bool:
        return any(
            source_metadata_value(metadata, field) is not None
            for pattern in patterns
            for metadata in self.candidate_metadata(pattern)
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
