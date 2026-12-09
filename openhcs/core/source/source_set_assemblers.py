from __future__ import annotations

from abc import abstractmethod
from collections.abc import Mapping
from typing import cast

from openhcs.core.registry import NominalTypeKeyedRegistry
from openhcs.core.source.source_binding_plans import PairByMetadata, PairByOrder
from openhcs.core.source.source_candidate import SourceCandidate
from openhcs.core.source.source_matching import merge_source_metadata
from openhcs.core.source.source_metadata import SourceMetadataScalar
from openhcs.core.source.source_set_records import (
    _ImportedMetadataIndex,
    _source_set,
    _source_set_match_value,
    _SourceSet,
)


class SourceSetAssembler(
    NominalTypeKeyedRegistry, registry_family=True
):
    """Assemble matched source members by the declared source-set pairing."""

    @classmethod
    def assemble(
        cls,
        pairing: SourceSetPairing,
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
        imported_metadata_indexes: tuple[_ImportedMetadataIndex, ...],
    ) -> tuple[_SourceSet, ...]:
        """Pair the matched candidates by ``pairing``'s registered assembler."""

        return cls.require_nominal_value(
            pairing, context="Source-set assembly"
        ).source_sets(pairing, candidates_by_alias, imported_metadata_indexes)

    def source_sets(
        self,
        match_plan: SourceSetPairing,
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
        imported_metadata_indexes: tuple[_ImportedMetadataIndex, ...],
    ) -> tuple[_SourceSet, ...]:
        """Return matched source sets enriched by declared imported metadata."""

        source_sets = self._matched_source_sets(match_plan, candidates_by_alias)
        for imported_metadata_index in imported_metadata_indexes:
            enriched_sets: list[_SourceSet] = []
            for source_set in source_sets:
                imported_metadata = imported_metadata_index.metadata_for_source_set(
                    source_set
                )
                if imported_metadata is None:
                    enriched_sets.append(source_set)
                    continue
                enriched_sets.append(
                    source_set.with_imported_metadata(
                        imported_metadata,
                        path=cast(str, imported_metadata_index.table.location),
                    )
                )
            source_sets = tuple(enriched_sets)
        return source_sets

    @abstractmethod
    def _matched_source_sets(
        self,
        match_plan: SourceSetPairing,
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
    ) -> tuple[_SourceSet, ...]:
        """Return source sets matched by the selected strategy leaf."""


class MetadataSourceSetAssembler(SourceSetAssembler):
    value_type = PairByMetadata

    def _matched_source_sets(
        self,
        match_plan: SourceSetPairing,
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
    ) -> tuple[_SourceSet, ...]:
        aliases = tuple(candidates_by_alias)
        dimension_count = len(match_plan.dimensions)
        if not aliases:
            return ()
        if dimension_count == 0:
            raise ValueError("Metadata source-set assembly requires match dimensions.")

        alias_dimensions = {
            alias: tuple(
                index
                for index, dimension in enumerate(match_plan.dimensions)
                if dimension.field_for_alias(alias) is not None
            )
            for alias in aliases
        }
        join_order = tuple(
            sorted(
                aliases,
                key=lambda alias: (-len(alias_dimensions[alias]), aliases.index(alias)),
            )
        )
        states: dict[
            tuple[SourceMetadataScalar, ...],
            dict[str, SourceCandidate],
        ] = {(None,) * dimension_count: {}}

        for alias in join_order:
            dimensions = alias_dimensions[alias]
            candidates_by_signature: dict[
                tuple[SourceMetadataScalar, ...], SourceCandidate
            ] = {}
            for candidate in candidates_by_alias[alias]:
                signature: list[SourceMetadataScalar] = []
                for dimension_index in dimensions:
                    field = match_plan.dimensions[dimension_index].field_for_alias(
                        alias
                    )
                    if field is None:
                        raise RuntimeError(
                            "Metadata source-set dimension ownership changed during assembly."
                        )
                    value = _source_set_match_value(candidate.metadata, field)
                    if value is None:
                        raise ValueError(
                            f"Source candidate {candidate.relative_path!r} for alias "
                            f"{alias!r} lacks source-set match metadata field {field!r}."
                        )
                    signature.append(value)
                signature_key = tuple(signature)
                if signature_key in candidates_by_signature:
                    raise ValueError(
                        f"Multiple source files match alias {alias!r} for source-set "
                        f"key {signature_key!r}."
                    )
                candidates_by_signature[signature_key] = candidate

            next_states: dict[
                tuple[SourceMetadataScalar, ...],
                dict[str, SourceCandidate],
            ] = {}
            for state_key, state_candidates in states.items():
                resolved_signature = tuple(state_key[index] for index in dimensions)
                if all(value is not None for value in resolved_signature):
                    candidate_items = tuple(
                        item
                        for item in (candidates_by_signature.get(resolved_signature),)
                        if item is not None
                    )
                else:
                    candidate_items = tuple(candidates_by_signature.values())
                for candidate in candidate_items:
                    signature = tuple(
                        _source_set_match_value(
                            candidate.metadata,
                            match_plan.dimensions[index].field_for_alias(alias),
                        )
                        for index in dimensions
                    )
                    if any(value is None for value in signature):
                        raise RuntimeError(
                            "Validated source-set metadata disappeared during assembly."
                        )
                    merged_key = list(state_key)
                    compatible = True
                    for dimension_index, value in zip(
                        dimensions,
                        signature,
                        strict=True,
                    ):
                        existing = merged_key[dimension_index]
                        if existing is not None and existing != value:
                            compatible = False
                            break
                        merged_key[dimension_index] = value
                    if not compatible:
                        continue
                    normalized_key = tuple(merged_key)
                    if normalized_key in next_states:
                        raise ValueError(
                            "Metadata source-set assembly produced ambiguous member "
                            f"selection for key {normalized_key!r}."
                        )
                    next_states[normalized_key] = {
                        **state_candidates,
                        alias: candidate,
                    }
            states = next_states

        incomplete_key = next(
            (key for key in states if any(value is None for value in key)),
            None,
        )
        if incomplete_key is not None:
            raise ValueError(
                "Metadata source-set key remained incomplete after assembly: "
                f"{incomplete_key!r}."
            )

        source_sets: list[_SourceSet] = []
        for index, key in enumerate(sorted(states)):
            candidates = states[key]
            metadata: dict[str, object] = {}
            for alias, candidate in candidates.items():
                for dimension in match_plan.dimensions:
                    field = dimension.field_for_alias(alias)
                    if field is None:
                        continue
                    value = _source_set_match_value(candidate.metadata, field)
                    if value is not None:
                        merge_source_metadata(
                            metadata,
                            {field: value},
                            path=candidate.relative_path,
                        )
            source_sets.append(
                _source_set(
                    index,
                    {alias: candidates[alias] for alias in aliases},
                    metadata,
                )
            )
        return tuple(source_sets)


class OrderSourceSetAssembler(SourceSetAssembler):
    value_type = PairByOrder

    def _matched_source_sets(
        self,
        match_plan: SourceSetPairing,
        candidates_by_alias: Mapping[str, tuple[SourceCandidate, ...]],
    ) -> tuple[_SourceSet, ...]:
        del match_plan
        ordered_candidates = {
            alias: tuple(candidates)
            for alias, candidates in candidates_by_alias.items()
        }
        if not ordered_candidates:
            return ()
        aliases = tuple(ordered_candidates)
        source_ref_universes = {
            alias: tuple(
                candidate.source_ref for candidate in ordered_candidates[alias]
            )
            for alias in aliases
        }
        ambiguous_aliases = tuple(
            (left_alias, right_alias)
            for left_index, left_alias in enumerate(aliases)
            for right_alias in aliases[left_index + 1 :]
            if source_ref_universes[left_alias] == source_ref_universes[right_alias]
        )
        if ambiguous_aliases:
            raise ValueError(
                "ORDER source bindings must distinguish aliases through declared "
                "source metadata or selectors; aliases share the same exact source "
                f"references: {ambiguous_aliases!r}."
            )
        source_set_count = min(map(len, ordered_candidates.values()))
        return tuple(
            _source_set(
                index,
                {alias: ordered_candidates[alias][index] for alias in aliases},
            )
            for index in range(source_set_count)
        )
