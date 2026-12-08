"""Source-set assembly intermediate records and metadata index helpers."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace
from types import MappingProxyType

from openhcs.core.axes.axis_declarations import AxisFamily
from openhcs.core.config.pipeline_config import SourceBindingsConfig
from openhcs.core.source.imported_metadata_table import ImportedMetadataTable
from openhcs.core.source.source_candidate import SourceCandidate
from openhcs.core.source.source_matching import (
    merge_source_metadata,
    semantic_source_metadata_value,
    source_metadata_component,
    source_metadata_value,
    source_metadata_values_equal,
)
from openhcs.core.source.source_metadata import (
    DeclaredSourceMetadata,
    SourceMetadataFields,
    SourceMetadataMapping,
    SourceMetadataScalar,
)


@dataclass(frozen=True)
class _SourceSet:
    index: int
    candidates_by_alias: Mapping[str, SourceCandidate]
    metadata: SourceMetadataMapping

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "candidates_by_alias",
            MappingProxyType(dict(self.candidates_by_alias)),
        )
        object.__setattr__(self, "metadata", MappingProxyType(dict(self.metadata)))

    def with_imported_metadata(
        self,
        imported_metadata: SourceMetadataMapping,
        *,
        path: str,
    ) -> _SourceSet:
        """Apply one later declared imported-metadata stage to this source set."""

        metadata = dict(self.metadata)
        metadata.update(imported_metadata)
        DeclaredSourceMetadata.from_mapping(imported_metadata).overlay_into(
            metadata,
            path=path,
        )
        return replace(self, metadata=metadata)


@dataclass(frozen=True)
class _ImportedMetadataIndex:
    """Validated rows for one exact imported-metadata declaration."""

    table: ImportedMetadataTable
    rows_by_signature: Mapping[
        tuple[SourceMetadataScalar, ...],
        SourceMetadataMapping,
    ]

    @classmethod
    def from_payload(
        cls,
        table: ImportedMetadataTable,
        payload: object,
        source_bindings: SourceBindingsConfig,
    ) -> _ImportedMetadataIndex:
        return table.for_table_from_payload(payload, source_bindings, cls)

    def metadata_for_source_set(
        self,
        source_set: _SourceSet,
    ) -> SourceMetadataMapping | None:
        signature: list[SourceMetadataScalar] = []
        for join in self.table.joins:
            values = tuple(
                value
                for candidate in source_set.candidates_by_alias.values()
                if (
                    value := semantic_source_metadata_value(
                        candidate.metadata,
                        join.image_metadata_field,
                    )
                )
                is not None
            )
            if not values:
                return None
            first = values[0]
            if any(
                not source_metadata_values_equal(first, value) for value in values[1:]
            ):
                raise ValueError(
                    f"Source set {source_set.index} has conflicting values for imported "
                    f"metadata join field {join.image_metadata_field!r}: {values!r}."
                )
            signature.append(first)

        matching_row = self.rows_by_signature.get(tuple(signature))
        if matching_row is None:
            raise ValueError(
                f"Source set {source_set.index} has complete imported metadata join "
                f"identity {tuple(signature)!r}, but table {self.table.location!r} has no "
                "matching row."
            )
        return matching_row


def _source_set(
    index: int,
    candidates_by_alias: Mapping[str, SourceCandidate],
    group_metadata: SourceMetadataMapping | None = None,
) -> _SourceSet:
    candidates = tuple(candidates_by_alias.values())
    metadata = dict(group_metadata or {})
    merge_source_metadata(
        metadata,
        _shared_candidate_metadata(candidates),
        path="source_set",
    )
    merge_source_metadata(
        metadata,
        _projected_candidate_components(metadata, candidates),
        path="source_set",
    )
    return _SourceSet(index, candidates_by_alias, metadata)


def _shared_candidate_metadata(
    candidates: tuple[SourceCandidate, ...],
) -> SourceMetadataMapping:
    value_sets_by_key: dict[str, set[object]] = {}
    counts_by_key: dict[str, int] = {}
    for candidate in candidates:
        for key, value in SourceMetadataFields.scalar_items(candidate.metadata):
            value_sets_by_key.setdefault(key, set()).add(value)
            counts_by_key[key] = counts_by_key.get(key, 0) + 1
    candidate_count = len(candidates)
    return MappingProxyType(
        {
            key: next(iter(values))
            for key, values in value_sets_by_key.items()
            if counts_by_key[key] == candidate_count and len(values) == 1
        }
    )


def _projected_candidate_components(
    group_metadata: SourceMetadataMapping,
    candidates: tuple[SourceCandidate, ...],
) -> SourceMetadataMapping:
    projected: dict[str, str] = {}
    for component in AxisFamily.active().axes:
        values = {
            value
            for candidate in candidates
            if (
                value := SourceMetadataFields.component_value(candidate.metadata, component)
            )
            is not None
        }
        if len(values) > 1:
            continue
        if not values:
            continue
        value = next(iter(values))
        existing = source_metadata_value(group_metadata, component.name)
        if existing is not None and not source_metadata_values_equal(existing, value):
            raise ValueError(
                f"Source set has conflicting {component.name!r} values "
                f"{existing!r} and {value!r}."
            )
        if existing is None:
            projected[component.name] = value
    return MappingProxyType(projected)


def _source_set_match_value(
    metadata: SourceMetadataMapping,
    field: str,
) -> SourceMetadataScalar:
    value = semantic_source_metadata_value(metadata, field)
    if value is not None:
        return value
    component = source_metadata_component(field)
    if component is None:
        return None
    return SourceMetadataFields.component_value(metadata, component)
