from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, fields
from pathlib import Path

from python_introspect import to_jsonable
from python_introspect.validation import validate_annotation_value

from openhcs.core.dataset_sources.interfaces import FilenameParser
from openhcs.core.source.source_matching import (
    SourceImageSetIdentity,
    source_component_metadata_items,
    source_component_metadata_value,
    source_metadata_value,
    source_metadata_values_equal,
)
from openhcs.core.source.source_metadata import (
    SourceMetadataFields,
    SourceMetadataMapping,
    SourceMetadataScalar,
)
from openhcs.core.source.source_path_identity import (
    source_path_identity_key,
    source_paths_equal,
)

SourceComponentMetadata = SourceMetadataMapping


SourceProvenanceIdentity = tuple[str | None, tuple[tuple[str, str], ...] | None]


SourceImageProvenancePlaneIdentity = tuple[
    str,
    SourceProvenanceIdentity,
    str | None,
    tuple["SourceImageProvenancePlaneIdentity", ...],
]


SourceImageProvenanceIdentity = tuple[
    SourceProvenanceIdentity,
    tuple[SourceImageProvenancePlaneIdentity, ...],
    tuple[str, ...],
]


def normalize_source_path(source_path: str | None) -> str | None:
    """Normalize path-like source identities to their stored scalar value."""
    return None if source_path is None else str(source_path)


def _component_metadata_identity(
    metadata: SourceComponentMetadata | None,
) -> tuple[tuple[str, str], ...] | None:
    return None if metadata is None else SourceMetadataFields.provenance_identity_items(metadata)


@dataclass(slots=True)
class SourceImageIdentity:
    """Scalar source-image address from path and parsed component metadata."""

    path: str | None = None
    component_metadata: SourceComponentMetadata | None = None
    _identity: SourceProvenanceIdentity = field(init=False, repr=False)

    def has_path(self) -> bool:
        """Whether this identity names the image's source path."""
        return self.path is not None

    def has_component_metadata(self) -> bool:
        """Whether this identity addresses the image by parsed components."""
        return self.component_metadata is not None

    def metadata_value(self, key: str) -> SourceMetadataScalar:
        """Return a parsed component metadata value when component metadata is present."""
        if self.component_metadata is None:
            return None
        return source_metadata_value(self.component_metadata, key)


    def __post_init__(self) -> None:
        self.path = normalize_source_path(self.path)
        if self.component_metadata is not None:
            self.component_metadata = SourceMetadataFields.readonly_snapshot(
                self.component_metadata
            )
        self._identity = (
            self.path,
            _component_metadata_identity(self.component_metadata),
        )

    @classmethod
    def from_mapping(cls, values: Mapping[str, object]) -> SourceImageIdentity:
        """Admit current wire facts, with independent nested metadata ownership."""
        if not isinstance(values, Mapping):
            raise TypeError("Source image identity must be a mapping.")
        allowed = {declared.name for declared in fields(cls) if declared.init}
        unknown = set(values) - allowed
        if unknown:
            raise ValueError(f"Unknown source identity fields: {sorted(unknown)!r}.")
        path = values.get("path")
        metadata = values.get("component_metadata")
        validate_annotation_value(str | None, path, path="SourceImageIdentity.path")
        validate_annotation_value(
            SourceComponentMetadata | None,
            metadata,
            path="SourceImageIdentity.component_metadata",
        )
        return cls(path, to_jsonable(metadata))

    @property
    def addressable(self) -> bool:
        return self.path is not None or self.component_metadata is not None

    @property
    def filter_paths(self) -> tuple[str, ...]:
        """Store-owned paths that source filters match.

        A virtual workspace path names the plane; the stored source paths it
        was admitted from are what a FILE filter selects.
        """
        stored = SourceMetadataFields.source_filter_paths(self.component_metadata or {})
        if stored:
            return stored
        return () if self.path is None else (self.path,)

    @property
    def filename_extension(self) -> str | None:
        """Project the declared source filename fact, never a format default."""
        if self.component_metadata is None:
            return None
        extension = source_metadata_value(self.component_metadata, "extension")
        return None if extension is None else str(extension)

    @property
    def identity(self) -> SourceProvenanceIdentity:
        return self._identity

    def with_missing_from(
        self,
        fallback: SourceImageIdentity,
    ) -> SourceImageIdentity:
        return type(self)(
            path=self.path if self.path is not None else fallback.path,
            component_metadata=self.component_metadata_with_missing_from(fallback),
        )

    def image_set_identities(
        self,
        policy: SourceImageSetIdentityPolicy,
    ) -> frozenset[SourceImageSetIdentity]:
        """Project this scalar source address into its declared image-set domain."""
        identity = SourceImageSetIdentity.from_metadata(
            self.component_metadata or {},
            fallback_source_path=self.path or "",
            policy=policy,
        )
        return (
            frozenset()
            if identity.components == (("source_path", ""),)
            else frozenset((identity,))
        )

    def component_metadata_with_missing_from(
        self,
        fallback: SourceImageIdentity,
    ) -> SourceComponentMetadata | None:
        """Fill missing address components and its declared file extension."""
        if self.component_metadata is None:
            return fallback.component_metadata
        return fallback.for_fallback_component_metadata_with_missing_from(self)

    def with_parsed_path_components(
        self,
        parser: FilenameParser,
    ) -> SourceImageIdentity:
        """Fill missing component metadata from this identity's source path."""
        if self.path is None:
            return self
        parsed = parser.parse_filename(Path(self.path).name)
        if parsed is None:
            return self
        return self.with_missing_from(
            type(self)(component_metadata=parsed.wire_mapping())
        )

    def for_fallback_component_metadata_with_missing_from(self, owner: SourceImageIdentity) -> SourceComponentMetadata | None:
        """Handle fallback presence for SourceImageIdentity.component_metadata_with_missing_from."""
        if self.component_metadata is None:
            return owner.component_metadata
        merged = SourceMetadataFields.with_missing_from(owner.component_metadata, self.component_metadata)
        return SourceMetadataFields.readonly_snapshot(merged)

    def for_identity_source_image_paths(self):
        """Handle identity presence for ImagePayloadMetadata.source_image_paths."""
        if self.path is not None and str(self.path):
            yield str(self.path)

    def for_source_identity_candidate_matches_source_identity(self, candidate, owner) -> bool:
        """Handle source_identity presence for SourceIdentityResolutionContext._candidate_matches_source_identity."""
        if self.path is not None:
            declared_paths = owner._identity_paths_for_candidate(candidate)
            if not any((source_paths_equal(declared_path, self.path) for declared_path in declared_paths)):
                return False
        component_items = source_component_metadata_items(self.component_metadata or {})
        if not component_items:
            return self.path is not None
        return any((all(((candidate_value := source_component_metadata_value(metadata, component)) is not None and source_metadata_values_equal(candidate_value, expected_value) for component, expected_value in component_items)) for metadata in owner.candidate_metadata(candidate)))

    def for_source_identity_source_stack_source_identity(self, parser: FilenameParser, owner, identity_cache, identity_index: int):
        """Handle source_identity presence for FunctionOutputIdentity._source_stack_source_identity."""
        if self.path is not None:
            parsed_identity = owner._parsed_path_identity_with_cache(parser, self.path, source=f'represented source identity {identity_index} path', identity_cache=identity_cache)
            if parsed_identity is not None:
                return parsed_identity
        raise ValueError(f'FunctionStep output represented source has no parser-resolved identity at index {identity_index}.')

    def parsed_path_identity(
        self,
        parser: FilenameParser,
        owner,
        *,
        source: str,
        identity_cache,
    ):
        """Parse this identity's source path into a FunctionOutputIdentity when present."""
        if self.path is None:
            return None
        return owner._parsed_path_identity_with_cache(
            parser,
            self.path,
            source=source,
            identity_cache=identity_cache,
        )

    def matching_positions(
        self,
        candidate_positions: tuple[str, ...],
        *,
        positions_by_path: Mapping[str, set[str]],
        has_components: bool,
    ) -> tuple[str, ...]:
        """Return candidate positions matching this identity's path."""
        if self.path is None:
            return candidate_positions if has_components else ()
        path_positions = positions_by_path.get(source_path_identity_key(self.path), set())
        return tuple(
            position for position in candidate_positions if position in path_positions
        )


def common_source_component_metadata(
    metadata_by_plane: Sequence[SourceComponentMetadata | None],
) -> SourceComponentMetadata | None:
    """Return source metadata values shared by every source plane."""
    consensus = source_component_metadata_consensus(metadata_by_plane)
    if consensus is None:
        return None
    common_metadata = {
        key: value for key, value in consensus.items() if value is not None
    }
    if not common_metadata:
        return None
    return SourceMetadataFields.readonly_snapshot(
        SourceMetadataFields.derived_mapping(consensus, common_metadata)
    )


def source_component_metadata_consensus(
    metadata_by_plane: Sequence[SourceComponentMetadata | None],
) -> SourceComponentMetadata | None:
    """Return every metadata field, nulling values that differ between planes."""

    metadata_values = tuple(
        SourceMetadataFields.composition_snapshot(metadata)
        for metadata in metadata_by_plane
        if metadata is not None
    )
    if len(metadata_values) != len(metadata_by_plane):
        return None
    if not metadata_values:
        return None
    field_names = tuple(
        dict.fromkeys(
            field_name for metadata in metadata_values for field_name in metadata
        )
    )
    consensus: dict[str, SourceMetadataValue] = {}
    for field_name in field_names:
        present_values = tuple(
            metadata[field_name]
            for metadata in metadata_values
            if field_name in metadata
        )
        consensus[field_name] = (
            present_values[0]
            if len(present_values) == len(metadata_values)
            and all(value == present_values[0] for value in present_values)
            else None
        )
    return SourceMetadataFields.derived_common_snapshot(metadata_values, consensus)


def common_source_path(paths: Sequence[str | None]) -> str | None:
    """Return the source path shared by every plane, if one exists."""
    path_values = tuple(path for path in paths if path is not None)
    if len(path_values) != len(paths) or not path_values:
        return None
    first = path_values[0]
    if all(path == first for path in path_values):
        return first
    return None
