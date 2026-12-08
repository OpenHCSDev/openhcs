from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from types import MappingProxyType

from openhcs.core.source.source_bindings import _normalized_optional_source_text
from openhcs.core.source.source_location_schemes import (
    _declared_local_source_path,
    resolve_source_file,
)
from openhcs.core.source.source_matching import semantic_source_metadata_value
from openhcs.core.source.source_metadata import (
    SourceMetadataMapping,
    SourceMetadataScalar,
    normalize_source_binding_values,
)


@dataclass(frozen=True)
class ImportedMetadataJoin:
    """One join key between image metadata and an imported metadata table."""

    image_metadata_field: str
    """Field on an image-source metadata record used as the join key."""

    imported_metadata_field: str
    """Column in the imported table matched to ``image_metadata_field``."""

    def __post_init__(self) -> None:
        image_field = self.image_metadata_field.strip()
        imported_field = self.imported_metadata_field.strip()
        if not image_field:
            raise ValueError(
                "ImportedMetadataJoin.image_metadata_field cannot be empty."
            )
        if not imported_field:
            raise ValueError(
                "ImportedMetadataJoin.imported_metadata_field cannot be empty."
            )
        object.__setattr__(self, "image_metadata_field", image_field)
        object.__setattr__(self, "imported_metadata_field", imported_field)


@dataclass(frozen=True)
class ImportedMetadataTable:
    """Pipeline-level metadata imported from an external table."""

    location: str | None = None
    """Local path or supported URI for the table; relative paths use the source root."""

    joins: tuple[ImportedMetadataJoin, ...] = ()
    """Field pairs used to attach table rows to image-source metadata records."""

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "location",
            _normalized_optional_source_text(self.location),
        )
        object.__setattr__(
            self,
            "joins",
            normalize_source_binding_values(
                "ImportedMetadataTable.joins",
                self.joins,
                ImportedMetadataJoin,
            ),
        )

    def resolved(
        self,
        source_root: Path,
        *,
        portable_roots: Sequence[Path] = (),
    ) -> ImportedMetadataTable:
        """Return this table resolved against declared portable source roots."""

        if self.location is None:
            return self
        return replace(
            self,
            location=str(
                _resolved_imported_metadata_location(
                    self.location,
                    source_root,
                    portable_roots=portable_roots,
                )
            ),
        )

    def for_table_from_payload(self, payload: object, source_bindings, owner):
        """Handle table presence for _ImportedMetadataIndex.from_payload."""
        if self.location is None:
            raise ValueError('Imported metadata table requires a declared location.')
        if not self.joins:
            raise ValueError(f'Imported metadata table {self.location!r} requires at least one join.')
        if not isinstance(payload, Sequence) or isinstance(payload, (str, bytes, bytearray)):
            raise TypeError(f'Imported metadata table {self.location!r} must load as rows, got {type(payload).__name__}.')
        if not payload:
            raise ValueError(f'Imported metadata table {self.location!r} contains no data rows.')
        rows_by_signature: dict[tuple[SourceMetadataScalar, ...], SourceMetadataMapping] = {}
        headers: tuple[str, ...] | None = None
        for row_index, raw_row in enumerate(payload, start=2):
            if not isinstance(raw_row, Mapping):
                raise TypeError(f'Imported metadata table {self.location!r} row {row_index} must be a mapping, got {type(raw_row).__name__}.')
            row_headers = tuple(raw_row)
            if any((not isinstance(header, str) or not header for header in row_headers)):
                raise ValueError(f'Imported metadata table {self.location!r} has an invalid header.')
            if headers is None:
                headers = row_headers
                missing_join_fields = tuple((join.imported_metadata_field for join in self.joins if join.imported_metadata_field not in headers))
                if missing_join_fields:
                    raise ValueError(f'Imported metadata table {self.location!r} lacks declared join fields {missing_join_fields!r}.')
            elif row_headers != headers:
                raise ValueError(f'Imported metadata table {self.location!r} row {row_index} has inconsistent columns.')
            row: dict[str, str] = {}
            for field_name, value in raw_row.items():
                if not isinstance(field_name, str):
                    raise ValueError(f'Imported metadata table {self.location!r} row {row_index} has an invalid header.')
                if value is None:
                    raise ValueError(f'Imported metadata table {self.location!r} row {row_index} has no value for field {field_name!r}.')
                row[field_name] = str(value)
            imported_metadata = MappingProxyType(source_bindings.coerce_metadata(row))
            signature = tuple((semantic_source_metadata_value(imported_metadata, join.imported_metadata_field) for join in self.joins))
            if any((value is None or value == '' for value in signature)):
                raise ValueError(f'Imported metadata table {self.location!r} row {row_index} has an empty join value.')
            rows_by_signature.setdefault(signature, imported_metadata)
        return owner(table=self, rows_by_signature=MappingProxyType(rows_by_signature))

    def for_table_imported_metadata_indexes(self) -> None:
        """Handle table presence for SourceBindingWorkspaceProjector._imported_metadata_indexes."""
        if self.location is None:
            raise ValueError('Imported metadata table requires a declared location.')


def _resolved_imported_metadata_location(
    location: str,
    source_root: Path,
    *,
    portable_roots: Sequence[Path] = (),
) -> Path:
    """Resolve imported metadata against explicit portable root anchors."""

    path = _declared_local_source_path(location)
    if path is not None:
        if not path.is_absolute():
            primary = (Path(source_root) / path).resolve()
            if primary.is_file():
                return primary
            portable_matches = tuple(
                dict.fromkeys(
                    candidate.resolve()
                    for root in portable_roots
                    for candidate in (Path(root) / path,)
                    if candidate.is_file()
                )
            )
            if len(portable_matches) > 1:
                raise ValueError(
                    f"Declared source file {location!r} matches multiple portable "
                    f"roots: {tuple(str(candidate) for candidate in portable_matches)!r}."
                )
            if portable_matches:
                return portable_matches[0]
        portable_path = _portable_root_anchored_source_path(
            path,
            (Path(source_root), *(Path(root) for root in portable_roots)),
        )
        if portable_path is not None:
            return resolve_source_file(str(portable_path), source_root)
    return resolve_source_file(location, source_root)


def _portable_root_anchored_source_path(
    declared_path: Path,
    portable_roots: Sequence[Path],
) -> Path | None:
    """Rebase a stale path only when it names an explicit portable root."""

    parts = declared_path.parts
    candidates: list[Path] = []
    for root in portable_roots:
        anchor_indexes = tuple(
            index for index, part in enumerate(parts) if part == root.name
        )
        if not anchor_indexes:
            continue
        tail = parts[anchor_indexes[-1] + 1 :]
        if not tail:
            continue
        candidates.append(root.joinpath(*tail))

    unique_candidates = tuple(dict.fromkeys(candidates))
    if len(unique_candidates) > 1:
        raise ValueError(
            f"Declared source path {declared_path!s} matches multiple portable roots: "
            f"{tuple(str(candidate) for candidate in unique_candidates)!r}."
        )
    return unique_candidates[0] if unique_candidates else None
